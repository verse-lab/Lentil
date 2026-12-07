# Lentil reference manual

For a condensed one-pager see [Lentil-cheatsheet.md](Lentil-cheatsheet.md).

```lean
import Lentil
```

## Contents

- [Lentil reference manual](#lentil-reference-manual)
  - [Contents](#contents)
  - [Formula notation](#formula-notation)
    - [The underlying types](#the-underlying-types)
    - [Writing formulas](#writing-formulas)
    - [Action formulas](#action-formulas)
  - [Term-level notation](#term-level-notation)
  - [Parser precedence rules](#parser-precedence-rules)
  - [Leads-to rules](#leads-to-rules)
    - [Leads-to from fairness](#leads-to-from-fairness)

## Formula notation

### The underlying types

Throughout, `σ` is the type of the *states* of the system being specified — for
a counter it might be `Nat`, for a protocol a structure of variables. Everything
else is built on it:

| Type | Definition | Meaning |
|---|---|---|
| `exec σ` | `Nat → σ` | An execution: the state at each time index. Executions are infinite. |
| `pred σ` | `exec σ → Nat → Prop` | A temporal formula, evaluated at one index of one execution. |
| `action σ` | `σ → σ → Prop` | A relation between the current state and the next one. |

So a formula is not a `Prop` but a `pred σ`, and the notations below are ways of
building one:

- `⌜ p ⌝` holds at index `i` when `p` holds of the state `e i`;
- `⟨ a ⟩` holds at index `i` when `a` relates `e i` and `e (i + 1)`;
- `□ p` holds at `i` when `p` holds at every `i + k`, and `◇ p` when it holds at
  some `i + k`;
- `|-tl- p` (validity) means `p` holds at *every* index of *every* execution.

### Writing formulas

Lentil defines a separate syntax category `tlfml`. Write a formula as a Lean
term with:

```lean
[tlfml| ... ]
```

Formula forms:

| Syntax | Expands to | Meaning |
|---|---|---|
| `[tlfml| t]` | `t` | Atomic fallback: any Lean term of type `Lentil.pred σ` can be an atom. |
| `⌜ p ⌝` | `Lentil.state_pred p` | State predicate, `p : σ → Prop`. |
| `⌞ P ⌟` | `Lentil.pure_pred P` | Pure Lean proposition, `P : Prop`. |
| `⟨ a ⟩` | `Lentil.action_pred a` | Action predicate, `a : σ → σ → Prop`. |
| `⊤` | `Lentil.tl_true` | True predicate. |
| `⊥` | `Lentil.tl_false` | False predicate. |
| `¬ p` | `Lentil.tl_not p` | Negation. |
| `□ p` | `Lentil.always p` | Always. |
| `◇ p` | `Lentil.eventually p` | Eventually. |
| `◯ p` | `Lentil.later p` | Next/later. |
| `Enabled a` | `Lentil.tl_enabled a` | Enabled action. The argument can be an action formula, see [Action formulas](#action-formulas). |
| `p → q` | `Lentil.tl_implies p q` | Temporal implication. |
| `p ↔ q` | `Lentil.tl_iff p q` | Temporal biconditional. |
| `p ∧ q` | `Lentil.tl_and p q` | Conjunction. |
| `p ∨ q` | `Lentil.tl_or p q` | Disjunction. |
| `p 𝑈 q` | `Lentil.tl_until p q` | Until. |
| `p ↝ q` | `Lentil.leads_to p q` | Leads-to, defined as `□ (p → ◇ q)`. |
| `p ⇒ q` | `Lentil.always_implies p q` | Always-implies, defined as `□ (p → q)`. |
| `𝒲ℱ a` | `Lentil.weak_fairness a` | Weak fairness for action `a`, or for an action formula. |
| `𝒮ℱ a` | `Lentil.strong_fairness a` | Strong fairness for action `a`, or for an action formula. |
| `∀ x, p x` | `Lentil.tl_forall (fun x => p x)` | Temporal universal quantifier. |
| `∃ x, p x` | `Lentil.tl_exists (fun x => p x)` | Temporal existential quantifier. |
| `⋀ x ∈ xs, p x` | `Lentil.tl_bigwedge (fun x => p x) xs` | Big conjunction over a `Foldable`. |
| `⋁ x ∈ xs, p x` | `Lentil.tl_bigvee (fun x => p x) xs` | Big disjunction over a `Foldable`. |

Quantifiers accept the same binders as Lean's `∃`, plus binder predicates.
`forall` and `exists` are accepted as ASCII spellings:

```lean
[tlfml| ∀ n : Nat, P n ∧ q]
[tlfml| ∀ a b, R a b]                -- ∀ a, ∀ b, R a b
[tlfml| ∃ (a : Nat) (b : Bool), R a b]
[tlfml| ∀ _ : Nat, q]
[tlfml| ∀ n > 0, P n]                -- ∀ n, ⌞ n > 0 ⌟ → P n
[tlfml| ∃ n < 3, P n]                -- ∃ n, ⌞ n < 3 ⌟ ∧ P n
```

Mixed binder lists such as `∀ a (b : Nat), ...` are not accepted. Write
`∀ (a : _) (b : Nat), ...` instead.

Directly nested quantifiers of the same kind print as one binder list, such as
`∀ a b, R a b`. As with Lean's `∃`, binder types are printed only when
`pp.funBinderTypes` is set. Adjacent binders of the same type are then grouped:
`∀ (a b : Nat), R a b`.

Big operators use binder identifiers:

```lean
[tlfml| ⋀ i ∈ xs, P i]
[tlfml| ⋁ i ∈ xs, P i]
```

### Action formulas

The argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` is an action. It can be written as a
formula that reads only the current and the next state, an *action formula*:

```lean
[tlfml| 𝒲ℱ (a ∨ b)]               -- fairness for the group of `a` and `b`
[tlfml| Enabled (⌜ g ⌝ ∧ a)]      -- `a` is enabled and `g` holds
[tlfml| 𝒲ℱ (⟨ a ⟩ ∧ ◯ ⌜ h ⌝)]     -- a step of `a` that ends in a state satisfying `h`
[tlfml| 𝒲ℱ (∃ n, c n)]            -- some `c n` for any `n`
```

- A term atom of type `action σ` in an action formula is read as `⟨ · ⟩`, so
  `𝒲ℱ (a ∨ b)` is `𝒲ℱ (⟨ a ⟩ ∨ ⟨ b ⟩)`. A term atom of type `pred σ` stays a
  formula.
- An action formula `f` stands for the action `Lentil.action_of_pred f`, which
  evaluates `f` at the start of the execution `s, s', s', …`.
- `f` must read at most the current and the next state. This is checked with a
  `HasFiniteWindow` instance, so
  `◯ ◯ ⌜ g ⌝` (three states) and `◇ ⟨ a ⟩` (the whole future) are rejected. A
  variable or definition of type `pred σ` can also be used if an instance
  supplies a width that reduces to at most two, for example a local
  `[HasFiniteWindow p 2]`. For a group of actions indexed by a list, write
  `∃ x ∈ xs, A x`. The library supplies no window instance for `⋀` or `⋁`.
- A single action keeps its plain reading: `𝒲ℱ a` is `weak_fairness a`, with no
  `action_of_pred`. A single formula `p : pred σ` becomes `action_of_pred p`.
- With `import Lentil`, the printer uses the short form `𝒲ℱ (⟨ a ⟩ ∨ ⟨ b ⟩)`
  when the structured formula passes the same window check. It keeps the
  explicit `action_of_pred` when the check fails or when only `Lentil.Basic` is imported.

## Term-level notation

These notations produce Lean terms:

| Syntax | Expands to | Meaning |
|---|---|---|
| `(p) |-tl- (q)` | `Lentil.pred_implies p q` | Sequent/predicate implication. |
| `|-tl- p` | `Lentil.valid p` | Validity. |
| `(p) =tl= (q)` | `[tlfml| p] = [tlfml| q]` | Definitional equality between predicates. |
| `e |=tl= p` | `Lentil.exec.satisfies p e` | Execution `e` satisfies formula `p`. |

Examples:

```lean
example : (|-tl- (p → q)) = Lentil.valid [tlfml| p → q] := rfl
```

## Parser precedence rules

Facts pinned by `LentilTest/Notation.lean`:

- Lean applications are accepted as formula atoms: `P n ∧ q` parses as `(P n) ∧ q`.
- `Enabled A n ∧ p` parses as `(Enabled (A n)) ∧ p`.
- `𝒲ℱ A n ∧ p` parses as `(𝒲ℱ (A n)) ∧ p`, and likewise for `𝒮ℱ`.
- The argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` is a term atom or a formula without
  binary connectives, so write an action formula in parentheses:
  `𝒲ℱ (a ∨ b) ∧ p`. A term atom in parentheses is still a term:
  `Enabled (hop · 1)` is `Enabled (fun x => hop x 1)`.
- `∀` and `∃` scope over the whole following formula.
- Unary temporal operators bind more tightly than `𝑈`.
- `𝑈` binds more tightly than `∧` and `∨`.
- Temporal implication `→` is right-associative: `p → q → r` is `p → (q → r)`.
- `↝` and `⇒` bind more tightly than plain `→`.
- Temporal biconditional `↔` binds most loosely of the binary operators, as in Lean:
  `p → q ↔ r` is `(p → q) ↔ r`. It is non-associative, so `p ↔ q ↔ r` is
  rejected; write `(p ↔ q) ↔ r` or `p ↔ (q ↔ r)`.
- Parenthesize mixed implication-like expressions unless the intended parse is
  obvious.
- Both sides of `|-tl-` and of `=tl=` must be maximal-precedence formulas: a
  bracketed atom (`⌜ p ⌝`, `⌞ P ⌟`, `⟨ a ⟩`, `⊤`, `⊥`), a unary-modality
  application (`□ p`), or a parenthesized formula. A bare Lean term such as a
  variable `p` is not accepted, so write `(p ∧ q) |-tl- (r)`, not
  `(p ∧ q) |-tl- r`.
- `|-tl-` as validity binds tighter than a temporal `→` or `↔`, so `|-tl- p → q`
  parses as `(|-tl- p) → q` at the Lean level. Write `|-tl- (p → q)`.

Examples:

```lean
[tlfml| p ∧ q 𝑈 r] = [tlfml| p ∧ (q 𝑈 r)]
[tlfml| p → q ∨ r] = [tlfml| p → (q ∨ r)]
[tlfml| p ⇒ q → r] = [tlfml| (p ⇒ q) → r]
[tlfml| p → q ↔ r] = [tlfml| (p → q) ↔ r]
```

## Leads-to rules

| Goal | Rewrite rule | Goal after rewriting |
|---|---|---|
| `(p ∨ q) ↝ r` | `leads_to_or_lhs` | `(p ↝ r) ∧ (q ↝ r)` |
| `(∃ x, f x) ↝ q` | `leads_to_exists_lhs` | `∀ x, f x ↝ q` |
| `(⌞φ⌟ ∧ p) ↝ q` | `leads_to_pure_and_lhs` | `⌞φ⌟ → (p ↝ q)` |

`leads_to_lattice` proves `∀ c, F c ↝ G` when each stage leads to `G` or to a smaller stage
of a well-founded relation. If some stage holds and every stage leads to a smaller one,
`leads_to_no_infinite_descent` gives `⊥`. Use `leads_to_combine` on raw sequents to combine
two leads-to conclusions when both destinations persist under the shared invariant.

### Leads-to from fairness

The weak fairness rule `wf1_original'` derives `p ↝ q` from `□ ⟨next⟩` and `𝒲ℱ a`
given the premises `p ∧ ⟨next⟩ ⇒ ◯ (p ∨ q)`, `p ∧ ⟨next⟩ ∧ ⟨a⟩ ⇒ ◯ q`, and
`p ⇒ Enabled a`. The strong fairness rule `sf1_original'` uses `𝒮ℱ a` and replaces
the third premise with `□ p ⇒ ◇ Enabled a`.
