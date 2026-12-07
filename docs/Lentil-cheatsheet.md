# Lentil cheat sheet

```lean
import Lentil
```

## Formula notation

`σ` is the type of the system's states. An execution `exec σ = Nat → σ` is an
infinite sequence of states, and a temporal formula is a
`pred σ = exec σ → Nat → Prop` — a proposition about one execution at one time
index, not a bare `Prop`. An `action σ = σ → σ → Prop` relates a state to its
successor.

| Syntax | Meaning |
|---|---|
| `⌜ p ⌝` | state predicate, `p : σ → Prop` |
| `⌞ P ⌟` | pure Lean proposition, `P : Prop` |
| `⟨ a ⟩` | action predicate, `a : σ → σ → Prop` |
| `⊤` / `⊥` | true / false |
| `¬ p`, `p ∧ q`, `p ∨ q`, `p → q`, `p ↔ q` | propositional connectives, on temporal formulas |
| `□ p` / `◇ p` / `◯ p` | always / eventually / next |
| `p 𝑈 q` | until |
| `p ↝ q` | leads-to, i.e. `□ (p → ◇ q)` |
| `p ⇒ q` | always-implies, i.e. `□ (p → q)` |
| `Enabled a` | action `a` is enabled |
| `𝒲ℱ a` | weak fairness for `a` |
| `𝒮ℱ a` | strong fairness for `a` |
| `𝒲ℱ (a ∨ ⌜ g ⌝ ∧ b)` | the argument of `Enabled`, `𝒲ℱ`, `𝒮ℱ` can be an *action formula*: actions `a` read as `⟨ a ⟩`, reading only the current and the next state |
| `∀ x, p x` / `∃ x, p x` | temporal quantifiers |
| `⋀ x ∈ xs, p x` / `⋁ x ∈ xs, p x` | big conjunction / disjunction |

Term level:

| Syntax | Meaning |
|---|---|
| `(p) \|-tl- (q)` | sequent: `p` entails `q` |
| `\|-tl- p` | `p` is valid |
| `(p) =tl= (q)` | the two formulas are equal predicates |
| `e \|=tl= p` | execution `e` satisfies `p` |

Precedence, shortest form: unary modalities bind tightest, then `𝑈`, then
`∧`/`∨`, then `↝`/`⇒`, then `→` (right-associative), then `↔`
(non-associative). Lean applications are atoms,
so `Enabled A n ∧ p` is `(Enabled (A n)) ∧ p`. Parenthesize when mixing
implication-like operators. Usually, both sides of `|-tl-` and `=tl=` must be
parenthesized: `(p ∧ q) |-tl- (r)`, never `(p ∧ q) |-tl- r`.
