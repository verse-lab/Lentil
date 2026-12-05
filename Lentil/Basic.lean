module

public import Lean
public import Batteries.Util.ExtendedBinder
public import Lentil.Util

open Lean LentilLib

@[expose] public section

/-! ## A Shallow-Embedding of Linear Temporal Logic -/

namespace Lentil

/-! NOTE: There are multiple ways to formalize the concept of infinite sequences.
    Here, we follow the definition from `coq-tla`, while an alternative is to define
    infinite sequence as a coinductive datatype (like `Stream` in Rocq/Agda).

    Lean also comes with a definition of `Stream`, but it is a type class instead of
    a datatype, and the sequences generated from it are not necessarily infinite
    (in the sense that it may generate finite sequences). So here we do not use it.
-/

def exec (σ : Type u) := Nat → σ
def pred (σ : Type u) := exec σ → Nat → Prop
def state_pred {σ : Type u} (f : σ → Prop) : pred σ :=
  fun e i => f (e i)
-- NOTE: Anonymous actions (`⟨fun s s' => ...⟩`) expose a function type, so
-- `tfinite_window` needs this alias to unfold when matching instance parameters.
-- Ordinary DSL formulas retain `pred σ`; that workflow does not require the
-- same implicit-type-checking annotation on `pred` or `exec`.
@[implicit_reducible] def action (σ : Type u) := σ → σ → Prop
def action_pred {σ : Type u} (a : action σ) : pred σ :=
  fun e i => a (e i) (e (i + 1))

/-- The action described by a formula `p` that reads only the current and the next state.
`action_of_pred p s s'` evaluates `p` at the start of the execution `s, s', s', …`. -/
def action_of_pred {σ : Type u} (p : pred σ) : action σ :=
  fun s s' => p (fun | 0 => s | _ + 1 => s') 0

def pure_pred {α : Type u} (p : Prop) : pred α := state_pred (fun _ => p)
def tl_true {α : Type u} : pred α := pure_pred True
def tl_false {α : Type u} : pred α := pure_pred False

def tl_and {α : Type u} (p q : pred α) : pred α := fun e i => p e i ∧ q e i
def tl_or {α : Type u} (p q : pred α) : pred α := fun e i => p e i ∨ q e i
def tl_implies {α : Type u} (p q : pred α) : pred α := fun e i => p e i → q e i
def tl_iff {α : Type u} (p q : pred α) : pred α := fun e i => p e i ↔ q e i
def tl_not {α : Type u} (p : pred α) : pred α := fun e i => ¬ p e i
def tl_forall {α : Sort u} {β : Type v} (p : α → pred β) : pred β := fun e i => ∀ x, p x e i
def tl_exists {α : Sort u} {β : Type v} (p : α → pred β) : pred β := fun e i => ∃ x, p x e i

-- NOTE: this all could be automatically lifted, but to avoid dependency circles, we don't do that
instance {α : Type u} : Std.Commutative (@tl_and α) := by
  constructor ; intros ; unfold tl_and ; funext e i ; ac_rfl

instance {α : Type u} : Std.Associative (@tl_and α) := by
  constructor ; intros ; unfold tl_and ; funext e i ; ac_rfl

instance {α : Type u} : Std.Commutative (@tl_or α) := by
  constructor ; intros ; unfold tl_or ; funext e i ; ac_rfl

instance {α : Type u} : Std.Associative (@tl_or α) := by
  constructor ; intros ; unfold tl_or ; funext e i ; ac_rfl

def exec.drop {α : Type u} (k : Nat) (σ : exec α) : exec α := λ n => σ (n + k)
def exec.take {α : Type u} (k : Nat) (σ : exec α) : List α := List.range k |>.map σ
def exec.take_from {α : Type u} (start k : Nat) (σ : exec α) : List α := List.range' start k |>.map σ

def always {α : Type u} (p : pred α) : pred α := fun e i => ∀ k, p e (i + k)
def eventually {α : Type u} (p : pred α) : pred α := fun e i => ∃ k, p e (i + k)
def later {α : Type u} (p : pred α) : pred α := fun e i => p e (i + 1)

theorem exec.take_length {α : Type u} (k : Nat) (σ : exec α) : (σ.take k).length = k := by
  unfold exec at σ
  simp [exec.take]

/-- Two executions have the same slice of length `k` starting at `i` exactly when
they agree at every position in `[i, i + k)`. -/
theorem exec.take_from_eq_iff {α : Type u} {e t : exec α} {i k : Nat} :
    e.take_from i k = t.take_from i k ↔ ∀ j, i ≤ j ∧ j < i + k → e j = t j := by
  simpa only [exec.take_from, List.mem_range'_1] using
    (List.map_inj_left (l := List.range' i k) (f := e) (g := t))

/-- Executions that agree on `[i, i + k)` agree on every subinterval `[j, j + n)`. -/
theorem exec.take_from_eq_of_subinterval {α : Type u} {e t : exec α} {i k j n : Nat}
    (agree : e.take_from i k = t.take_from i k) (lo : i ≤ j) (hi : j + n ≤ i + k) :
    e.take_from j n = t.take_from j n :=
  exec.take_from_eq_iff.mpr fun x hx => exec.take_from_eq_iff.mp agree x (by omega)

theorem exec.drop_drop {α : Type u} (k l : Nat) (σ : exec α) : (σ.drop k).drop l = σ.drop (k + l) := by
  funext n ; simp [exec.drop] ; ac_rfl

def exec.satisfies {α : Type u} (p : pred α) (σ : exec α) (i : Nat) : Prop := p σ i
def pred_implies {α : Type u} (p q : pred α) : Prop := ∀ (σ : exec α) i, p σ i → q σ i
def pred_implies_initial {α : Type u} (p q : pred α) : Prop := ∀ (σ : exec α), p σ 0 → q σ 0
def valid_initial {α : Type u} (p : pred α) : Prop := ∀ (σ : exec α), p σ 0
def valid {α : Type u} (p : pred α) : Prop := ∀ (σ : exec α) i, p σ i
def equiv_init {α : Type u} (p q : pred α) : Prop := ∀ (σ : exec α), p σ 0 ↔ q σ 0

@[refl] theorem pred_implies_refl {α : Type u} (p : pred α) : pred_implies p p := fun _ _ => id

theorem pred_implies_trans {p q r : pred α} : pred_implies p q → pred_implies q r → pred_implies p r := by
  intros h1 h2 e i hp ; exact h2 e i (h1 e i hp)

def enabled {α : Type u} (a : action α) (s : α) : Prop := ∃ s', a s s'
def tl_enabled {α : Type u} (a : action α) : pred α := state_pred (enabled a)

-- HMM this is kind of awkward: we need `Std.Commutative` and `Std.Associative` to be able
-- to work on finset.
-- FIXME: how about removing this, and instead using `∀ ..., ... ∈ ... → ...`? do we really need this generic `fold`?
/-- A customized typeclass to express structures that can be folded upon. -/
class Foldable (c : Type u → Type v) where
  fold {α : Type u} {β : Type w} (op : β → β → β) [Std.Commutative op] [Std.Associative op]
    (b : β) (f : α → β) (s : c α) : β

instance : Foldable List where
  fold op _ _ b f s := List.foldr (op <| f ·) b s

theorem Foldable.list_index_form_change {α : Type u} {β : Type w} (op : β → β → β) [inst1 : Std.Commutative op] [inst2 : Std.Associative op]
    (b : β) (f : α → β) (l : List α) :
  Foldable.fold op b f l = Foldable.fold op b (f <| l[·]) (List.finRange l.length) := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    simp [Foldable.fold, List.finRange_succ] at *
    rw [ih] ; apply congrArg
    rw [List.foldr_map] ; simp

def tl_bigwedge {α : Type u} {β : Type v} {c} [Foldable c] (f : β → pred α) (s : c β) : pred α :=
  Foldable.fold tl_and tl_true f s

def tl_bigvee {α : Type u} {β : Type v} {c} [Foldable c] (f : β → pred α) (s : c β) : pred α :=
  Foldable.fold tl_or tl_false f s

def tl_until {α : Type u} (p q : pred α) : pred α :=
  fun e i => ∃ k, q e (i + k) ∧ ∀ l, l < k → p e (i + l)

end Lentil

/-! ## Syntax for LTL Notations

    Our notations for LTL formulas intersect with those for plain Lean terms,
    so to avoid potentially ambiguity(?), we define a new syntax category `tlfml`
    for LTL formulas and define macro rules for expanding formulas in `tlfml` into
    Lean terms.
-/

declare_syntax_cat tlfml
syntax (priority := low) term:lead : tlfml
-- Like Lean's parentheses, these record their macro scope in `hygieneInfo`, for a `·` of a term
-- atom inside them; see `Lentil.tlfmlTermAtom?`.
syntax "(" hygieneInfo tlfml ")" : tlfml
syntax "⌜ " term " ⌝" : tlfml
syntax "⌞ " term " ⌟" : tlfml
syntax "⟨ " term " ⟩" : tlfml
syntax "⊤" : tlfml
syntax "⊥" : tlfml
syntax tlfml_heading_op := "¬" <|> "□" <|> "◇" <|> "◯"
syntax:max tlfml_heading_op tlfml:40 : tlfml

-- NOTE: `includeIdent := true` also registers this rule under `ident`, so
-- `tlfml` tries it when `Enabled` is lexed as an ordinary identifier.

-- The trailing space of these keywords is only for printing, as in `Enabled (⌜ g ⌝ ∧ ⟨ a ⟩)`.
meta def Lentil.enabledKeyword : ParserDescr := .nonReservedSymbol "Enabled " true
-- The argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` is now a formula, read as an action by
-- `action_from_tlfml%`. It is `tlfml:lead`, not `tlfml:max`: a term atom has precedence `lead`,
-- so `tlfml:max` would reject `Enabled a`. `lead` still stops before the binary connectives, and a
-- term atom before Lean's binary operators: `Enabled A n ∧ p` is `(Enabled (A n)) ∧ p`.
syntax:max (name := tlfmlEnabled_) Lentil.enabledKeyword tlfml:lead : tlfml

-- HMM why `syntax:arg ... ...:max` does not work, when we need multiple layers like `□ ◇ p`?
syntax:25 tlfml:26 " → " tlfml:25 : tlfml
-- like Lean's `↔`, this binds more loosely than `→` and is non-associative
syntax:20 tlfml:21 " ↔ " tlfml:21 : tlfml
syntax:35 tlfml:36 " ∧ " tlfml:35 : tlfml
syntax:30 tlfml:31 " ∨ " tlfml:30 : tlfml
syntax:29 tlfml:30 " ↝ " tlfml:29 : tlfml
syntax:37 tlfml:38 " 𝑈 " tlfml:37 : tlfml
syntax:27 tlfml:28 " ⇒ " tlfml:27 : tlfml

meta def Lentil.weakFairnessKeyword : ParserDescr := .nonReservedSymbol "𝒲ℱ " true
meta def Lentil.strongFairnessKeyword : ParserDescr := .nonReservedSymbol "𝒮ℱ " true
syntax:arg Lentil.weakFairnessKeyword tlfml:lead : tlfml
syntax:arg Lentil.strongFairnessKeyword tlfml:lead : tlfml

-- Quantifier binders follow Lean's `∃`: `x y`, `x y : α`, `(x : α) (y : β)`, and `_`
-- are accepted, and are expanded by `expandExplicitBinders`. Binder predicates
-- `∀ n > 0, f` and `∃ n < 3, f` follow `Init.BinderPredicates`.
syntax unicode("∀ ", "forall ") explicitBinders ", " tlfml : tlfml
syntax unicode("∃ ", "exists ") explicitBinders ", " tlfml : tlfml
syntax unicode("∀ ", "forall ") binderIdent binderPred ", " tlfml : tlfml
syntax unicode("∃ ", "exists ") binderIdent binderPred ", " tlfml : tlfml

syntax tlfml_bigop := "⋀ " <|> "⋁ "
syntax tlfml_bigop binderIdent " ∈ " term ", " tlfml : tlfml

syntax "[tlfml|" tlfml "]" : term

namespace Lentil

/-- Internal: the argument `f` of `Enabled f`, `𝒲ℱ f` or `𝒮ℱ f`, read as an action.

A Lean term `t` is read through `action_from_term% t`. With `Lentil.Elab.ActionFormula`
(part of `import Lentil`), `f` can also be a temporal formula over the current and the next
state, which becomes `action_of_pred f`. -/
syntax (name := actionFromTlfml) "action_from_tlfml% " tlfml:lead : term

/-- Internal: a Lean term `t` in the argument of `Enabled`, `𝒲ℱ` or `𝒮ℱ`, read as an action. By
default, this is `t` itself. A client can read such terms differently with an elaborator of its own
for this syntax; registered later, it is tried first, and it can defer to the default with
`throwUnsupportedSyntax`.

`t` is the term as the user wrote it. If the user wrote parentheses around it, as in `(hop · 1)`,
`t` keeps the innermost pair. -/
syntax (name := actionFromTerm) "action_from_term% " term:max : term

end Lentil

macro_rules
  | `([tlfml| ( $f:tlfml ) ]) => `([tlfml| $f ])
  | `([tlfml| ⌜ $t:term ⌝ ]) => `(Lentil.state_pred $t)
  | `([tlfml| ⌞ $t:term ⌟ ]) => `(Lentil.pure_pred $t)
  | `([tlfml| ⟨ $t:term ⟩ ]) => `(Lentil.action_pred $t)
  | `([tlfml| ⊤ ]) => `(Lentil.tl_true)
  | `([tlfml| ⊥ ]) => `(Lentil.tl_false)
  | `([tlfml| $op:tlfml_heading_op $f:tlfml ]) => do
    let opterm ← match op with
      | `(tlfml_heading_op|¬) => `(Lentil.tl_not)
      | `(tlfml_heading_op|□) => `(Lentil.always)
      | `(tlfml_heading_op|◇) => `(Lentil.eventually)
      | `(tlfml_heading_op|◯) => `(Lentil.later)
      | _ => Macro.throwUnsupported
    `($opterm [tlfml| $f ])
  | `([tlfml| $f1:tlfml → $f2:tlfml ]) => `(Lentil.tl_implies [tlfml| $f1 ] [tlfml| $f2 ])
  | `([tlfml| $f1:tlfml ↔ $f2:tlfml ]) => `(Lentil.tl_iff [tlfml| $f1 ] [tlfml| $f2 ])
  | `([tlfml| $f1:tlfml ∧ $f2:tlfml ]) => `(Lentil.tl_and [tlfml| $f1 ] [tlfml| $f2 ])
  | `([tlfml| $f1:tlfml ∨ $f2:tlfml ]) => `(Lentil.tl_or [tlfml| $f1 ] [tlfml| $f2 ])
  | `([tlfml| $f1:tlfml 𝑈 $f2:tlfml ]) => `(Lentil.tl_until [tlfml| $f1 ] [tlfml| $f2 ])
  | `([tlfml| ∀ $xs:explicitBinders, $f:tlfml]) => do
    expandExplicitBinders ``Lentil.tl_forall xs (← `([tlfml| $f ]))
  | `([tlfml| ∃ $xs:explicitBinders, $f:tlfml]) => do
    expandExplicitBinders ``Lentil.tl_exists xs (← `([tlfml| $f ]))
  | `([tlfml| ∀ $x:ident $pred:binderPred, $f:tlfml]) =>
    `([tlfml| ∀ $x:ident, ⌞ satisfies_binder_pred% $x $pred ⌟ → $f ])
  -- In both `_` rules, the identifier quotation attaches the fresh macro scope to `a`.
  -- Passing a bare name to `mkIdent` would let the generated binder capture the caller's `a`.
  | `([tlfml| ∀ _ $pred:binderPred, $f:tlfml]) => do
    let a ← withFreshMacroScope `(ident| a)
    `([tlfml| ∀ $a:ident, ⌞ satisfies_binder_pred% $a $pred ⌟ → $f ])
  | `([tlfml| ∃ $x:ident $pred:binderPred, $f:tlfml]) =>
    `([tlfml| ∃ $x:ident, ⌞ satisfies_binder_pred% $x $pred ⌟ ∧ $f ])
  | `([tlfml| ∃ _ $pred:binderPred, $f:tlfml]) => do
    let a ← withFreshMacroScope `(ident| a)
    `([tlfml| ∃ $a:ident, ⌞ satisfies_binder_pred% $a $pred ⌟ ∧ $f ])
  | `([tlfml| $op:tlfml_bigop $x:binderIdent ∈ $l:term, $f:tlfml]) =>
    -- HMM why the `⟨x.raw⟩` coercion does not work here, so that we have to define `binderIdentToFunBinder`?
    match op with
    | `(tlfml_bigop|⋀ ) => do `(Lentil.tl_bigwedge (fun $(← binderIdentToFunBinder x) => [tlfml| $f ]) $l)
    | `(tlfml_bigop|⋁ ) => do `(Lentil.tl_bigvee (fun $(← binderIdentToFunBinder x) => [tlfml| $f ]) $l)
    | _ => Macro.throwUnsupported
  | `([tlfml| $t:term ]) => `($t)

end

/-! ### Reading the argument of `Enabled`, `𝒲ℱ` and `𝒮ℱ` as an action

    The argument `f` of `Enabled f`, `𝒲ℱ f` and `𝒮ℱ f` is parsed as a formula. It can be a Lean
    term or a formula, each with or without parentheses. Parentheses around the argument are
    parsed as *formula parentheses*, `"(" hygieneInfo tlfml ")"`, not as Lean's.

    The argument is read in two steps. First, the macro rules for `Enabled`, `𝒲ℱ` and `𝒮ℱ`
    (after this section) call `expandTlfmlActionArg`. It expands `Enabled f` to
    `tl_enabled (action_from_tlfml% f)`. Then the elaborator of `action_from_tlfml% f` reads `f`.
    Both steps use `tlfmlTermAtom?` to tell the cases apart: it gives the Lean term of `f` if `f`
    is one, and `none` if `f` is a formula with structure.

    1. A Lean term, as in `Enabled a` or `Enabled A n`.
       - The elaborator reads `a` through `action_from_term% a`. By default this is `a` itself. A
         client can register an elaborator of its own for it.
       - An action `a` gives `tl_enabled a`, the same term as before formulas were allowed.
       - With `Lentil.Elab.ActionFormula`, a formula `p : pred σ` gives
         `tl_enabled (action_of_pred p)`, with the check of case 3.
       - A `·` in the term, as in `Enabled hop · 1`, is an error, as in Lean: no parentheses that
         the user wrote take it. A client may read `Enabled hop · 1` with its own rule for
         `Enabled $t:term`, which Lean tries before Lentil's rule.
    2. A Lean term in parentheses, as in `Enabled (hop · 1)`.
       - These are formula parentheses, but they must act as Lean's: `(hop · 1)` is
         `fun x => hop x 1`.
       - `tlfmlTermAtom?` gives the Lean term `(hop · 1)`. Its parentheses are Lean's, with the
         `hygieneInfo` of the formula parentheses.
       - `expandTlfmlActionArg` expands `Enabled (hop · 1)` again, with this term as the
         argument. This is case 1.
       - Lean's `expandParen` then reads the `·`. Lean's parentheses take only a `·` of their own
         macro scope. This is why the new parentheses carry the `hygieneInfo` of the ones that the
         user wrote.
       - A client's rule for `Enabled $t:term` sees the term `(hop · 1)`, as it did when the
         argument was a term.
    3. A formula with structure, as in `Enabled ◯ ⌜ g ⌝` or `𝒲ℱ ∃ n, c n`.
       - Without parentheses, the argument cannot contain a binary connective:
         `Enabled a ∨ b` is `(Enabled a) ∨ b`.
       - The elaborator of `Lentil.Elab.ActionFormula` reads each term atom of `f` that is an
         action as `⟨ · ⟩`. It elaborates `f` as a formula `p`, checks that `p` reads at most two
         states, and gives `action_of_pred p`.
    4. A formula with structure in parentheses, as in `𝒲ℱ (a ∨ b)`.
       - `tlfmlTermAtom?` gives `none`. The parentheses only group, so this is case 3.
       - A Lean term in parentheses inside the formula, as in `𝒲ℱ ((hop · 1) ∨ a)`, gets Lean's
         parentheses as in case 2.

    The elaborator of `action_from_tlfml%` in this file handles cases 1 and 2 when the term is an
    action. This is enough for the definitions of `weak_fairness` and `strong_fairness` below,
    which use `(Enabled a)`. `Lentil.Elab.ActionFormula` replaces it to handle all four cases. That
    file comes later because checking the number of states needs the finite-window instances. -/

public meta section

namespace Lentil

open Elab Term

/-- Extracts a single Lean term from `f`, looking through any surrounding formula parentheses.
Returns `none` for a compound formula such as `a ∨ b`.

For the argument `((hop · 1))` of `Enabled`, the result is the Lean term `(hop · 1)`.
The innermost formula parentheses become Lean term parentheses and keep their original macro
scope (`hygieneInfo`). When the parentheses and `·` share that scope, Lean expands the term to
`fun x => hop x 1`. -/
partial def tlfmlTermAtom? [Monad m] [MonadQuotation m] (f : TSyntax `tlfml) : m (Option Term) := do
  match f with
  | `(tlfml| $t:term) => return some t
  -- NOTE: One pattern for the parentheses. With two, `($h:hygieneInfo $t:term)` and then `( $g )`,
  -- the second one did not match nested parentheses.
  | `(tlfml| ($h:hygieneInfo $g)) =>
    match g with
    | `(tlfml| $t:term) => return some (← withRef f `(($h:hygieneInfo $t)))
    | _ => tlfmlTermAtom? g
  | _ => return none

/-- Expands `Enabled f`, `𝒲ℱ f` or `𝒮ℱ f` by applying the corresponding operator `c`
to `f` read as an action. -/
def expandTlfmlActionArg (c : Name) (f : TSyntax `tlfml) (again : Term → MacroM Term) :
    MacroM Term := do
  -- Run macro expansion again with the parenthesized atom as a Lean term so client rules
  -- such as `Enabled $t:term` can match it.
  if let `(tlfml| ( $_ )) := f then
    if let some t ← tlfmlTermAtom? f then return ← again t
  return ⟨Syntax.mkApp (mkCIdent c) #[← `(action_from_tlfml% $f)]⟩

/-- The default reading of a Lean term `t` in the argument of `Enabled`, `𝒲ℱ` or `𝒮ℱ`:
`t` itself. -/
@[term_elab actionFromTerm] def elabActionFromTerm : TermElab := fun stx expectedType? => do
  let `(action_from_term% $t) := stx | throwUnsupportedSyntax
  elabTerm t expectedType?

/-- Reads the argument of `Enabled`, `𝒲ℱ` or `𝒮ℱ` when it is a Lean term, which must then be an
action. `Lentil.Elab.ActionFormula` replaces this elaborator. -/
@[term_elab actionFromTlfml] def elabActionFromTlfmlOfTerm : TermElab := fun stx expectedType? => do
  let `(action_from_tlfml% $f) := stx | throwUnsupportedSyntax
  let some t ← tlfmlTermAtom? f
    | throwErrorAt f "reading this formula as an action needs `Lentil.Elab.ActionFormula`, \
        which `import Lentil` includes"
  elabTerm (← `(action_from_term% $t)) expectedType?

end Lentil

end

@[expose] public section

-- The rules for `𝒲ℱ` and `𝒮ℱ` follow their definitions below.
macro_rules
  | `([tlfml| Enabled $f:tlfml ]) =>
    Lentil.expandTlfmlActionArg ``Lentil.tl_enabled f fun t => `([tlfml| Enabled $t:term ])

-- these definitions are not necessarily required, but for delaboration purposes
def Lentil.leads_to {α : Type u} (p q : Lentil.pred α) : Lentil.pred α := [tlfml| □ (p → ◇ q) ]
def Lentil.always_implies {α : Type u} (p q : Lentil.pred α) : Lentil.pred α := [tlfml| □ (p → q) ]
def Lentil.weak_fairness {α : Type u} (a : action α) : pred α := [tlfml| □ ((□ (Enabled a)) → ◇ ⟨a⟩)]
def Lentil.strong_fairness {α : Type u} (a : action α) : pred α := [tlfml| □ ((□ ◇ (Enabled a)) → ◇ ⟨a⟩)]

macro_rules
  | `([tlfml| $f1:tlfml ↝ $f2:tlfml ]) => `(Lentil.leads_to [tlfml| $f1 ] [tlfml| $f2 ])
  | `([tlfml| $f1:tlfml ⇒ $f2:tlfml ]) => `(Lentil.always_implies [tlfml| $f1 ] [tlfml| $f2 ])
  | `([tlfml| 𝒲ℱ $f:tlfml ]) =>
    Lentil.expandTlfmlActionArg ``Lentil.weak_fairness f fun t => `([tlfml| 𝒲ℱ $t:term ])
  | `([tlfml| 𝒮ℱ $f:tlfml ]) =>
    Lentil.expandTlfmlActionArg ``Lentil.strong_fairness f fun t => `([tlfml| 𝒮ℱ $t:term ])

/- NOTE: we can use something fancier like `ᴛʟᴀ`, but currently these characters cannot be
   easily typed in Lean VSCode extension, so anyway -/
-- NOTE: `atomic` rewinds the input if the left formula or the following operator
-- (`|-tl-`, `|-tl[0]-`, or `=tl=`) fails to parse. When the operator is absent,
-- Lean can still parse `Enabled n` as an ordinary function call.
syntax:max atomic(tlfml:max " |-tl- ") tlfml:max : term
syntax:55 "|-tl- " tlfml:55 : term
syntax:max atomic(tlfml:max " |-tl[0]- ") tlfml:max : term
syntax:55 "|-tl[0]- " tlfml:55 : term
syntax:max atomic(tlfml:max " =tl= ") tlfml:max : term
syntax term " |=tl[" term "]" noWs "=" tlfml : term
syntax term " |=tl= " tlfml : term

macro_rules
  | `($f1:tlfml |-tl- $f2:tlfml) => `(Lentil.pred_implies [tlfml| $f1 ] [tlfml| $f2 ])
  | `(|-tl- $f1:tlfml) => `(Lentil.valid [tlfml| $f1 ])
  | `($f1:tlfml |-tl[0]- $f2:tlfml) => `(Lentil.pred_implies_initial [tlfml| $f1 ] [tlfml| $f2 ])
  | `(|-tl[0]- $f1:tlfml) => `(Lentil.valid_initial [tlfml| $f1 ])
  | `($f1:tlfml =tl= $f2:tlfml) => `([tlfml| $f1 ] = [tlfml| $f2 ])
  | `($e:term |=tl[$i:term]= $f:tlfml) => `(Lentil.exec.satisfies [tlfml| $f ] $e $i)
  | `($e:term |=tl= $f:tlfml) => `(Lentil.exec.satisfies [tlfml| $f ] $e 0)

end

/-! ## Pretty-Printing for LTL Notations

    Everything below runs at elaboration time only, so it lives in the `meta`
    phase of this module. -/

public meta section

/-- Converting a syntax in `term` category into `tlfml`.
    This is useful in the cases where we want to eliminate the redundant `[tlfml| ... ]`
    wrapper of some sub-formula when it is inside a `tlfml`. -/
def Lentil.syntax_term_to_tlfml [Monad m] [MonadQuotation m] (stx : TSyntax `term) : m (TSyntax `tlfml) := do
  match stx with
  | `([tlfml| $f:tlfml ]) => pure f
  | `(term|$t:term) => `(tlfml| $t:term )

/-- Converting a syntax in `term` category into `tlfml`,
    by inserting `[tlfml| ... ]` wrapper if needed.  -/
def Lentil.syntax_tlfml_to_term [Monad m] [MonadQuotation m] (stx : TSyntax `tlfml) : m (TSyntax `term) := do
  match stx with
  | `(tlfml| $t:term ) => pure t
  | f => `(term|[tlfml| $f:tlfml ])

-- taken from https://github.com/leanprover/vstte2024/blob/main/Imp/Expr/Delab.lean
open PrettyPrinter.Delaborator SubExpr in
def annAsTerm {any} (stx : TSyntax any) : DelabM (TSyntax any) :=
  (⟨·⟩) <$> annotateTermInfo ⟨stx.raw⟩

open PrettyPrinter.Delaborator SubExpr in
def Lentil.delab_binder_body_as_tlfml : DelabM (Ident × TSyntax `tlfml) := do
  let f ← getExpr
  -- Like `skippingBinders` in Lean's `delabAppMatch`, eta-expand before choosing a binder name.
  -- Each temporal binder consumes only the first argument of its function.
  let lam ← if f.isLambda then pure f else do
    let .forallE _ domain _ bi ← Meta.whnf (← Meta.inferType f) | failure
    Meta.withLocalDecl `x bi domain fun x =>
      Meta.mkLambdaFVars #[x] (mkApp f x)
  withTheReader SubExpr (fun ctx => { ctx with expr := lam }) do
    withBindingBodyUnusedName fun a => do
      return (⟨a⟩, ← Lentil.syntax_term_to_tlfml (← delab))

open PrettyPrinter.Delaborator SubExpr in
def Lentil.delab_tlfml_app
    (check_applicable : Expr → Nat → Bool)
    (inner : DelabM (TSyntax `tlfml)) : Delab :=
  whenPPOption (fun o => o.get lentil.pp.useDelab.name true) do
    let e ← getExpr
    if check_applicable e 0
    then inner >>= Lentil.syntax_tlfml_to_term
    else whenPPOption (fun o => o.get lentil.pp.autoRenderSatisfies.name true) do
      if check_applicable e 1
      then
        let res ← withAppFn inner
        let e ← withAppArg delab
        `(term| $e |=tl= $res)
      else failure

-- heavily inspired by https://github.com/leanprover/vstte2024/blob/main/Imp/Expr/Delab.lean
open PrettyPrinter.Delaborator SubExpr in
partial def delab_tlfml_inner : DelabM (TSyntax `tlfml) := do
  let e ← getExpr
  let stx ← do
    /- NOTE: we could get rid of the nesting of `withAppFn` and `withAppArg`
       by having something more general, but currently doing so does not
       give much benefit -/
    -- let argstxs ← withAppFnArgs (pure []) fun l => do
    --   let x ← delab_tlfml_inner
    --   pure <| x :: l
    let fn := e.getAppFn'.constName
    match fn with
    | ``Lentil.tl_true => `(tlfml| ⊤ )
    | ``Lentil.tl_false => `(tlfml| ⊥ )
    | ``Lentil.state_pred | ``Lentil.pure_pred | ``Lentil.action_pred =>
      let t ← withAppArg delab
      match fn with
      | ``Lentil.state_pred => `(tlfml| ⌜ $t:term ⌝ )
      | ``Lentil.pure_pred => `(tlfml| ⌞ $t:term ⌟ )
      | ``Lentil.action_pred => `(tlfml| ⟨ $t:term ⟩ )
      | _ => unreachable!
    | ``Lentil.tl_enabled | ``Lentil.weak_fairness | ``Lentil.strong_fairness =>
      let f ← withAppArg do
        if (← getExpr).isAppOfArity' ``Lentil.action_of_pred 2 then
          let f ← withAppArg delab_tlfml_inner
          match f with
          -- Keep `action_of_pred p` by falling through to the term printer. Printing `𝒲ℱ p`
          -- would require a finite-window instance for `p` when read back.
          | `(tlfml| $_:term) => pure ()
          -- A formula atom such as `⌜g⌝` already forms a complete argument to `𝒲ℱ`.
          | `(tlfml| ⌜ $_ ⌝) | `(tlfml| ⌞ $_ ⌟) | `(tlfml| ⟨ $_ ⟩) | `(tlfml| ⊤) | `(tlfml| ⊥) => return f
          -- Group compound formulas so `𝒲ℱ (⟨a⟩ ∨ ⟨b⟩)` takes the whole disjunction.
          | _ => return ← `(tlfml| ( $f ))
        -- Print the original action argument as a Lean term.
        `(tlfml| $(← delab):term)
      match fn with
      | ``Lentil.tl_enabled => `(tlfml| Enabled $f )
      | ``Lentil.weak_fairness => `(tlfml| 𝒲ℱ $f )
      | ``Lentil.strong_fairness => `(tlfml| 𝒮ℱ $f )
      | _ => unreachable!
    | ``Lentil.tl_not | ``Lentil.always | ``Lentil.eventually | ``Lentil.later =>
      let f ← withAppArg delab_tlfml_inner
      match fn with
      | ``Lentil.tl_not => `(tlfml| ¬ $f:tlfml )
      | ``Lentil.always => `(tlfml| □ $f:tlfml )
      | ``Lentil.eventually => `(tlfml| ◇ $f:tlfml )
      | ``Lentil.later => `(tlfml| ◯ $f:tlfml )
      | _ => unreachable!
    | ``Lentil.tl_and | ``Lentil.tl_or | ``Lentil.tl_implies | ``Lentil.tl_iff | ``Lentil.leads_to | ``Lentil.tl_until | ``Lentil.always_implies =>
      let f1 ← withAppFn <| withAppArg delab_tlfml_inner
      let f2 ← withAppArg delab_tlfml_inner
      match fn with
      | ``Lentil.tl_and => `(tlfml| $f1:tlfml ∧ $f2:tlfml)
      | ``Lentil.tl_or => `(tlfml| $f1:tlfml ∨ $f2:tlfml)
      | ``Lentil.tl_implies => `(tlfml| $f1:tlfml → $f2:tlfml)
      | ``Lentil.tl_iff => `(tlfml| $f1:tlfml ↔ $f2:tlfml)
      | ``Lentil.leads_to => `(tlfml| $f1:tlfml ↝ $f2:tlfml)
      | ``Lentil.tl_until => `(tlfml| $f1:tlfml 𝑈 $f2:tlfml)
      | ``Lentil.always_implies => `(tlfml| $f1:tlfml ⇒ $f2:tlfml)
      | _ => unreachable!
    | ``Lentil.tl_forall | ``Lentil.tl_exists =>
      let (a, stx) ← withAppArg Lentil.delab_binder_body_as_tlfml
      -- like Lean's `∃`, show the binder type only under `pp.funBinderTypes`
      let ty? ← if ← getPPOption getPPFunBinderTypes then some <$> withNaryArg 0 delab else pure none
      -- merge a directly nested quantifier of the same kind, e.g. `∀ a, ∀ b, f` into
      -- `∀ a b, f`, `∀ (a : α), ∀ (b : β), f` into `∀ (a : α) (b : β), f`, and
      -- `∀ (a : α), ∀ (b : α), f` into `∀ (a b : α), f`; the parser expands each back to the
      -- same nesting, re-elaborating `α` for every binder as the nested form does
      match fn, ty? with
      | ``Lentil.tl_forall, none =>
        match stx with
        | `(tlfml| ∀ $xs:binderIdent*, $f) => `(tlfml| ∀ $a:ident $xs*, $f )
        | _ => `(tlfml| ∀ $a:ident, $stx )
      | ``Lentil.tl_forall, some t =>
        match stx with
        | `(tlfml| ∀ ($ys:binderIdent* : $t') $bs:bracketedExplicitBinders*, $f) =>
          if t'.raw == t.raw then `(tlfml| ∀ ($a:ident $ys* : $t) $bs*, $f )
          else `(tlfml| ∀ ($a:ident : $t) ($ys* : $t') $bs*, $f )
        | _ => `(tlfml| ∀ ($a:ident : $t), $stx )
      | ``Lentil.tl_exists, none =>
        match stx with
        | `(tlfml| ∃ $xs:binderIdent*, $f) => `(tlfml| ∃ $a:ident $xs*, $f )
        | _ => `(tlfml| ∃ $a:ident, $stx )
      | ``Lentil.tl_exists, some t =>
        match stx with
        | `(tlfml| ∃ ($ys:binderIdent* : $t') $bs:bracketedExplicitBinders*, $f) =>
          if t'.raw == t.raw then `(tlfml| ∃ ($a:ident $ys* : $t) $bs*, $f )
          else `(tlfml| ∃ ($a:ident : $t) ($ys* : $t') $bs*, $f )
        | _ => `(tlfml| ∃ ($a:ident : $t), $stx )
      | _, _ => unreachable!
    | ``Lentil.tl_bigwedge | ``Lentil.tl_bigvee =>
      let (a, stx) ← withAppFn <| withAppArg Lentil.delab_binder_body_as_tlfml
      let l ← withAppArg delab
      match fn with
      | ``Lentil.tl_bigwedge => do `(tlfml| ⋀ $a:ident ∈ $l, $stx )
      | ``Lentil.tl_bigvee => do `(tlfml| ⋁ $a:ident ∈ $l, $stx )
      | _ => unreachable!
    | _ =>
      -- in this case, `e` may not even be an `.app`, so directly delab it
      -- with `Lentil.syntax_term_to_tlfml` might look nicer
      Lentil.syntax_term_to_tlfml (← delab)
  annAsTerm stx

open PrettyPrinter.Delaborator SubExpr in
partial def delab_tlfml : Delab := Lentil.delab_tlfml_app (fun e offset =>
  -- need to consider implicit arguments below in comparing `e.getAppNumArgs'`
  let fn := e.getAppFn.constName;
    (List.elem fn [``Lentil.state_pred, ``Lentil.pure_pred, ``Lentil.action_pred, ``Lentil.tl_enabled, ``Lentil.weak_fairness,
        ``Lentil.strong_fairness, ``Lentil.tl_not, ``Lentil.always, ``Lentil.eventually, ``Lentil.later]
      && e.getAppNumArgs' == 2 + offset) ||
    (List.elem fn [``Lentil.tl_and, ``Lentil.tl_or, ``Lentil.tl_implies, ``Lentil.tl_iff, ``Lentil.leads_to, ``Lentil.tl_until, ``Lentil.always_implies,
        ``Lentil.tl_forall, ``Lentil.tl_exists]
      && e.getAppNumArgs' == 3 + offset) ||
    (List.elem fn [``Lentil.tl_true, ``Lentil.tl_false]
      && e.getAppNumArgs' == 1 + offset) ||
    (List.elem fn [``Lentil.tl_bigwedge, ``Lentil.tl_bigvee]
      && e.getAppNumArgs' == 6 + offset)
  ) delab_tlfml_inner

attribute [delab app.Lentil.state_pred, delab app.Lentil.pure_pred, delab app.Lentil.action_pred, delab app.Lentil.tl_enabled, delab app.Lentil.weak_fairness, delab app.Lentil.strong_fairness] delab_tlfml
attribute [delab app.Lentil.tl_not, delab app.Lentil.always, delab app.Lentil.eventually, delab app.Lentil.later] delab_tlfml
attribute [delab app.Lentil.tl_and, delab app.Lentil.tl_or, delab app.Lentil.tl_implies, delab app.Lentil.tl_iff, delab app.Lentil.leads_to, delab app.Lentil.tl_until, delab app.Lentil.always_implies] delab_tlfml
attribute [delab app.Lentil.tl_true, delab app.Lentil.tl_false] delab_tlfml
attribute [delab app.Lentil.tl_forall, delab app.Lentil.tl_exists] delab_tlfml
attribute [delab app.Lentil.tl_bigwedge, delab app.Lentil.tl_bigvee] delab_tlfml

@[app_unexpander Lentil.pred_implies] def Lentil.unexpand_pred_implies : Lean.PrettyPrinter.Unexpander
  | `($_ $stx1 $stx2) => do `(($(← Lentil.syntax_term_to_tlfml stx1)) |-tl- ($(← Lentil.syntax_term_to_tlfml stx2)))
  | _ => throw ()

@[app_unexpander Lentil.pred_implies_initial] def Lentil.unexpand_pred_implies_initial : Lean.PrettyPrinter.Unexpander
  | `($_ $stx1 $stx2) => do `(($(← Lentil.syntax_term_to_tlfml stx1)) |-tl[0]- ($(← Lentil.syntax_term_to_tlfml stx2)))
  | _ => throw ()

@[app_unexpander Lentil.valid] def Lentil.unexpand_valid : Lean.PrettyPrinter.Unexpander
  | `($_ $stx) => do `(|-tl- ($(← Lentil.syntax_term_to_tlfml stx)))
  | _ => throw ()

@[app_unexpander Lentil.valid_initial] def Lentil.unexpand_valid_initial : Lean.PrettyPrinter.Unexpander
  | `($_ $stx) => do `(|-tl[0]- ($(← Lentil.syntax_term_to_tlfml stx)))
  | _ => throw ()

@[app_unexpander Lentil.exec.satisfies] def Lentil.unexpand_satisfies : Lean.PrettyPrinter.Unexpander
  | `($_ $stx1 $stx2 0) => do `($stx2 |=tl= $(← Lentil.syntax_term_to_tlfml stx1))
  | `($_ $stx1 $stx2 $i) => do `($stx2 |=tl[$i]= $(← Lentil.syntax_term_to_tlfml stx1))
  | _ => throw ()

@[app_unexpander Eq] def Lentil.unexpand_tl_eq : Lean.PrettyPrinter.Unexpander
  | `($_ [tlfml| $f1:tlfml ] [tlfml| $f2:tlfml ]) => `(($f1) =tl= ($f2))
  | `($_ [tlfml| $f1:tlfml ] $t2:term) => do `(($f1) =tl= ($(← `(tlfml| $t2:term ))))
  | `($_ $t1:term [tlfml| $f2:tlfml ]) => do `(($(← `(tlfml| $t1:term ))) =tl= ($f2))
  | _ => throw ()       -- NOTE: we don't want all equalities to be rendered into equalities between LTL formulas!

/-- info: Nat.zero.succ = Nat.zero : Prop -/
#guard_msgs in
#check (Nat.succ Nat.zero = Nat.zero)

-- taken from https://github.com/leanprover/vstte2024/blob/main/Imp/Expr/Syntax.lean
open PrettyPrinter Parenthesizer in
@[category_parenthesizer tlfml]
def tlfml.parenthesizer : CategoryParenthesizer | prec => do
  maybeParenthesize `tlfml true wrapParens prec $
    parenthesizeCategoryCore `tlfml prec
where
  wrapParens (stx : Syntax) : Syntax := Unhygienic.run do
    let pstx ← `(($(⟨stx⟩)))
    return pstx.raw.setInfo (SourceInfo.fromRef stx)
