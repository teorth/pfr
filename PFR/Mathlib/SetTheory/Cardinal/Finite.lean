module

public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Tactic.Positivity.Core

public meta section

namespace Mathlib.Meta.Positivity
open Qq Lean Meta

/-- Extension for `Nat.card`. `Nat.card α` is positive if `α` is nonempty and finite. -/
@[positivity Nat.card _]
meta def evalNatCard : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Nat.card $β) =>
    let _instβno ← synthInstanceQ q(Nonempty $β)
    let _instβfin ← synthInstanceQ q(Finite $β)
    assumeInstancesCommute
    return .nonzero q((Nat.card_pos (α := $β)).ne')
  | _ => throwError "not Nat.card"

example {α : Type*} [Nonempty α] [Finite α] : 0 < Nat.card α := by positivity
example {α : Type*} : 0 ≤ Nat.card α := by positivity

end Mathlib.Meta.Positivity
