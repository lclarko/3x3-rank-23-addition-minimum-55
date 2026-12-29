module
public import Mission53.Projection
/-! A condition basis, its restricted lower bound and its active capacity. -/
@[expose] public section
namespace Mission53
structure BoundRow where
  index : Nat
  basis : List Nat
  lower : Nat
  cap : Nat

end Mission53
