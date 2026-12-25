/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic

/-!
# Products of weak homotopy equivalences

The product of a weak homotopy equivalence `f : X ⟶ Y` with a simplicial set `W` is a weak homotopy
equivalence, by adjunction: maps `W ⊗ X ⟶ Z` into a Kan complex and homotopies between them are
maps `X ⟶ Fun(W, Z)` and homotopies between those, and `Fun(W, Z)` is a Kan complex. Hence a product
of two weak homotopy equivalences is one, and a product of two weakly contractible simplicial sets
is weakly contractible.

## References

* P. G. Goerss and J. F. Jardine, *Simplicial Homotopy Theory*, Section I.7.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonoidalClosed Simplicial

namespace SSet

variable {W X Y : SSet.{u}}

namespace IsWeakHomotopyEquivalence

variable (W) in
/-- The product of a simplicial set with a weak homotopy equivalence is a weak homotopy
equivalence. -/
instance whiskerLeft (f : X ⟶ Y) [IsWeakHomotopyEquivalence f] :
    IsWeakHomotopyEquivalence (W ◁ f) := by
  rw [isWeakHomotopyEquivalence_iff_homotopy]
  refine fun Z _ ↦ ⟨fun g ↦ ?_, fun h h' H ↦ ?_⟩
  · obtain ⟨h, ⟨H⟩⟩ := exists_homotopy f (curry g)
    have H' := H.uncurry
    rw [uncurry_natural_left, uncurry_curry] at H'
    exact ⟨uncurry h, ⟨H'⟩⟩
  · obtain ⟨H⟩ := H
    have H' := H.curry
    rw [curry_natural_left, curry_natural_left] at H'
    obtain ⟨K⟩ := nonempty_homotopy f ⟨H'⟩
    have K' := K.uncurry
    rw [uncurry_curry, uncurry_curry] at K'
    exact ⟨K'⟩

variable (W) in
/-- The product of a weak homotopy equivalence with a simplicial set is a weak homotopy
equivalence. -/
instance whiskerRight (f : X ⟶ Y) [IsWeakHomotopyEquivalence f] :
    IsWeakHomotopyEquivalence (f ▷ W) := by
  have h : f ▷ W = (β_ X W).hom ≫ W ◁ f ≫ (β_ W Y).hom := by simp
  rw [h]
  infer_instance

/-- The product of two weak homotopy equivalences is a weak homotopy equivalence. -/
instance tensorHom {W' : SSet.{u}} (g : W ⟶ W') (f : X ⟶ Y) [IsWeakHomotopyEquivalence g]
    [IsWeakHomotopyEquivalence f] : IsWeakHomotopyEquivalence (g ⊗ₘ f) := by
  rw [tensorHom_def]
  infer_instance

end IsWeakHomotopyEquivalence

/-- The product of two weakly contractible simplicial sets is weakly contractible. -/
instance IsWeaklyContractible.tensorObj [IsWeaklyContractible W] [IsWeaklyContractible X] :
    IsWeaklyContractible (W ⊗ X) :=
  (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence
    (W ◁ stdSimplex.isTerminalObj₀.from X)).2
    (.of_iso ((ρ_ W).symm ≪≫ whiskerLeftIso W
      (isTerminalTensorUnit.uniqueUpToIso stdSimplex.isTerminalObj₀)))

end SSet
