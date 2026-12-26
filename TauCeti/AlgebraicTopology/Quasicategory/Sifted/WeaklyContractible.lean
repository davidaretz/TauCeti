/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Sifted
import TauCeti.AlgebraicTopology.Quasicategory.Final.RightAnodyne
import TauCeti.AlgebraicTopology.Quasicategory.Product
import TauCeti.AlgebraicTopology.SimplicialSet.AnodyneExtensions.WeakHomotopyEquivalence
import TauCeti.AlgebraicTopology.SimplicialSet.Homotopy.Basic
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence

/-!
# Sifted quasicategories are weakly contractible

A sifted quasicategory `K` is weakly contractible (`SSet.IsSifted.isWeaklyContractible`). Its
diagonal is final, hence a weak homotopy equivalence, and both projections `K ⊗ K ⟶ K` restrict to
the identity along it. So the two projections become homotopic after composition with any map
`g : K ⟶ Z` to a Kan complex. Restricting such a homotopy to the slice `K ⊗ {x}` contracts `g` to
the constant map at `g x`.

The argument uses only that `K` is nonempty and that its diagonal is a weak homotopy equivalence
(`SSet.isWeaklyContractible_of_isWeakHomotopyEquivalence_diag`). Nonemptiness cannot be omitted,
since the diagonal of the empty simplicial set is an isomorphism. The converse of the first
statement fails: the nerve of the walking span `y ⟵ x ⟶ z` is weakly contractible, as `x` is
initial, but it is not sifted, as no object receives maps from both `y` and `z`.

## References

* J. Lurie, *Higher Topos Theory*, Proposition 5.5.8.7.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

/-- A nonempty simplicial set whose diagonal is a weak homotopy equivalence is weakly
contractible. -/
theorem isWeaklyContractible_of_isWeakHomotopyEquivalence_diag {K : SSet.{u}} (hK : K.Nonempty)
    [IsWeakHomotopyEquivalence (lift (𝟙 K) (𝟙 K))] : IsWeaklyContractible K := by
  obtain ⟨x⟩ := hK
  -- Every map to a Kan complex is homotopic to the constant map at its value on `x`.
  have key {Z : SSet.{u}} [KanComplex Z] (g : K ⟶ Z) :
      Nonempty (Homotopy g (const (g.app _ x))) := by
    obtain ⟨H⟩ := IsWeakHomotopyEquivalence.nonempty_homotopy (lift (𝟙 K) (𝟙 K))
      (h := fst K K ≫ g) (h' := snd K K ≫ g) ⟨.ofEq (by simp)⟩
    have H' := H.precomp (lift (𝟙 K) (const x))
    rw [lift_fst_assoc, lift_snd_assoc, Category.id_comp, const_comp] at H'
    exact ⟨H'⟩
  -- Hence the inclusion of `x` is a weak homotopy equivalence.
  have : IsWeakHomotopyEquivalence (const x : Δ[0] ⟶ K) := by
    rw [isWeakHomotopyEquivalence_iff_homotopy]
    refine fun Z _ ↦ ⟨fun g ↦ ⟨const (yonedaEquiv g), ⟨.ofEq ?_⟩⟩, fun h h' ⟨H⟩ ↦ ?_⟩
    · exact congrArg _ (yonedaEquiv.injective (yonedaEquiv_const _))
    · obtain ⟨H₁⟩ := key h
      obtain ⟨H₂⟩ := key h'
      have H' := H.precomp (stdSimplex.isTerminalObj₀.from K)
      rw [const_comp, const_comp, comp_const, comp_const] at H'
      obtain ⟨H₂⟩ := H₂.nonempty_symm
      obtain ⟨H'⟩ := H'.nonempty_trans H₂
      exact H₁.nonempty_trans H'
  exact (isWeaklyContractible_iff_of_isWeakHomotopyEquivalence (const x : Δ[0] ⟶ K)).1
    inferInstance

/-- **A sifted quasicategory is weakly contractible.** -/
instance IsSifted.isWeaklyContractible (K : SSet.{u}) [K.Quasicategory] [IsSifted K] :
    IsWeaklyContractible K := by
  have : Mono (lift (𝟙 K) (𝟙 K)) := mono_of_mono_fac (lift_fst (𝟙 K) (𝟙 K))
  have : IsWeakHomotopyEquivalence (lift (𝟙 K) (𝟙 K)) :=
    (rightAnodyneExtensions_le_anodyneExtensions _
      ((isFinal_iff_rightAnodyneExtensions _).1 IsSifted.isFinal_diag)).isWeakHomotopyEquivalence
  exact isWeaklyContractible_of_isWeakHomotopyEquivalence_diag IsSifted.nonempty

end SSet
