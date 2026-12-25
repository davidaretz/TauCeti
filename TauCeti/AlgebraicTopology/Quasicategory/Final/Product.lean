/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Product
public import TauCeti.AlgebraicTopology.Quasicategory.Sifted
import TauCeti.AlgebraicTopology.Quasicategory.Final.TrivialFibrationCancellation
import TauCeti.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product

/-!
# Products of final maps

The comma simplicial set of a product of maps is the product of their comma simplicial sets
(`SSet.comma.tensorIso`), and a product of weakly contractible simplicial sets is weakly
contractible. Hence a product of final maps is final (`SSet.IsFinal.tensorHom`), and a
product of sifted quasicategories is sifted (`SSet.IsSifted.tensorObj`), as its diagonal is the
product of the two diagonals up to exchanging the middle factors.

## References

* J. Lurie, *Higher Topos Theory*, Corollary 4.1.1.13 and Definition 5.5.8.1.
-/

public section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory MorphismProperty Simplicial

namespace SSet

variable {A A' B B' : SSet.{u}}

@[reassoc]
private lemma join_map_id_comp {K X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    join.map (𝟙 K) (f ≫ g) = join.map (𝟙 K) f ≫ join.map (𝟙 K) g := by
  rw [← join.map_comp, Category.comp_id]

/-- The comma simplicial set of a product of two maps under a vertex `b` is the product of their
comma simplicial sets under the components of `b`. -/
noncomputable def comma.tensorIso (i : A ⟶ B) (i' : A' ⟶ B') (b : (B ⊗ B') _⦋0⦌) :
    comma (i ⊗ₘ i') b ≅ comma i ((fst B B').app _ b) ⊗ comma i' ((snd B B').app _ b) where
  hom := CartesianMonoidalCategory.lift
    (comma.lift (comma.π _ _ ≫ fst _ _) (comma.coneMap _ _ ≫ fst _ _) (by simp) (by simp))
    (comma.lift (comma.π _ _ ≫ snd _ _) (comma.coneMap _ _ ≫ snd _ _) (by simp) (by simp))
  inv := comma.lift (comma.π _ _ ⊗ₘ comma.π _ _)
    (CartesianMonoidalCategory.lift (join.map (𝟙 _) (fst _ _) ≫ comma.coneMap _ _)
      (join.map (𝟙 _) (snd _ _) ≫ comma.coneMap _ _))
    (by ext : 1 <;> simp) (by ext : 1 <;> simp)
  hom_inv_id := by
    apply comma.hom_ext
    · ext : 1 <;> simp
    · ext : 1
      · simp only [join_map_id_comp, Category.assoc, comma.map_lift_coneMap, lift_fst,
          ← join_map_id_comp_assoc]
        simp
      · simp only [join_map_id_comp, Category.assoc, comma.map_lift_coneMap, lift_snd,
          ← join_map_id_comp_assoc]
        simp
  inv_hom_id := by
    ext : 1 <;> apply comma.hom_ext
    all_goals simp [join_map_id_comp]

/-- **A product of final maps is final.** -/
theorem IsFinal.tensorHom {i : A ⟶ B} {i' : A' ⟶ B'} (hi : IsFinal i) (hi' : IsFinal i') :
    IsFinal (i ⊗ₘ i') :=
  (isFinal_iff _).2 fun b ↦ by
    have := (isFinal_iff i).1 hi ((fst B B').app _ b)
    have := (isFinal_iff i').1 hi' ((snd B B').app _ b)
    exact .of_iso (comma.tensorIso i i' b).symm

/-- **A product of sifted quasicategories is sifted.** -/
instance IsSifted.tensorObj (K L : SSet.{u}) [K.Quasicategory] [L.Quasicategory]
    [IsSifted K] [IsSifted L] : IsSifted (K ⊗ L) := by
  obtain ⟨x⟩ := IsSifted.nonempty (K := K)
  obtain ⟨y⟩ := IsSifted.nonempty (K := L)
  have h : lift (𝟙 (K ⊗ L)) (𝟙 (K ⊗ L)) =
      (lift (𝟙 K) (𝟙 K) ⊗ₘ lift (𝟙 L) (𝟙 L)) ≫ tensorμ K K L L := by
    ext : 1 <;> ext : 1 <;> simp [tensorμ]
  have : IsIso (tensorμ K K L L) :=
    ⟨tensorδ K K L L, tensorμ_tensorδ K K L L, tensorδ_tensorμ K K L L⟩
  refine ⟨⟨(x, y)⟩, ?_⟩
  rw [h, isFinal_postcomp_iff_of_rlp_monomorphisms (rlp_of_isIso _ _)]
  exact (IsSifted.isFinal_diag (K := K)).tensorHom IsSifted.isFinal_diag

end SSet
