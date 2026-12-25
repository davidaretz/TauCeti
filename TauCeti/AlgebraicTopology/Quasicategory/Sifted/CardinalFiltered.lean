/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Quasicategory.Sifted
public import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered
import TauCeti.AlgebraicTopology.SimplicialSet.CardinalFiltered.WeaklyContractible
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Associator
import TauCeti.AlgebraicTopology.SimplicialSet.Join.Finite
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits

/-!
# Filtered quasicategories are sifted

Let `κ` be an infinite cardinal. The diagonal `K ⟶ K ⊗ K` of a `κ`-filtered simplicial set `K` is
final (`SSet.IsCardinalFiltered.isFinal_diag`), so a `κ`-filtered quasicategory is sifted
(`SSet.IsCardinalFiltered.isSifted`).

For vertices `x` and `y` of `K`, the fibre product `K ×_{K ⊗ K} (K ⊗ K)_{(x, y)/}` is weakly
contractible because every diagram in it, indexed by a finite simplicial set `Y`, extends to the
cone `Y ⋆ Δ[0]` (`SSet.isWeaklyContractible_of_exists_join_extension`). Indeed such a diagram is a
diagram in `K` indexed by the finite simplicial set `(Δ[0] ⋆ Y) ⨿_Y (Δ[0] ⋆ Y)`, sending the two
cone points to `x` and `y`. As `K` is filtered it extends to the cone on this simplicial set, which
contains two copies of `(Δ[0] ⋆ Y) ⋆ Δ[0] ≅ Δ[0] ⋆ (Y ⋆ Δ[0])` glued along `Y ⋆ Δ[0]`.

The converse fails: the nerve of `SimplexCategoryᵒᵖ` is sifted
(`SSet.isSifted_nerve_simplexCategory_op`), but it is not filtered, since the two face maps
`⦋1⦌ ⟶ ⦋0⦌` of `SimplexCategoryᵒᵖ` are not equalized by any map out of `⦋0⦌`.

## References

* J. Lurie, *Higher Topos Theory*, Example 5.5.8.3 and Proposition 5.3.1.22.
-/

public section

universe w u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial

namespace SSet

variable {K : SSet.{u}}

/-- If every finite diagram in `K` has a cocone, so does every finite diagram in the fibre products
`K ×_{K ⊗ K} (K ⊗ K)_{(x, y)/}`. -/
private lemma exists_join_extension_comma_diag
    (hK : ∀ ⦃Y : SSet.{u}⦄ [Y.Finite] (f : Y ⟶ K), ∃ F : join Y Δ[0] ⟶ K, join.inl _ _ ≫ F = f)
    (z : (K ⊗ K) _⦋0⦌) {Y : SSet.{u}} [Y.Finite] (f : Y ⟶ comma (lift (𝟙 K) (𝟙 K)) z) :
    ∃ F : join Y Δ[0] ⟶ comma (lift (𝟙 K) (𝟙 K)) z, join.inl _ _ ≫ F = f := by
  let i : K ⟶ K ⊗ K := lift (𝟙 K) (𝟙 K)
  let a := f ≫ comma.π i z
  let c : join Δ[0] Y ⟶ K ⊗ K := join.map (𝟙 _) f ≫ comma.coneMap i z
  have hc₀ : join.inl _ _ ≫ c = const z := by
    rw [join.inl_map_assoc, Category.id_comp, comma.inl_coneMap]
  have hc₁ : join.inr _ _ ≫ c = a ≫ i := by
    rw [join.inr_map_assoc, comma.inr_coneMap, Category.assoc]
  -- Extend the diagram on two cones on `Y`, glued along `Y`, to its cone.
  have : (pushout (join.inr Δ[0] Y) (join.inr Δ[0] Y)).Finite :=
    finite_of_epi (coprod.desc (pushout.inl (join.inr Δ[0] Y) (join.inr Δ[0] Y)) (pushout.inr _ _))
  obtain ⟨G, hG⟩ := hK (pushout.desc (c ≫ fst _ _) (c ≫ snd _ _) (by
    rw [reassoc_of% hc₁, reassoc_of% hc₁]; simp [i]) :
      pushout (join.inr Δ[0] Y) (join.inr Δ[0] Y) ⟶ K)
  let j₁ : join Δ[0] Y ⟶ pushout (join.inr Δ[0] Y) (join.inr Δ[0] Y) := pushout.inl _ _
  let j₂ : join Δ[0] Y ⟶ pushout (join.inr Δ[0] Y) (join.inr Δ[0] Y) := pushout.inr _ _
  have hj : join.inr _ _ ≫ j₁ = join.inr _ _ ≫ j₂ := pushout.condition
  have hG₁ : j₁ ≫ join.inl _ _ ≫ G = c ≫ fst _ _ := by rw [hG]; exact pushout.inl_desc _ _ _
  have hG₂ : j₂ ≫ join.inl _ _ ≫ G = c ≫ snd _ _ := by rw [hG]; exact pushout.inr_desc _ _ _
  let a' : join Y Δ[0] ⟶ K := join.map (join.inr _ _ ≫ j₁) (𝟙 _) ≫ G
  let c' : join Δ[0] (join Y Δ[0]) ⟶ K ⊗ K := (join.associator _ _ _).inv ≫
    lift (join.map j₁ (𝟙 _) ≫ G) (join.map j₂ (𝟙 _) ≫ G)
  have hc'₀ : join.inl _ _ ≫ c' = const z := by
    rw [join.inl_associator_inv_assoc, comp_lift, comp_lift, join.inl_map_assoc,
      join.inl_map_assoc, hG₁, hG₂, ← comp_lift, lift_comp_fst_snd, hc₀]
  have hc'₁ : join.inr _ _ ≫ c' = a' ≫ i := by
    rw [join.inr_associator_inv_assoc, comp_lift, ← join.map_comp_assoc, ← join.map_comp_assoc,
      ← hj, comp_lift, Category.comp_id, Category.comp_id]
  refine ⟨comma.lift a' c' hc'₀ hc'₁, comma.hom_ext ?_ ?_⟩
  · rw [Category.assoc, comma.lift_π, join.inl_map_assoc, Category.assoc, hG₁, reassoc_of% hc₁,
      lift_fst, Category.comp_id]
  · rw [← Category.id_comp (𝟙 Δ[0]), join.map_comp_assoc, comma.map_lift_coneMap,
      ← join.inl_associator_hom, Category.assoc, Iso.hom_inv_id_assoc, comp_lift,
      join.inl_map_assoc, join.inl_map_assoc, hG₁, hG₂, ← comp_lift, lift_fst_snd,
      Category.comp_id, Category.id_comp]

/-- **The diagonal of a filtered simplicial set is final.** -/
theorem IsCardinalFiltered.isFinal_diag {κ : Cardinal.{w}} [K.IsCardinalFiltered κ]
    (hκ : Cardinal.aleph0 ≤ κ) : IsFinal (lift (𝟙 K) (𝟙 K)) :=
  (isFinal_iff _).2 fun z ↦ isWeaklyContractible_of_exists_join_extension fun _ _ f ↦
    exists_join_extension_comma_diag (fun _ _ g ↦
      IsCardinalFiltered.exists_join_extension (hasCardinalLT_of_finite _ κ hκ) g) z f

/-- **Filtered quasicategories are sifted** (HTT Example 5.5.8.3). -/
theorem IsCardinalFiltered.isSifted [Quasicategory K] {κ : Cardinal.{w}} [K.IsCardinalFiltered κ]
    (hκ : Cardinal.aleph0 ≤ κ) : IsSifted K :=
  (isSifted_iff K).2 ⟨IsCardinalFiltered.nonempty (κ := κ) (Cardinal.aleph0_pos.trans_le hκ).ne',
    IsCardinalFiltered.isFinal_diag hκ⟩

end SSet
