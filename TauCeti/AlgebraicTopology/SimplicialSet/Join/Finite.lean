/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.AlgebraicTopology.SimplicialSet.Finite
public import TauCeti.AlgebraicTopology.SimplicialSet.Join.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteColimits
import Mathlib.AlgebraicTopology.SimplicialSet.FiniteProd

/-!
# Joins of finite simplicial sets

The join `K ⋆ L` of two finite simplicial sets is finite (`SSet.join.instFiniteJoin`): it is a
quotient of the disjoint union of `K`, `L` and `(K ⊗ L) ⊗ Δ[1]`. The last summand maps to `K ⋆ L`
over `Δ[1]` by the projection to `K` over the vertex `0` and the projection to `L` over the vertex
`1`, and it covers every simplex of the join which meets both `K` and `L`.

## References

* J. Lurie, *Higher Topos Theory*, Section 1.2.8 (joins of simplicial sets).
-/

public section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace SSet.join

variable {K L : SSet.{u}}

/-- The map `(K ⊗ L) ⊗ Δ[1] ⟶ K ⋆ L` over `Δ[1]` which is the projection to `K` over the vertex `0`
and the projection to `L` over the vertex `1`. -/
private noncomputable def ofProd (K L : SSet.{u}) : (K ⊗ L) ⊗ Δ[1] ⟶ join K L :=
  homEquiv.symm
    { p := snd _ _
      left := (joinFiber _ 0).ι ≫ fst _ _ ≫ fst _ _
      right := (joinFiber _ 1).ι ≫ fst _ _ ≫ snd _ _ }

/-- The part of a simplex over the vertex `1` of `Δ[1]` is a retract of it, once it contains the
last vertex. -/
private lemma exists_retraction_joinFiber_one {m : ℕ} (q : Δ[m] ⟶ (Δ[1] : SSet.{u}))
    (h : ∃ j, yonedaEquiv q j = 1) :
    ∃ r : Δ[m] ⟶ (joinFiber q 1 : SSet), (joinFiber q 1).ι ≫ r = 𝟙 _ := by
  classical
  have hne : (Finset.univ.filter fun j ↦ yonedaEquiv q j = 1).Nonempty := by
    simpa [Finset.Nonempty] using h
  -- Collapse the vertices over `0` onto the first vertex `i` over `1`.
  obtain ⟨i, hi, hmin⟩ : ∃ i, yonedaEquiv q i = 1 ∧ ∀ j, yonedaEquiv q j = 1 → i ≤ j :=
    ⟨_, (Finset.mem_filter.1 (Finset.min'_mem _ hne)).2, fun j hj ↦
      Finset.min'_le _ _ (by exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hj⟩)⟩
  refine ⟨Subcomplex.lift (stdSimplex.map (SimplexCategory.maxRetraction i)) (by
    rw [Subcomplex.range_eq_ofSimplex, Subcomplex.ofSimplex_le_iff, yonedaEquiv_map]
    exact maxRetraction_mem_joinFiber_last q i hi), ?_⟩
  ext ⟨k⟩ ⟨y, hy⟩
  induction k using SimplexCategory.rec with | _ k
  refine stdSimplex.ext _ _ fun j ↦ ?_
  have hyj := (mem_joinFiber_iff q 1 y).1 hy j
  rw [stdSimplex.hom_app_apply] at hyj
  exact (SimplexCategory.maxRetraction_apply i (y j)).trans (max_eq_left (hmin _ hyj))

/-- Over the vertex `0`, the map `ofProd K L` is the projection to `K`. -/
private lemma comp_ofProd_of_zero {X : SSet.{u}} (g : X ⟶ (K ⊗ L) ⊗ Δ[1])
    (hg : g ≫ snd _ _ = const (stdSimplex.const 1 0 _)) :
    g ≫ ofProd K L = g ≫ fst _ _ ≫ fst _ _ ≫ inl K L := by
  rw [ofProd, comp_homEquiv_symm_left _ ((range_le_joinFiber_iff _ _ _).2 hg)]
  simp

/-- Over the vertex `1`, the map `ofProd K L` is the projection to `L`. -/
private lemma comp_ofProd_of_one {X : SSet.{u}} (g : X ⟶ (K ⊗ L) ⊗ Δ[1])
    (hg : g ≫ snd _ _ = const (stdSimplex.const 1 1 _)) :
    g ≫ ofProd K L = g ≫ fst _ _ ≫ snd _ _ ≫ inr K L := by
  rw [ofProd, comp_homEquiv_symm_right _ ((range_le_joinFiber_iff _ _ _).2 hg)]
  simp

/-- Every simplex of `K ⋆ L` lies in `K`, lies in `L`, or comes from `(K ⊗ L) ⊗ Δ[1]`. -/
private lemma exists_factorization {m : ℕ} (t : Δ[m] ⟶ join K L) :
    (∃ a, a ≫ inl K L = t) ∨ (∃ a, a ≫ inr K L = t) ∨ ∃ a, a ≫ ofProd K L = t := by
  obtain ⟨⟨p, l, r⟩, rfl⟩ := homEquiv.symm.surjective t
  by_cases h₀ : yonedaEquiv p 0 = 0
  · by_cases h₁ : ∃ j, yonedaEquiv p j = 1
    · obtain ⟨ρ, hρ⟩ := exists_retraction_joinFiber_one p h₁
      refine .inr (.inr ⟨lift (lift (joinFiberZeroRetraction p h₀ ≫ l) (ρ ≫ r)) p, ?_⟩)
      have hp : (lift (lift (joinFiberZeroRetraction p h₀ ≫ l) (ρ ≫ r)) p ≫ ofProd K L) ≫
          π K L = p := by
        rw [Category.assoc, ofProd, homEquiv_symm_comp_π, lift_snd]
      refine hom_ext_joinFiber (Fin.forall_fin_two.2 ?_)
      rw [hp]
      refine ⟨?_, ?_⟩
      · rw [joinFiber_zero_ι_comp_homEquiv_symm ⟨p, l, r⟩, ← Category.assoc,
          comp_ofProd_of_zero _ (by simp)]
        simp
      · rw [joinFiber_one_ι_comp_homEquiv_symm ⟨p, l, r⟩, ← Category.assoc,
          comp_ofProd_of_one _ (by simp)]
        simp [reassoc_of% hρ]
    · push Not at h₁
      refine .inl (exists_comp_inl_eq_iff.2 ?_)
      rw [homEquiv_symm_comp_π]
      exact stdSimplex.eq_const_of_forall_yonedaEquiv_apply fun j ↦ by have := h₁ j; lia
  · refine .inr (.inl (exists_comp_inr_eq_iff.2 ?_))
    rw [homEquiv_symm_comp_π]
    exact stdSimplex.eq_const_of_yonedaEquiv_zero_eq_last (Fin.eq_one_of_ne_zero _ h₀)

variable (K L) in
/-- The join of two finite simplicial sets is finite. -/
instance instFiniteJoin [K.Finite] [L.Finite] : (join K L).Finite := by
  have : Epi (coprod.desc (coprod.desc (inl K L) (inr K L)) (ofProd K L)) := by
    rw [NatTrans.epi_iff_epi_app]
    rintro ⟨⟨m⟩⟩
    rw [CategoryTheory.epi_iff_surjective]
    intro x
    obtain ⟨t, rfl⟩ := yonedaEquiv.surjective x
    obtain ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ := exists_factorization t
    · exact ⟨yonedaEquiv (a ≫ coprod.inl ≫ coprod.inl), by simp [← yonedaEquiv_comp]⟩
    · exact ⟨yonedaEquiv (a ≫ coprod.inr ≫ coprod.inl), by simp [← yonedaEquiv_comp]⟩
    · exact ⟨yonedaEquiv (a ≫ coprod.inr), by simp [← yonedaEquiv_comp]⟩
  exact finite_of_epi (coprod.desc (coprod.desc (inl K L) (inr K L)) (ofProd K L))

end SSet.join
