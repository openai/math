module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NPD
public import OAI.NumberTheory.Transcendence.Geo.Proj.RelMat
import OAI.NumberTheory.Transcendence.Geo.Proj.Dimension

/-! # Hyperplane class via pushforward -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable {ι κ : Type} [Finite ι] [Nonempty ι] [Finite κ] [Nonempty κ]

lemma dim_p (ι : Type) [Finite ι] [Nonempty ι] :
    (projectiveSpace ι).dim = Nat.card ι - 1 := by
  unfold dim
  exact PSpace.rdim_fst (S := Sp qbar) (ι := ι) _

variable [Kit]

lemma rank_two (ι : Type) [Finite ι] [Nonempty ι] :
    Module.finrank ℚ ((projectiveSpace ι).H ℚ 2) = if Nat.card ι ≤ 1 then 0 else 1 :=
  (Kit.ranks.finrank ι 2).trans (by simp; split <;> split <;> omega)

abbrev coord (e : ι ↪ κ) : (projectiveSpace ι).alg ⟶ (projectiveSpace κ).alg :=
  PSpace.relEmb _ e

lemma plane_nz (e : ι ↪ κ) (x : (projectiveSpace κ).H ℚ 2)
    (hp : IsPush (coord e) (one _) x) : x ≠ 0 := by
  rintro rfl
  let X := projectiveSpace ι
  let Y := projectiveSpace κ
  obtain ⟨d,tX,tY,h⟩ := hp
  apply one_ne X (R := ℚ)
  refine pdQ (j := 2 * (Y.dim : ℤ) - 2) (by unfold X Y; omega) (fun y => ?_)
  have sur : Surjective (pb (coord e) (i := 2 * (Y.dim : ℤ) - 2) (R := ℚ)) :=
    Kit.ranks.surjective e _
  obtain ⟨y,rfl⟩ := sur y
  apply tX.injective
  specialize h y
  rw [map_zero] -- RHS
  rw [map_zero, LinearMap.zero_apply, map_zero] at h
  exact h.symm

omit [Kit] in
lemma push_smul {X Y : SP} (f : X.alg ⟶ Y.alg) {i j : ℤ}
    {x : X.H ℚ i} {y : Y.H ℚ j}
    (p : IsPush f x y) {a : ℚ} (ha : a ≠ 0) :
    IsPush f x (a • y) := by
  obtain ⟨e,u,v,h⟩ := p
  refine ⟨e, u.trans (LinearEquiv.smulOfNeZero ℚ ℚ a ha), v, fun z => ?_⟩
  rw [map_smul, LinearMap.smul_apply, map_smul, h]
  rfl

lemma plane (e : ι ↪ κ) (h : Nat.card κ = Nat.card ι + 1)
    (x : (projectiveSpace κ).H ℚ 2) :
    IsPush (coord e) (one _) x ↔ x ≠ 0 := by
  refine ⟨plane_nz e x, ?_⟩
  intro hx
  have hi : 0 < Nat.card ι := Nat.card_pos
  have p := pf_isPush (i := 0) (j := 2) (coord e)
    (by rw [dim_p, dim_p]; omega) (one _)
  have hs := (finrank_eq_one_iff_of_nonzero (K := ℚ) _ (plane_nz e _ p)).mp
    (by rw [rank_two, ite_eq_right (by omega)])
  obtain ⟨a,rfl⟩ := Submodule.mem_span_singleton.mp (hs.ge (Submodule.mem_top (x := x)))
  exact push_smul _ p (smul_ne_zero_iff.mp hx).1

lemma duality (X : SP) (i j : ℤ) (h : i + j = 2 * X.dim) (t : X.Trace)
    (φ : X.H ℚ j →ₗ[ℚ] ℚ) :
    ∃! x : X.H ℚ i, ∀ y, t (cupH h x y) = φ y := by
  let u := t.symm.trans (tr X)
  have hu (z) : u (t z) = tr X z := by simp [u]
  obtain ⟨x,e⟩ := (pd X h).surjective (u.toLinearMap ∘ₗ φ)
  have hx (y) : t (cupH h x y) = φ y :=
    u.injective ((hu _).trans (LinearMap.congr_fun e y))
  exact ⟨x,hx, fun z hz => pair_ext h (fun y =>
    congrArg (tr X) (t.injective ((hz y).trans (hx y).symm)))⟩

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
