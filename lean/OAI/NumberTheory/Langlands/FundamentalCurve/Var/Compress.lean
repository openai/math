module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Drop

/-!
# Prices agree when compressed pictures match
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F G : N} {A : Shape}

open Filter Topology
namespace ModeAlg
variable (M : ModeAlg)
variable {ι κ : Type} [Fintype ι] [Fintype κ]

lemma rent_eye (r : ℝ) : M.rent (r • M.eye _) = M.a * r := by
  simp [rent, M.eye_eq]

private lemma see_eq {X : M.Sq (ι ⊕ κ)} (hx : X.IsHermitian) (q : M.Rect κ Unit) :
    M.sandwich (M.box (M.eye ι) q)ᴴ X = M.see X q := by
  rw [M.box_adj, ← M.attach_toBlocks hx, M.sandwich_box]
  simp [see, var, sandwich_apply]

lemma see_up {X Y : M.Sq (ι ⊕ κ)} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    {q : M.Rect κ Unit} {l : M.Rect Unit κ} (hl : l * q = M.eye _)
    (h : M.see X q = M.see Y q) {r} (hr : 0 < r) :
    ∃ Z, M.PSD (Z-X) ∧ M.PSD (Z-Y) ∧
      Z.toBlocks₁₁ = X.toBlocks₁₁ + r • M.eye _ ∧
      M.rent (M.var Z.toBlocks₂₂ q) = M.rent (M.var X.toBlocks₂₂ q) + M.a * r := by
  have hb : M.box (M.eye ι) l * M.box (M.eye ι) q = M.eye _ := by
    rw [M.box_mul, hl, M.eye_mul, M.box_eye]
  rw [← M.see_eq hx, ← M.see_eq hy] at h
  obtain ⟨Z, eq, p, p'⟩ := M.compression hb hx hy h hr
  have hz : Z.IsHermitian := by simpa using p.hermitian.add hx
  rw [M.see_eq hz, M.see_eq hx, see, see, M.eye_attach, ← M.attach_smul, ← M.attach_add] at eq
  have q' : M.var Z.toBlocks₂₂ q = M.var X.toBlocks₂₂ q + r • M.eye _ :=
    congrArg Matrix.toBlocks₂₂ eq
  exact ⟨Z, p.psd, p'.psd, congrArg Matrix.toBlocks₁₁ eq,
    by rw [q', M.rent_add, M.rent_eye]⟩

end ModeAlg

variable [SurfaceTheorem]

lemma tariff_cont (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula) :
    ContinuousOn (tariff J) {X | D.Legal m X} := by
  induction J with
  | nil => exact continuousOn_const
  | cons p J ih =>
    rw [CutTilt.uses_cons] at ht
    unfold tariff
    simp only [List.map_cons, List.sum_cons]
    exact
      ((continuousOn_const (c := (p.1 : ℝ))).mul (D.surface.lip ht.1).continuousOn).add
        (ih ht.2)

namespace Voice.Audible

variable {V : Voice D} (v : V.Audible) {p : V.Air A}
variable {X Y : M.Sq (m.plus A).A.pos}
include v

private lemma tune_le (hp : V.live p = true)
    (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula)
    (hx : D.Legal (m.plus A) X) {i : (m.plus A).Emb n} (hi : D.At i X)
    (hy : D.Legal (m.plus A) Y) {j : (m.plus A).Emb d} (hj : D.At j Y)
    (e : M.see X (V.col p) = M.see Y (V.col p))
    {l : M.Rect Unit A.pos} (hl : l * V.col p = M.eye _) (t : ℝ) :
    V.tune i p t J ≤ V.tune j p t J := by
  have hr : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have tq : Tendsto (fun r : ℝ => X.toBlocks₁₁ + r • M.eye _)
      (𝓝[>] 0) (𝓝[{x | D.Legal m x}] X.toBlocks₁₁) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa using (tendsto_const_nhds (x := X.toBlocks₁₁)).add
        (hr.smul (tendsto_const_nhds (x := M.eye _)))
    · filter_upwards [self_mem_nhdsWithin] with r hr
      exact hx.plus_left.mono (by rw [add_sub_cancel_left]; exact (M.pd_eye.smul hr).psd)
  have tf : Tendsto (fun r : ℝ => len N E * (max t 0 - max (t - M.a*r) 0) +
      (tariff J X.toBlocks₁₁ - tariff J (X.toBlocks₁₁ + r • M.eye _)))
      (𝓝[>] 0) (𝓝 0) := by
    have a := ((tariff_cont J ht _ hx.plus_left).tendsto.comp tq).const_sub (tariff J X.toBlocks₁₁)
    have b := (((hr.const_mul M.a).const_sub t).max
      (tendsto_const_nhds (x := 0))).const_sub (max t 0)
    simpa using (b.const_mul (len N E)).add a
  apply sub_nonpos.mp
  apply ge_of_tendsto tf
  filter_upwards [self_mem_nhdsWithin] with r hr
  obtain ⟨Z, zx, zy, z, c⟩ :=
    M.see_up hx.margin.hermitian hy.margin.hermitian hl e hr
  have hz := hx.mono zx
  obtain ⟨_, k, hk⟩ := hz.exists_at
  rw [← z]
  have u := (v.tune_drop hp J ht hx hi hz hk zx (t := t) (s := t-M.a*r)
    (by rw [c]; ring)).2
  have var : M.var X.toBlocks₂₂ (V.col p) = M.var Y.toBlocks₂₂ (V.col p) :=
    congrArg Matrix.toBlocks₂₂ e
  exact le_trans (sub_le_sub_left (sub_nonneg.mp
    (v.tune_drop hp J ht hy hj hz hk zy (by rw [c, var]; ring)).1) _) u

lemma tune_eq (hp : V.live p = true)
    (J : CutTilt (Rule m E)) (ht : J.Uses D.Formula)
    (hx : D.Legal (m.plus A) X) {i : (m.plus A).Emb n} (hi : D.At i X)
    (hy : D.Legal (m.plus A) Y) {j : (m.plus A).Emb d} (hj : D.At j Y)
    (e : M.see X (V.col p) = M.see Y (V.col p))
    {l : M.Rect Unit A.pos} (hl : l * V.col p = M.eye _) (t : ℝ) :
    V.tune i p t J = V.tune j p t J :=
  le_antisymm (v.tune_le hp J ht hx hi hy hj e hl t)
    (v.tune_le hp J ht hy hj hx hi e.symm hl t)

end Voice.Audible
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
