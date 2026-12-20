module

public import OAI.NumberTheory.ShaAV.MX.Path.Inc
public import OAI.NumberTheory.ShaAV.MX.Path.Axis
public import OAI.NumberTheory.ShaAV.MX.Path.Add

/-!
# Arcs around grid points
-/

public section

open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.ShaFiniteness

namespace SAV

class PathKit : Prop extends AdmKit where
  nsmul_inc {X : AV} (p : X.Params) (l : ℕ) :
    (2^l : ℕ) • p.inc l = p.arc 0
  nsmul_inj {X : AV} (p : X.Params) {σ : Type} [Finite σ] (l : ℕ) {y z : X.Arc σ} :
    y.base = 0 → z.base = 0 → (2^l : ℕ) • y = (2^l : ℕ) • z → y = z
  adm_arc {X : AV} (p : X.Params) {K : Amb} [NumberField K] (hX : X.Defined K)
      (hp : p.Defined K) {x : X} (hx : X.Rat K x) (hr : p.Reg x) :
    (p.arc x).Adm K
  adm_inc {X : AV} (p : X.Params) {K : Amb} [NumberField K] (hX : X.Defined K)
      (hp : p.Defined K) (l : ℕ) :
    (p.inc l).Adm K
  gauss_inc {X : AV} (p : X.Params) {K : Amb} [NumberField K] (hX : X.Defined K)
      (hp : p.Defined K) :
    ∃ C : Slack, ∀ l (w : World) i,
      w.Gauss (fun _ => (C w)⁻¹ ^ (l+1)) ((p.inc l).coord i) (C w)

lemma Adm.uniform {σ ι : Type*} [Finite ι] {f : ι → MvPowerSeries σ ℂ} {K : Amb}
    (hf : ∀ i, Adm K (f i)) :
    ∃ C : Slack, ∀ (w : World) i, w.Gauss (fun _ => (C w)⁻¹) (f i) (C w) := by
  choose c hc using fun i => (hf i).gauss
  obtain ⟨C,hC⟩ := Slack.uniform c
  refine ⟨C, fun w i => ?_⟩
  have hsub : w.disc (fun _ : σ => (C w)⁻¹) ⊆ w.disc (fun _ => (c i w)⁻¹) :=
    fun _ hx j => (hx j).trans_le (inv_anti₀ ((c i).pos w) (hC i w))
  exact ⟨fun x hx => (hc i w).converges x (hsub hx),
    fun x hx => ((hc i w).bound x (hsub hx)).trans (hC i w)⟩

namespace AV.Params

export PathKit (nsmul_inc nsmul_inj adm_arc adm_inc gauss_inc)

variable [PathKit] {X : AV} (p : X.Params)

@[simp] lemma inc_zero : p.inc 0 = p.arc 0 := by
  simpa using p.nsmul_inc 0

lemma double_inc (l : ℕ) :
    (2 : ℕ) • p.inc (l+1) = p.inc l := by
  refine p.nsmul_inj l (by simp) (by simp) ?_
  rw [← mul_smul, ← pow_succ, p.nsmul_inc, p.nsmul_inc]

variable {K : Amb} [NumberField K]

lemma adm_axis (hX : X.Defined K) (hp : p.Defined K) (i : Fin X.g) :
    (p.axis i).Adm K := by
  apply (p.adm_arc hX hp hX.rat_zero p.reg_zero).subst
  · apply MvPowerSeries.hasSubst_of_constantCoeff_zero
    intro j; split <;> simp
  · intro j
    split
    · exact Adm.X _
    · exact Adm.zero

lemma gauss_axis (hX : X.Defined K) (hp : p.Defined K) :
    ∃ C : Slack, ∀ i (w : World) j,
      w.Gauss (fun _ => (C w)⁻¹) ((p.axis i).coord j) (C w) := by
  obtain ⟨C,hC⟩ := Adm.uniform
    (fun a : Fin X.g × X.ι => (p.adm_axis hX hp a.1).coord a.2)
  exact ⟨C, fun i w j => hC w (i,j)⟩

end AV.Params

end SAV
