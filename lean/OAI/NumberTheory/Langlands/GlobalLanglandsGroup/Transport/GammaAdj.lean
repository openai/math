module

public import OAI.NumberTheory.Langlands.TransportTwist
public import OAI.NumberTheory.Langlands.FiniteRS.API
import OAI.NumberTheory.Langlands.FiniteRS.IsMeasure
import OAI.NumberTheory.Langlands.HaarTransform
import OAI.NumberTheory.Langlands.MGL.BinaryMap
import OAI.NumberTheory.Langlands.ParabolicMap

/-! Gamma transport in adjacent ranks, by the balanced FE. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Transport

open _root_.MeasureTheory FiniteRS BZ RS

variable {K L : Type} [NontriviallyNormedField K] [NontriviallyNormedField L]
  (e : ContinuousRingEquiv K L) {n : ℕ}

private def unip : MGL.unip n K ≃ₜ* MGL.unip n L where
  toFun u := ⟨e.mgl u.1,MGL.map_mem_unip e.toRingHom u.2⟩
  invFun u := ⟨e.symm.mgl u.1,MGL.map_mem_unip e.symm.toRingHom u.2⟩
  left_inv _ := Subtype.ext (e.mgl_symm_mgl _)
  right_inv _ := Subtype.ext (e.mgl_mgl_symm _)
  map_mul' _ _ := Subtype.ext (map_mul e.mgl _ _)
  continuous_toFun := (e.mgl.continuous.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (e.symm.mgl.continuous.comp continuous_subtype_val).subtype_mk _

variable [LocalFld K] [LocalFld L]

private lemma nu (s : ℂ) (g : MGL n K) :
    MGL.nu s (e.mgl g) = MGL.nu s g := by
  have d : MGL.detNorm (e.mgl g) = MGL.detNorm g := by
    change uvol (MGL.det (e.mgl g)) = _
    rw [e.det_mgl]
    exact congrArg NNReal.toReal (e.modulus_apply (MGL.det g))
  simp [MGL.nu,d]

omit [LocalFld K] [LocalFld L] in
private lemma tilde_comp (W : MGL n L → ℂ) :
    tilde W ∘ e.mgl = tilde (fun g => W (e.mgl g)) := by
  ext g; simp [tilde,e.mgl_apply,MGL.map_long,MGL.map_contragredient]

section
variable [MeasurableSpace K] [MeasurableSpace L] [BorelSpace K] [BorelSpace L]

private lemma emb : MeasurableEmbedding (e.mgl (n := n)) :=
  e.mgl.toHomeomorph.measurableEmbedding

private lemma measure {μ : Measure (MGL n K)} (h : IsMeasure μ) :
    IsMeasure (μ.map e.mgl) := by
  have := h.sigmaFinite
  obtain ⟨dn, dg, ⟨_, _⟩, ⟨_, _⟩, h⟩ := h.qhaar
  let : SecondCountableTopology (MGL.unip n K) :=
    inferInstanceAs (SecondCountableTopology ↥(MGL.unip n K : Set (MGL n K)))
  exact ⟨(emb e).sigmaFinite_map, dn.map (unip e), dg.map e.mgl,
    ⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩,
    h.map measurable_subtype_coe (emb e).measurable
      (unip e).continuous.measurable (fun _ _ => map_mul e.mgl ..)⟩

private lemma transportIntegral {μ : Measure (MGL n K)}
    {W W' Φ I} (h : IsIntegral .adj (μ.map e.mgl) W W' Φ I) (φ) :
    IsIntegral .adj μ (W ∘ e.mgl) (W' ∘ e.mgl) φ I := by
  apply h.mono
  rintro s ⟨hi,hg,he⟩
  have ef : bFn .adj (W ∘ e.mgl) (W' ∘ e.mgl) φ s = bFn .adj W W' Φ s ∘ e.mgl := by
    ext g
    simp only [Function.comp_apply,bFn,iadjFn,nu]
    simp only [e.mgl_apply,MGL.map_embedUL]
  rw [bIntegral,ef]
  exact ⟨(emb e).integrable_map_iff.mp hi,hg,he.trans ((emb e).integral_map _)⟩

end

variable [IsUltrametricDist K] [IsUltrametricDist L]

public lemma gamma_adj [FiniteRS.Theory] (hn : 0 < n)
    {ψ : AddCharacter K} (hψ : ψ ≠ 1) {π τ : Irr K} (hp : π.Generic) (ht : τ.Generic)
    (pn : π.rank = n+1) (tn : τ.rank = n) :
    pairGamma ψ π τ =
      pairGamma (ψ.transport e) (π.transport e) (τ.transport e) := by
  borelize K L
  have hμ := isMeasure_unipLocalQ n K
  have f := Theory.balanced .adj hψ hp ht hn pn tn hμ
  have g := Theory.balanced .adj (show ψ.transport e ≠ 1 by simpa) (hp.transport e)
    (ht.transport e) hn pn tn (measure e hμ)
  obtain ⟨_, -, _, -, φ, hφ, -⟩ := f.test
  obtain ⟨W,hW,Z,hZ,Φ,hΦ,t⟩ := g.test
  obtain ⟨I,a,a'⟩ := g.fe hW hZ hΦ
  obtain rfl := a.unique t
  rw [Irr.whittaker_repAt_transport_iff] at hW
  rw [← AddCharacter.transport_inv,Irr.whittaker_repAt_transport_iff] at hZ
  obtain ⟨J,b,b'⟩ := f.fe hW hZ hφ
  obtain rfl := b.unique (transportIntegral e a _)
  rw [← tilde_comp,← tilde_comp] at b'
  have h := congrArg (Mer.reflect 1) (b'.unique (transportIntegral e a' _))
  rw [Mer.reflect_reflect, Mer.reflect_reflect, sub_self, Mer.translate_zero,Mer.translate_zero,
    mul_one,mul_one] at h
  have eq := MerUnits.val_injective h
  have neg : e.symm.units (-1) = -1 := Units.ext (by
    change e.symm.toRingHom (-1) = (-1)
    simp)
  unfold signedGamma at eq
  rw [Irr.central_transport,LocalChar.transport_apply,neg] at eq
  exact mul_left_cancel eq

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Transport
