module

public import OAI.NumberTheory.Transcendence.Exponential.CM.Period
public import OAI.NumberTheory.Transcendence.Exponential.CM.Transport
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Compare
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Polar

/-!
# Comparison between CM periods

The period class depends only on the spectral type; indeed, it also
applies to vectors of that spectral type on arbitrary abelian varieties.
The period classes satisfy the polarization (Tate-sum) rule.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence
open AlgebraicGeometry CategoryTheory Module NumberField AGp Exponential Matrix

variable {n : Type*} [Fintype n]

lemma AGp.Riemann.polarizes {S : Scheme.{0}} {A : AGp S} {s : S.pt ℂ}
    (P : A.Riemann s) (m : A.Mark s n) :
    CMType.Polarizes m.J (P.matrix m) :=
  CMType.polarizes_iff_real.mpr ⟨P.matrix_transpose m, P.matrix_mul_J_posDef m⟩

variable [ExpTheory]

lemma AGp.DRPair.sharp {K : Type} [Field K] {A : AGp (Sp K)} {s : (Sp K).pt ℂ}
    {P : A.Riemann s} {U : A.VecExt}
    (B : DRPair P U) (m : A.Mark s n) (v w : n → ℂ) :
    B.form (m.sharp U v) (m.sharp U w) =
      tatePeriod * (v ⬝ᵥ (P.matrix m).map Rat.cast *ᵥ w) := by
  rw [Mark.sharp_sum, map_sum, LinearMap.sum_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_smul, LinearMap.smul_apply, Mark.sharp_sum, map_sum]
  simp only [map_smul, mulVec, dotProduct, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [B.liftQ, Riemann.matrix, map_apply, of_apply]
  ring

namespace Exponential
open MClass CMData CMType

variable {A H : AGp (Sp qbar)} {m : A.Mark cmPt n}

lemma Ray.polarization {P : A.Riemann cmPt} {U : A.VecExt} (B : DRPair P U)
    {v w : n → ℂ} {a b : MClass}
    (hv : Ray (m.sharp U v) a) (hw : Ray (m.sharp U w) b)
    (hav : ∀ i, v i ∈ qbar) (haw : ∀ i, w i ∈ qbar)
    (hne : v ⬝ᵥ (P.matrix m).map Rat.cast *ᵥ w ≠ 0) :
    a + b = mclass tatePeriod := by
  have hd (v w) : B.form (U.total.extend cmPt v) (U.total.extend cmPt w) ∈ qbar := by
    obtain ⟨c, e⟩ := B.defined v w
    rw [← e, cmPt_ring_apply]
    exact c.property
  have hr := hv.bilinear B.form hd hw
  rw [B.sharp] at hr
  refine hr.unique ((Has.self _).mul_right ?_) (mul_ne_zero tatePeriod_ne_zero hne)
  exact qbar.sum_mem (fun i _ => qbar.mul_mem (hav i) (qbar.sum_mem (fun j _ =>
    qbar.mul_mem (qbar.algebraMap_mem _) (haw j))))

variable {E : Type} [Field E] [NumberField E] [IsCMField E]

lemma CMData.value_polarization [UVETheory] [PairTheory]
    (D : CMData E) (x : E →+* ℂ) :
    D.value x + D.value (star x) = mclass tatePeriod := by
  obtain ⟨m, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b, hb⟩ := D.exists_match m
  obtain ⟨P, hP⟩ := exists_pair D.av cmPt
  obtain ⟨U, hU⟩ := D.av.exists_universal cmPt
  obtain ⟨B⟩ := hP U hU
  obtain ⟨_, hp⟩ := hb.exists_pure
  rw [add_comm]
  refine Ray.polarization B (hb.ray_sharp U (star x)) (hb.ray_sharp U x)
    (fun i => emb_mem_qbar _ _) (fun i => emb_mem_qbar _ _) ?_
  have ne : ⇑b ≠ 0 := fun e => comp_basis_ne_zero b x (by rw [e]; ext; simp)
  exact hp.pairing_ne ne (P.polarizes m) x

variable {n' : Type*} [Fintype n'] {m' : H.Mark cmPt n'}
variable [HomTheory]

lemma Ray.compare_sharp (ha : A.AbVar) (hh : H.AbVar)
    {U : A.VecExt} (hU : U.Universal) (V : H.VecExt)
    {v : n → ℂ} {a} (hv : Ray (m.sharp U v) a)
    {R} (hR : R ∈ rationalSpan (intertwiners m.J m'.J)) :
    Ray (m'.sharp V (R *ᵥ v)) a := by
  induction hR using Submodule.span_induction with
  | zero =>
    rw [zero_mulVec, map_zero]
    exact Ray.zero a
  | add _ _ _ _ hr hs =>
    rw [add_mulVec, map_add]
    exact hr.add hs
  | smul c _ _ hr =>
    rw [show c • _ = (c : ℂ) • _ from rfl, smul_mulVec, map_smul]
    exact hr.smul c.property
  | mem _ h =>
    obtain ⟨hr, R, rfl⟩ := h
    obtain ⟨k, hk, f, hf⟩ := m.exists_hom_nsmul m' ha hh R ((rational_intertwiner _).mp hr)
    obtain ⟨g, hg⟩ := (hU.existsUnique_lift V f).exists
    have h := (hv.map_d g).smul (qbar.inv_mem (qbar.natCast_mem k))
    have e : (k • R).map (Rat.cast : ℚ → ℂ) = (k : ℂ) • R.map Rat.cast := by
      ext; simp
    rwa [hf.sharp hg, e, smul_mulVec, map_smul, inv_smul_smul₀
      (Nat.cast_ne_zero.mpr hk.ne')] at h

variable [PairTheory] [UVETheory]
variable {D : CMData E} {p : CMType E}

lemma CMData.HasType.ray_sharp (hp : D.HasType p)
    (ha : A.AbVar) (V : A.VecExt)
    {v : n → E} (hv : p.Pure m.J v) (x : E →+* ℂ) :
    Ray (m.sharp V (x ∘ v)) (D.value x) := by
  obtain ⟨mD, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b, hb⟩ := D.exists_match mD
  obtain ⟨U, hU⟩ := D.av.exists_universal cmPt
  obtain ⟨P, _⟩ := exists_pair D.av cmPt
  have ne : ⇑b ≠ 0 := fun e => comp_basis_ne_zero b x (by rw [e]; ext; simp)
  obtain ⟨R, hr, e, _⟩ := (hb.pure hp).transport ne (P.polarizes mD) hv x
  rw [← e]
  exact (hb.ray_sharp U x).compare_sharp D.av ha hU V hr

lemma CMData.HasType.ray_period (hp : D.HasType p)
    (ha : A.AbVar) {v : n → E} (hv : p.Pure m.J v) (x : E →+* ℂ) :
    Ray (m.period (x ∘ v)) (D.value x) := by
  obtain ⟨V, _⟩ := ha.exists_universal cmPt
  rw [← m.sharp_p V]
  exact (hp.ray_sharp ha V hv x).map_d _

lemma CMData.HasType.value_pull (hp : D.HasType p)
    {F : Type} [Field F] [NumberField F] [IsCMField F]
    (f : E →+* F) {D' : CMData F} (hp' : D'.HasType (p.pull f))
    (x : F →+* ℂ) :
    D.value (x.comp f) = D'.value x := by
  obtain ⟨mD, _⟩ := D.av.exists_mark_dim cmPt
  obtain ⟨b, hb⟩ := D.exists_match mD
  obtain ⟨U, hU⟩ := D.av.exists_universal cmPt
  exact (hb.ray_sharp U (x.comp f)).unique
    (hp'.ray_sharp D.av U ((hb.pure hp).pull f) x) (sharp_x_ne _ _ hU _)

lemma CMData.HasType.value_eq (hp : D.HasType p)
    {D' : CMData E} (hp' : D'.HasType p) (x : E →+* ℂ) :
    D.value x = D'.value x :=
  hp.value_pull (RingHom.id E) hp' x

end Exponential
end OAI.NumberTheory.Transcendence
