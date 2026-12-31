module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Cusp
public import OAI.NumberTheory.Langlands.HilbRep.Basic
import OAI.NumberTheory.Langlands.GNS
import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport.Haar
import OAI.NumberTheory.Langlands.MGL.QuotBasic

/-! Occurrence witnesses under field isomorphisms. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport

open _root_.NumberField

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]


open MGL _root_.MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n] (e : F ≃+* E)

private theorem corr {f : MGL n (Adele E) → ℂ} {τ : HilbDual (MGL n (Adele E))}
    (h : Witness τ f) :
    ∃ c : ℝ, 0 < c ∧ ∀ g,
      l2Corr (f ∘ (ad e).mgl) g = (c : ℂ) * l2Corr f ((ad e).mgl g) := by
  apply withRatDiscrete n F
  intro _ _ _ _ _
  apply withRatDiscrete n E
  intro _ _ _ _ _
  let u : MGL n F ≃ₜ* MGL n E := {
    ratMap e with
    continuous_toFun := continuous_of_discreteTopology
    continuous_invFun := continuous_of_discreteTopology }
  let p : MGL n F × Multiplicative ℝ ≃ₜ* MGL n E × Multiplicative ℝ := {
    u.prodCongr (MulEquiv.refl _) with
    continuous_toFun := (u.continuous.comp continuous_fst).prodMk continuous_snd
    continuous_invFun := (u.symm.continuous.comp continuous_fst).prodMk continuous_snd }
  obtain ⟨c,pos,t⟩ := transport
    isQHaar_auto isQHaar_auto ratSplit_closedEmbedding ((ad e).mgl (n := n))
    p (fun x ↦ by
      rw [ratSplit_apply,map_mul,rat,split,ratSplit_apply]
      rfl)
  refine ⟨c,pos,fun g ↦ ?_⟩
  simp only [l2Corr,Function.comp_apply,map_mul]
  refine t (fun x ↦ conj (f x) * f (x * (ad e).mgl g))
    (h.continuous.star.mul (h.continuous.comp (continuous_id.mul_const _))) ?_
  intro y x
  obtain ⟨z,hz,H⟩ := h.phase y.2
  rw [ratSplit_apply,mul_assoc,mul_assoc,mul_assoc,h.rational,h.rational,H,H,map_mul]
  rw [mul_mul_mul_comm,Complex.conj_mul', hz]
  simp

open scoped InnerProductSpace

section
variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  (α : G ≃ₜ* H) (τ : HilbDual H)

def pull : HilbDual G :=
  (τ.rep.comp (α : G →* H) α.continuous).mkDual (τ.unitary.comp (α : G →* H) α.continuous) (by
    refine ⟨τ.irred.1,fun S hc hs ↦ τ.irred.2 S hc ?_⟩
    intro h
    obtain ⟨g,rfl⟩ := α.surjective h
    exact fun hx => hs g hx)

theorem pull_iso :
    (τ.rep.comp (α : G →* H) α.continuous).IsIso (pull α τ).rep :=
  HilbRep.isIso_rep_mkDual ..

private theorem pull_diag {d : H → ℂ} (hd : d ∈ τ.diagonal) {c : ℝ} (hc : 0 < c) :
    (fun g ↦ (c : ℂ) * d (α g)) ∈ (pull α τ).diagonal := by
  rw [← τ.diagonal_rep] at hd
  obtain ⟨v,rfl⟩ := hd
  change _ ∈ (τ.rep.comp (α : G →* H) α.continuous).diagonal
  refine ⟨(Real.sqrt c : ℂ) • v, funext fun g ↦ ?_⟩
  change ⟪(Real.sqrt c : ℂ) • v, τ.rep.ρ (α g) ((Real.sqrt c : ℂ) • v)⟫_ℂ = _
  rw [map_smul, inner_smul_left, inner_smul_right, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hc.le]
end

omit [NeZero n] in
private lemma lp {f : MGL n (Adele F) → ℂ} (cf : Continuous f) (h : l2Corr f 1 ≠ 0) :
    MemLp f 2 (autoMeasure n F) := by
  have i : Integrable (fun x ↦ conj (f x) * f (x * 1)) (autoMeasure n F) :=
    by_contra fun hi ↦ h (integral_undef hi)
  apply (memLp_two_iff_integrable_sq_norm cf.aestronglyMeasurable).mpr
  simpa [norm_mul,pow_two] using i.norm

theorem witness {f : MGL n (Adele E) → ℂ} {τ : HilbDual (MGL n (Adele E))}
    (h : Witness τ f) : Witness (pull (ad e).mgl τ) (f ∘ (ad e).mgl) := by
  obtain ⟨c,pos,t⟩ := corr e h
  have cf := h.continuous.comp (ad e).mgl.continuous
  have ne : l2Corr (f ∘ (ad e).mgl) 1 ≠ 0 := by
    rw [t,map_one]
    exact mul_ne_zero (by exact_mod_cast pos.ne') h.nonzero
  refine ⟨cf,?_,?_,lp cf ne,cusp e h.continuous h.rational h.cusp,?_,ne⟩
  · simp [rat,h.rational]
  · intro u
    obtain ⟨z,hz,H⟩ := h.phase u
    exact ⟨z,hz, by simp [split,H]⟩
  · rw [funext t]
    exact pull_diag _ τ h.coeff pos

/-- Transport by an isomorphism. -/
def move (π : UCusp F n) : UCusp E n where
  base := pull (ad e.symm).mgl π.base
  occurs := π.occurs.elim fun _ h ↦ ⟨_, witness e.symm h⟩

theorem base_move (π : UCusp F n) : (move e π).base = pull (ad e.symm).mgl π.base := by
  unfold move; rfl

/-- The class `move` realizes usual transport of representations along
the adelic group isomorphism. -/
theorem move_iso (π : UCusp F n) :
    (π.rep.comp ((ad e.symm).mgl (n := n)) (ad e.symm).mgl.continuous).IsIso (move e π).rep :=
  pull_iso ((ad e.symm).mgl (n := n)) π.base

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Fun.Transport
