module

public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke.CodeSpool
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke.YokeSecant
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Relay

/-!
# Swatches quilt through a fold
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Slot


open scoped Ac
open FundamentalCurve WireSys

namespace Yoke

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable {J : Type} [Finite J] {i y : J} {X : B.R.N} {L : T.Lock}
variable (h : Yoke i y)

open Filter

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K]
  [T.ProductLaws] [RankQuotients.{0}] [T.SecantLaws]
include h
variable {Y : B.R.N}

theorem exists_spaced {x : (L.prod J).pred (X ⊗ₒ Y)} (hx : Swatch x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ r, Spaced r ∧ ∀ i, ∃ y, Swatch y ∧ dist y ((h.fold L (r i)).sp x) ≤ ε := by
  let z (n : ℕ) : T.Z := (Multiplicative.ofAdd (n*2), 1)
  obtain ⟨S,⟨Q⟩⟩ := (bdd_const UFrame.omega L.unary).exists_ul
  have ht : Tendsto (fun n => (z n).1.toAdd) UFrame.omega.f atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 2)).mono_left
      UFrame.omega_le_atTop
  obtain ⟨e, eq⟩ := h.folded_secant Q z ht
  obtain ⟨a,ha,sw⟩ := (hx.emb e).ul Q
  have freq : ∃ᶠ n in atTop, dist (a n) ((h.fold L (z n)).sp x) ≤ ε := by
    have ev := (Q.eq_iff.mp (ha.trans (eq x))).eventually (ge_mem_nhds he)
    exact ev.frequently.filter_mono UFrame.omega_le_atTop
  obtain ⟨f,hf,near⟩ := extraction_of_frequently_atTop freq
  refine ⟨z ∘ f, ?_, fun i => ⟨a (f i),sw _,near i⟩⟩
  intro i j hij
  change 2 ≤ |(f i : ℝ)*2 - f j*2|
  rcases lt_or_gt_of_ne hij with hij | hij
  · have : (f i : ℝ) + 1 ≤ f j := by exact_mod_cast hf hij
    exact le_trans (by linarith) (neg_le_abs _)
  · have : (f j : ℝ) + 1 ≤ f i := by exact_mod_cast hf hij
    exact le_trans (by linarith) (le_abs_self _)

theorem quilted_fold (A : T.Atlas) [A.Valid] (z : T.Z)
    {x : (L.prod J).pred (X ⊗ₒ Y)} (hx : Swatch x) :
    Quilted ((h.fold L z).sp x) := by
  intro ε he
  have he' : 0 < ε / 11 := by positivity
  obtain ⟨r,sp,near⟩ := h.exists_spaced hx _ he'
  obtain ⟨s⟩ := h.has_spool A x _ he' z sp
  exact (show 11 * (ε/11) = ε by ring) ▸ s.weave he'.le
    (fun i => by rw [Spec.rk_sp, Spec.rk_sp]) near

end Yoke
end OAI.NumberTheory.Langlands.LatticeModifications.Slot
