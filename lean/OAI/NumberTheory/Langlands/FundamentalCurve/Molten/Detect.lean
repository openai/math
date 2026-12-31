module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Cell
public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Prefix
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Measured
public import OAI.NumberTheory.Langlands.LengthRanked
import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Representative
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.BoxProfileMore
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Valid.Basics
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PlacesGap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.EvalSubrank

/-!
# Splitting detects invariance

Given a tangent stabilizer at time zero, use equivariance of tangent specializations
of tape kernels. Single-slot kernels pull back under evaluation to tape kernels.
The evaluation is epic on all windows, for sufficiently wide tapes. And we can carry
the test to that width by a radix for another prime. In consequence tangent gaps
still vanish under translation when we evaluate them on slot cells.

But a part of the event that is translated to the complement has its cell and the
translated cell specializing to disjoint cuts on every short prefix. This makes
the tangent gap maximal; so this part is null.
-/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open MeasureTheory.Langlands

open ArithmeticIntersections Arith _root_.MeasureTheory Set Filter
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {l : t.Label G} {p : Nat.Primes}
variable (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses) (e : P.Eval p)

private theorem along_epi (hv : P.ValidOn t.uses) (hp : p ∈ t.uses)
    (A B : R.Bundle) (f : Mor A.obj B.obj)
    (hf : ∀ a b, ((P.reduce p a b).map f).Epic) (X Y : B.Cut) :
    e.tanGap (P.spec p) A ((A.map B f).pull X) ((A.map B f).pull Y) =
      e.tanGap (P.spec p) B X Y := by
  unfold Place.Eval.tanGap
  apply iInf_congr
  intro d
  unfold Place.Eval.winGap
  rw [← PrimePlaces.sp]
  rw [hv.sp_pull hp f (hf _ _), hv.sp_pull hp f (hf _ _),
    ← e.gap_gc ((P.place p).isLocal_reduce ..) ((P.place p).isLocal_reduce ..),
    (hf _ _).push_pull]

variable [LengthComplete R.G]

include ht hl hp

private theorem slot_to_kernel {u w : ℝ} (hu : u ≤ w) (B : Box L)
    (hw : B.age * logPrime p ≤ w)
    {f g : Profile G} (hf : f ≤ B.profile) (hg : g ≤ B.profile) :
    e.tanGap (P.spec p) (t.S B u) (l.slotK B u f) (l.slotK B u g) =
      e.tanGap (P.spec p) (t.T w) (l.kernel w f) (l.kernel w g) := by
  obtain ⟨q,hq,hne⟩ := ht.exists_other p
  have hw0 : 0 ≤ w := (mul_pos B.pos (ht.pos.trans (ht.lt_logPrime p))).le.trans hw
  rw [← hl.slot_rad_pull ht hq B hu f, ← hl.slot_rad_pull ht hq B hu g,
    hl.kernel_fit ht hw0 hf, hl.kernel_fit ht hw0 hg]
  trans e.tanGap (P.spec p) (t.S B w) (l.slotK B w f) (l.slotK B w g)
  · exact along_epi e ht.places hp _ _ (t.radS q B u w)
      (fun _ _ => (ht.radSR_iso hp hq hne B hu ..).epic) ..
  · exact (along_epi e ht.places hp _ _ (t.ev B w) (ht.evR_epic hp hw) ..).symm

variable [TangentAPI] [EvalRank]

private theorem moves (k : G)
    (hk : ∀ w, 0 ≤ w → ∀ f, e.tanGap (P.spec p) (t.T w)
      (l.kernel w f) (l.kernel w (f.right (1,k))) = 0)
    {B u a b} (hab : a < b) {s} (hs : MeasurableSet s) (h : Split l e B u a b s) :
    ∀ᵐ x ∂haarProb G, x ∈ s → x * k ∈ s := by
  let E := s \ ((· * k) ⁻¹' s)
  let F := (· * k⁻¹) ⁻¹' E
  have hE : MeasurableSet E := hs.diff (hs.preimage (measurable_mul_const k))
  have hF : MeasurableSet F := hE.preimage (measurable_mul_const k⁻¹)
  have Es : E ⊆ s := sdiff_subset
  have Fs : F ⊆ sᶜ := by
    intro x hx
    have hnot : x * k⁻¹ * k ∉ s := hx.2
    simpa using hnot
  have := ht.places.spec hp
  have L := (P.place p).isLocal_reduce a b (t.S B u).obj
  have c := counts ht hl hp e
  have null : e.len (l.spCell p B u a b E ⊓ l.spCell p B u a b F).obj = 0 :=
    le_antisymm (((e.subrank L).mono (inf_le_inf
      (c.mono _ _ _ _ hE hs (Eventually.of_forall fun _ hx => Es hx))
      (c.mono _ _ _ _ hF hs.compl (Eventually.of_forall fun _ hx => Fs hx)))).trans_eq h)
      (e.len_nonneg _)
  have turn : (B.bar hE.compl).right (1,k) = B.bar hF.compl := by
    ext z
    have fst : (z * (1,k)⁻¹).1 = z.1 := by simp
    rw [Profile.right_apply, Box.bar_apply, Box.bar_apply]
    rw [fst]; rfl
  let w := max u (B.age * logPrime p)
  have hw : B.age * logPrime p ≤ w := le_max_right ..
  have hw0 : 0 ≤ w := (mul_pos B.pos (ht.pos.trans (ht.lt_logPrime p))).le.trans hw
  have test := slot_to_kernel ht hl hp e (u := u) (le_max_left ..) B hw
    (Box.bar_le_profile hE.compl) (Box.bar_le_profile hF.compl)
  rw [hl.slot_bar_self ht, hl.slot_bar_self ht, compl_compl, compl_compl, ← turn, hk w hw0,
    tangent_gap_of_disjoint e (P.spec p) (t.S B u) (l.cell B u E) (l.cell B u F) hab null,
    hl.rank _ _ hE, ht.rankS] at test
  have real := (mul_eq_zero.mp test).resolve_left (mul_pos ht.mult_pos B.mass_pos).ne'
  have nullE := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp real
  exact ae_le_set.mpr nullE

/-- Recognition direction of the coset theorem, given tangent invariance on kernels. -/
theorem detected [T2Space G] [SecondCountableTopology G]
    (D : Subgroup (TimeGroup G)) (hD : IsClosed (D : Set (TimeGroup G)))
    (cov : ∀ z ∈ D, ∀ w, 0 ≤ w → ∀ f, e.tanGap (P.spec p) (t.T w)
      (l.kernel w f) (l.kernel w (f.right z)) = 0) :
    Detected l e D := by
  let H := D.comap (MonoidHom.inr (Multiplicative ℝ) G)
  have hH : IsCompact (H : Set G) :=
    (hD.preimage (continuous_const.prodMk continuous_id)).isCompact
  intro B w a b s hab hs h
  apply representative H hH hs
  intro k hk
  have compl : Split l e B w a b sᶜ := by
    rw [Split, compl_compl, inf_comm]
    exact h
  have hk' := cov (1,k) hk
  filter_upwards [moves ht hl hp e k hk' hab hs h, moves ht hl hp e k hk' hab hs.compl compl]
    with x h1 h2 using ⟨h1, not_imp_not.mp h2⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
