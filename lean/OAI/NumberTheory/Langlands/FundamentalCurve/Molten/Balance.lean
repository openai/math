module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Slots
public import OAI.NumberTheory.Langlands.FundamentalCurve.Molten.Local

/-!
# Sufficient bounds for the expectation formula

Tightness at full slots follows from a pointwise lower bound there and the integrated
upper bound. Localized increment estimates then are forced sharp everywhere as well.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Molten

open _root_.MeasureTheory ArithmeticIntersections Arith Filter

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (l : t.Label G) (p : Nat.Primes)

def average (w d : ℝ) (f g : Profile G) : ℝ :=
  (∫ e, contact l e w d f g ∂P.law p) / t.mult

theorem average_symm (w d) (f g : Profile G) : average l p w d f g = average l p w d g f := by
  unfold average
  congr 1
  exact integral_congr_ae (Eventually.of_forall fun e => contact_comm ..)

theorem ic (w d) (f g : Profile G) :
    Integrable (fun e => contact l e w d f g) (P.law p) :=
  (continuous_contact ..).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {l p}
variable {j : ℤ} {A B C : Box L} {w d : ℝ}

private theorem here (ht : t.Valid) {D : P.Eval p → Set (TimeGroup G)}
    (inc : ∀ e, Mixed l e (D e) j A B w d) :
    Here (average l p w d) (j * logPrime p) A.profile B.profile := by
  intro f f' g g' le hf le' hg hlt
  unfold average at hlt
  rw [← sub_div, ← sub_div, div_lt_div_iff_of_pos_right ht.mult_pos,
    ← integral_sub (ic ..) (ic ..), ← integral_sub (ic ..) (ic ..)] at hlt
  obtain ⟨e,h⟩ : ∃ e : P.Eval p, 0 < mixed l e w d f f' g g' := by
    by_contra! nh
    exact hlt.not_ge (integral_mono ((ic ..).sub (ic ..)) ((ic ..).sub (ic ..))
      (fun e => sub_nonpos.mp (nh e)))
  obtain ⟨h,_,a,ha,hb⟩ := ((inc e).increments le hf le' hg).2 h
  exact ⟨a,ha,_,hb,rfl⟩

variable [T2Space G] [SecondCountableTopology G] [LengthComplete R.G]

theorem balance {D : P.Eval p → Set (TimeGroup G)} {Ω : Measure (TimeGroup G)}
    (ht : t.Valid) (hl : l.Valid) (hp : p ∈ t.uses) (hw : 0 ≤ w)
    (inc : ∀ e, Mixed l e (D e) j A B w d) (sep : A.band.hi < B.band.lo)
    (fin : FiniteOffOne Ω) (inv : MeasurePreserving (·⁻¹) Ω Ω)
    (price : Bounds (average l p w d) Ω A.profile B.profile)
    (price' : Bounds (average l p w d) Ω B.profile A.profile)
    (lower : ∀ e : P.Eval p,
      t.mult * sumWave (Ω.restrict (stamp (j * logPrime p))) A.profile B.profile ≤
        contact l e w d A.profile B.profile) :
    Expected l p (Ω.restrict (stamp (j * logPrime p))) A B w d := by
  let x := j * logPrime p
  let cost := sumWave (Ω.restrict (stamp x))
  let paid := average l p w d
  let F := A.profile (G := G)
  let J := B.profile (G := G)
  let due := cost F J
  have pos := ht.mult_pos
  have hit : Here paid x F J := here ht inc
  have hit' := hit.swap (average_symm l p w d)
  have bounds : cost F J ≤ paid F J := by
    apply (le_div_iff₀ pos).mpr
    rw [mul_comm]
    simpa [F,J,cost,x] using
      integral_mono (integrable_const (t.mult * due)) (ic l p w d F J) lower
  have diag : Disjoint (tsupport F) (tsupport J) := disjoint le_rfl le_rfl sep
  have mean (f g : Profile G) (hf : f ≤ F) (hg : g ≤ J) :
      (∫ e, contact l e w d f g ∂P.law p) = t.mult * cost f g := by
    rw [mul_comm, ← div_eq_iff pos.ne']
    change paid f g = cost f g
    apply le_antisymm
    · apply sub_nonneg.mp
      refine le_trans ?_ (shortfall_mono fin diag price hit (show 0 ≤ f from bot_le) hf hg)
      have pg : pairing 0 g = 0 := by
        ext z
        by_contra n
        obtain ⟨a,h,_⟩ := pairing_test _ _ _ n
        exact h rfl
      simp [sumWave, pg, average, contact_zero ht hl hp _ hw]
    · apply sub_nonpos.mp
      refine (shortfall_mono fin diag price hit hf le_rfl hg).trans ?_
      have next := shortfall_mono fin diag.symm price' hit' hg le_rfl le_rfl
      rw [sumWave_stamp_swap inv, sumWave_stamp_swap inv,
        average_symm _ _ _ _ g, average_symm _ _ _ _ J] at next
      exact next.trans (sub_nonpos.mpr bounds)
  refine ⟨fun hf hg => ⟨ic ..,
    (integrable_pairing _ _ fin (disjoint hf hg sep)).restrict⟩, fun hf hg => mean _ _ hf hg, ?_⟩
  have ae : (fun _ => t.mult * due) =ᵐ[P.law p] fun e => contact l e w d F J :=
    (integral_eq_iff_of_ae_le (integrable_const _) (ic l p w d F J) (Eventually.of_forall lower)).mp
      (by simpa using (mean F J le_rfl le_rfl).symm)
  exact congrFun (Measure.eq_of_ae_eq ae.symm (continuous_contact ..) continuous_const)

end OAI.NumberTheory.Langlands.FundamentalCurve.Molten
