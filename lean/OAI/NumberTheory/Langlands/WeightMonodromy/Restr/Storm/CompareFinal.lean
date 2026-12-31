module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Compare.Laws
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Compare.Cross
import all OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.PitchProof
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.ChamberClosure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Packet.Chamber.Awning
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Strike

/-!
# Jet comparisons (including quantitative late representation)
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D}

namespace Compare

/-- To estimate rank distance, fill both members using a slightly smaller digit.
At depth h, giving up width `h * exp (-z)` suffices. -/
private lemma error {R : Type} [CompleteLattice R] [Ranked R] [CutOK R]
    {d h a z : ℝ} (hd : 0 ≤ d) (hh : 0 ≤ h) (ha : 0 ≤ a)
    {y : R} (ry : rk y = h * (d * a))
    {f : ℝ → R} (rf : ∀ b ∈ Set.Icc 0 a, rk (f b) = h * (d * b)) (mf : Monotone f)
    (fill : ∀ t ∈ Set.Icc (0 : ℝ) 1, h ≤ (1-t) * (a * exp z) → f (t*a) ≤ y) :
    rdist y (f a) ≤ 2 * h^2 * d * exp (-z) := by
  let b := a - h * exp (-z)
  have meet : h * (d * b) ≤ rk (y ⊓ f a) := by
    rcases le_or_gt b 0 with bn|bp
    · exact (mul_nonpos_of_nonneg_of_nonpos hh (mul_nonpos_of_nonneg_of_nonpos hd bn)).trans
        (rk_nonneg _)
    have ba : b ≤ a := sub_le_self _ (by positivity)
    have ap := bp.trans_le ba
    rw [← rf b ⟨bp.le, ba⟩]
    apply rk_mono
    refine le_inf ?_ (mf ba)
    rw [← div_mul_cancel₀ b ap.ne']
    apply fill _ ⟨div_nonneg bp.le ap.le, (div_le_one ap).mpr ba⟩
    rw [← mul_assoc, sub_mul, one_mul, div_mul_cancel₀ _ ap.ne']
    have e : a - b = h * exp (-z) := sub_sub_cancel ..
    rw [e, mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
  rw [rdist, gap, gap, inf_comm (f a), ry, rf a ⟨ha, le_rfl⟩]
  dsimp only [b] at meet
  linarith

private lemma late {L : Panel.Law Ω} {C : Chart A} (g : A.Good L) (H : C.Law)
    (v : FinPlace P) : Late C v where
  exists_full {a} ha anchor l := by
    have hp := r.label_valid v
    have hw := div_nonneg ha hp.L_pos.le
    let J : Band K.G := Band.Ico l (l + (r.phase v).L)
    refine ⟨fun t g e => (J.support_profile_le _ (show (t,g) ∈ _ from e)).1, ?_, ?_⟩
    · rw [paperA, div_div_eq_mul_div, mul_comm, mul_div_assoc]
      exact cover_one hp hw l
    · intro t g
      have h := (J.profile_apply_le _ t g).trans (max_le le_rfl hw)
      exact (mul_le_mul_of_nonneg_right h
        (Real.log_nonneg (by exact_mod_cast r.anchor.prop.one_lt.le))).trans anchor
  late {ν} fit {a} ha room {x} hx full {slope} above {l u} lu := by
    have hp := r.label_valid v
    have pp : 0 < paperA r v := div_pos hp.L_pos (Nat.cast_pos.mpr hp.e_pos)
    have e : (a / paperA r v) * ((r.phase v).L / (r.phase v).e) = a := div_mul_cancel₀ a pp.ne'
    have cost := (Chamber.cost_full hp full).trans e
    have mass := Chamber.mass_full hp full
    rw [K.card_G, e] at mass
    have le := cost.le.trans room
    have hub := hubAPI g H fit v
    have m := hub.own hx (div_nonneg ha pp.le) full above le
    rw [e] at m
    intro d h y f
    have hh : 0 ≤ h := sub_nonneg.mpr lu
    have both (t) (ht : t ∈ Set.Icc (0 : ℝ) 1) (q : h ≤ (1-t) * (a * exp slope)) :
        image C v ν (x.scale t) l u ≤ f a ∧ f (t*a) ≤ y := by
      simpa only [one_mul, StepProfile.scale_one] using m t 1 ht.1 ht.2 le_rfl l u q
    have ry : rk y = h * (d * a) := by
      unfold y image
      rw [A.ar.rk_sp, max_eq_left hh, hub.rk_mark hx le, mass]
    have rf b (hb : b ∈ Set.Icc 0 a) : rk (f b) = h * (d * b) := by
      unfold f
      rw [A.ar.rk_sp, max_eq_left hh, H.len_digit fit,
        min_eq_right (hb.2.trans room), max_eq_left hb.1]
    have mf : Monotone f := fun _ _ p => A.ar.sp_mono v (H.mono_digit fit _ p) ..
    exact ⟨cost, ry, (rf _ ⟨ha, le_rfl⟩).trans ry.symm, both,
      error (Nat.cast_nonneg _) hh ha ry rf mf fun t ht q => (both t ht q).2⟩

end Compare

public theorem compares {L : Panel.Law Ω} {C : Chart A} (g : A.Good L) (H : C.Law)
    (v : FinPlace P) : Compare.Laws C v :=
  ⟨Compare.cross g H v, Compare.late g H v⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
