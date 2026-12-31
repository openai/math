module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Recovery
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.BandBasic
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Strike
import OAI.NumberTheory.Langlands.PrismScore
import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.RampLevels
import OAI.NumberTheory.Langlands.IsRamp.RampLaw
import OAI.NumberTheory.Langlands.AR.Room.Prism
import OAI.NumberTheory.Langlands.AR.Basic

/-!
# Recovery of packet jets from synchronized inputs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

open Real Packet Thick

/-- Reading a bounded score in interval [a, b] gives a specialization
sandwiched by those of its endpoint levels. -/
private lemma slab {V} {n : V → ℝ} {R : AR n} {S : R.Stationary}
    {v X} (Q : R.Room S v X) {F x} (s : Q.prism.Sends F x) {a b} (h : a ≤ b) :
    R.sp v (F.ge b) a b ≤ Q.cut a b x ∧ Q.cut a b x ≤ R.sp v (F.gt a) a b := by
  rw [← Q.lift_le, ← Q.lift_le (U := Q.cut ..), Q.lift_cut, ← Q.prism_strip, ← Q.prism_strip,
    inf_comm x, inf_sup_assoc_of_le _ (?_ : shift (0:Q) a ≤ shift 0 b), inf_comm]
  · exact ⟨le_inf (s.strip_le ..) (Q.prism.strip_le h _), s.clip_le h⟩
  · exact shift_mono_right _ h

private lemma scaled {Λ : Type} [CompleteLattice Λ] [Ranked Λ] [CutOK Λ]
    (p : ℝ → Λ) {T} (h : 0 < T) :
    ((Score.ramp p).scale T).InRange 0 T := by
  simpa using (Score.ramp_range p).scale h.le

lemma clip_reading {V} {n : V → ℝ} {R : AR n} {S : R.Stationary}
    {v X} (Q : R.Room S v X) {p : ℝ → Sb (R.gen X)} {m T}
    (r : IsRamp p m) (hT : 0 < T) {l u} (e : l ≤ u) (w : u-l ≤ T) :
    let raw := Q.cut l u (shift (Q.prism.send ((Score.ramp p).scale T)) l)
    let dest := R.sp v (p 1) l u
    raw ≤ dest ∧ rk dest - rk raw ≤ m * ((u-l)^2 / T) := by
  intro raw dest
  obtain ⟨lo, hi⟩ := slab Q ((Q.prism.sends_bounded (scaled p hT).bounded).addConst l) e
  have gt0 := r.gt (show (1:ℝ) ∈ Set.Icc (0:ℝ) 1 from ⟨zero_le_one, le_rfl⟩)
  rw [sub_self] at gt0
  rw [Score.gt_addConst, Score.gt_scale _ hT, sub_self, zero_div, gt0] at hi
  rw [Score.ge_addConst, Score.ge_scale _ hT] at lo
  refine ⟨hi, ?_⟩
  have ok : 1 - (u-l)/T ∈ Set.Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr ((div_le_one hT).mpr w),
     sub_le_self _ (div_nonneg (sub_nonneg.mpr e) hT.le)⟩
  have cut : R.sp v (p (1-(u-l)/T)) l u ≤ raw := by
    rw [← r.gt ok, sub_sub_cancel]
    exact (R.sp_mono v ((Score.ramp p).gt_le_ge _) _ _).trans lo
  refine (sub_le_sub_left (rk_mono cut) _).trans ?_
  dsimp only [dest]
  rw [R.rk_sp, R.rk_sp, r.rk_one, r.rk_eq ok, max_eq_left (sub_nonneg.mpr e)]
  exact le_of_eq (by ring)

private lemma select {X Y M N : Type} [Zero Y]
    (a : M → X) (b : N → Y) (p : M → N → Prop)
    (h : ∀ {i j k l}, p i j → p k l → a i = a k → b j = b l) :
    ∃ f : X → Y, ∀ i j, p i j → f (a i) = b j := by
  have one (x) : ∃ y, ∀ i j, p i j → a i = x → y = b j := by
    by_cases t : ∃ i j, p i j ∧ a i = x
    · obtain ⟨i, j, e, d⟩ := t
      exact ⟨b j, fun _ _ s d' => h e s (d.trans d'.symm)⟩
    · exact ⟨0, fun i j e d => False.elim (t ⟨i, j, e, d⟩)⟩
  choose f hf using one
  exact ⟨f, fun i j e => hf _ i j e rfl⟩

variable {K P : GField} {r : Request K P} {s : Press r} {Ω : Type} {D : ℝ}
  {A : Source s Ω D} {L : Panel.Law Ω}
  {C : Chart A}

theorem recovery (g : A.Good L) (hC : C.Law) (v : FinPlace P) : Recovery C v := by
  intro ν h H c reson B F
  obtain ⟨f, hf⟩ := select B.prism.send F.prism.send (Sync c.cert) c.send_eq
  refine ⟨f, hf, ?_⟩
  intro x T a w hT k k' reading
  have src := g.law.ramp_mark w
  have dst := hC.ramp h a v w
  have ks : k.InRange 0 T := scaled _ hT
  have ds : k'.InRange 0 T := scaled _ hT
  have sync : Sync c.cert k k' := by
    refine ⟨reson.cue a T, ks.1, ds.1, ks.bounded, ds.bounded, ?_⟩
    rw [Score.mean_scale _ hT.le, Score.mean_scale _ hT.le]
    exact congrArg _ (src.mean.trans dst.mean.symm)
  refine ⟨sync, ?_⟩
  intro l u e b
  rw [show f reading = F.prism.send k' from hf k k' sync,
    show C.mark ν x = C.stroke ν x 1 by rw [Chart.stroke, x.scale_one]]
  exact clip_reading F dst hT e b

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm

