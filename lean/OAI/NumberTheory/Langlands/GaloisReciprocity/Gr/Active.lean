module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Scene.Flat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.Wire
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Compare.Cross
import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Shaft
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Price.PricingBounds
import OAI.NumberTheory.Langlands.RatAPI
import OAI.NumberTheory.Langlands.TapePrimes

/-!
# Wire of the final spindle
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith Mixed
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

variable [∀ i, (A i).R.Coherent]
variable [∀ i, (A i).R.Complete] [∀ i p, ((A i).prime p).canSpec.Good]

theorem Rack.wet_rank [GoodModelAPI] {R : Rail A n} {w : ℝ} (m : Rack r R)
    (h : R.Ready U w) (p a b x) :
    Tendsto (fun i => rk (x i)) U.f (𝓝 (rk (m.wet p a b x))) := by
  rw [m.wet_eq h.active]
  refine ((m.rain h.active p a b).tendsto_rk (R.wet p a b x)).congr' ?_
  filter_upwards [h.stack] with i hi
  rw [Pi.one_apply, one_mul]
  exact ((hi.stages_wet ((A i).prime p).canSpec a b).rank (x i)).trans (one_mul _)

namespace Scene.Departed

private theorem isBox (x : ℝ) (g : (⊥ : GField).G) {ℓ c : ℝ}
    (hl : 0 < ℓ) (hs : ℓ ≤ 0.54) (hc : 0 < c) :
    ∃ D : Box 0.54, Price.leg x ℓ g c = D.profile := by
  let D : Box 0.54 := ⟨⟨x, x + ℓ, by linarith, by linarith⟩, c, hc⟩
  have e : D.band.len = ℓ := add_sub_cancel_left _ _
  exact ⟨D, by rw [← leg_box D g, e]⟩

variable [GoodModelAPI] {s : Scene r n} (h : s.Departed) {w : ℝ} (hw : 0 ≤ w)

include h hw

/-- Transfer lower bounds on box overlap. -/
private theorem overlap (v : FinPlace (⊥ : GField)) (H : ℝ)
    {f g : ScoreProfile} (hf : ∃ D : Box 0.54, f = D.profile) (hg : ∃ D : Box 0.54, g = D.profile)
    {u : ℝ}
    (e : ∀ᶠ i in U.f,
      u ≤ Price.crossLen ((A i).pal ⊥) _ ((s.s i).slot w ⊥) v H f g) :
    u ≤ Price.crossLen (B.pal ⊥) _ (s.final.slot w ⊥) v H f g := by
  obtain ⟨D, rfl⟩ := hf
  obtain ⟨E, rfl⟩ := hg
  obtain ⟨p, rfl⟩ : ∃ p, botPrime p = v := ⟨_, botPrime_p v⟩
  rw [crossLen _ (h.unit p)]
  change u ≤ rk (sp (s.final.X w) p 0 H (s.final.box w D) ⊓
    sp (s.final.X w) p 0 H (s.final.box w E))
  rw [← h.wet_box hw, ← h.wet_box hw]
  have hr := h.ready hw
  let x (D : Box 0.54) := fun i => sp _ p 0 H (s.box w D i)
  suffices u ≤ rk ((s.rack w).wet p 0 H (x D ⊓ x E)) from
    this.trans (rk_mono (le_inf
      ((s.rack w).wet_le hr (.of_forall (fun _ => inf_le_left)))
      ((s.rack w).wet_le hr (.of_forall (fun _ => inf_le_right)))))
  refine ge_of_tendsto ((s.rack w).wet_rank hr p 0 H _) ?_
  filter_upwards [e] with i hi
  rw [crossLen _ (h.weight i p)] at hi
  exact hi

theorem preliminary :
    Price.Preliminary (B.pal ⊥) _ 1 w (s.final.slot w ⊥) where
  toIsSlots := h.toEntered.slots hw
  weakCheap := (h.toEntered.cheap hw).weakCheap
  distant ℓ a b hl hs ha hab hm := by
    refine ⟨0, ?_⟩
    intro v hv x g H hH hu
    have hb := ha.trans hab
    have d : ∀ᶠ i in U.f, Price.DistantTest 1 (logPrime v.p) (v.arFrob ℚ) ℓ a b 0
        (Price.crossLen ((A i).pal ⊥) _ ((s.s i).slot w ⊥) v) := by
      filter_upwards [h.toEntered.active hw] with i hi
      exact (hi.apex v).distant hv (fun _ => Price.crossLen_symm)
        hl (hs.trans (tapeBandwidth_lt_logPrime _).le) ha.le hab.le hm.le
    exact ⟨h.overlap hw v H (isBox _ _ hl hs ha) (isBox _ _ hl hs hb)
        (d.mono fun _ hi => (hi x g H hH hu).1),
      h.overlap hw v H (isBox _ _ hl hs hb) (isBox _ _ hl hs ha)
        (d.mono fun _ hi => (hi x g H hH hu).2)⟩

end Scene.Departed

/-- Final-side comparison credentials. -/
structure Signal (B : Base) : Prop where
  grouping : (B.pal ⊥).PrimeGrouping B.P
  valid : ((B.pal ⊥).artin B.P).Valid
  horizon : ((B.pal ⊥).artin B.P).Horizon
  stamp : ∃ s : Spindle B.R, s.Valid B.pal Set.univ 1

theorem Scene.Departed.final_valid [B.Valid] [B.R.Grouping] [B.R.GroupingEval] [EpochAmplification]
    [GoodModelAPI] {s : Scene r n} (h : s.Departed) (sig : Signal B) :
    s.final.Valid B.pal {⊥} 1 where
  pos := one_pos
  shaft := h.toPath.final_shaft
  holds hw := {
    toValid := h.toPath.final_node hw
    active := by
      rintro _ rfl
      obtain ⟨t, ht⟩ := sig.stamp
      exact Compare.active sig.grouping sig.valid sig.horizon
        (h.preliminary hw) (h.toEntered.cheap hw) ((ht.holds hw).active (Set.mem_univ _))
    refine := by
      rintro _ _ rfl rfl
      exact fun _ _ => by rw [refineSlot_refl]
    increment ht he ha hl := h.increment hw ht he ha hl
  }
  push := by
    rintro _ _ _ _ k rfl
    exact h.toEntered.slot_push k

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
