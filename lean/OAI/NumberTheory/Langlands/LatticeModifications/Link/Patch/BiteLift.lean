module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bite
import OAI.NumberTheory.Langlands.LatticeModifications.SpeedRoom

/-!
# Extending a bite

For a fixed patch perturb **upwards** to a rational speed in the same
strict regime, upon fixing aperture/test tolerance. The rational nibble
lower bound transports through inlet restriction at the very same tier.
Thus we needn't interpolate in the studio or perturb actual clocks.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
open Filter _root_.Topology

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}

def tuneSpeed (L : Patch l) (w : S.clock.Panel → ℝ) : Patch l :=
  { L with w }

variable {L : Patch l}

lemma Fit.up_tune (h : L.Fit) {j} (hj : j < L.aperture) {target} (lt : target < L.volume j) :
    ∃ w ≥ L.w, (L.tuneSpeed w).Rational ∧ (L.tuneSpeed w).Fit ∧
      j < (L.tuneSpeed w).aperture ∧ target < (L.tuneSpeed w).volume j := by
  have ap : ContinuousAt (fun w => (L.tuneSpeed w).aperture) L.w := by
    change ContinuousAt (fun w => S.clock.fuel L.hub w *
      min (L.hubWidth L.base) (L.hubWidth L.arm)) L.w
    exact ((S.clock.continuous_fuel.comp ((continuous_const (y:=L.hub)).prodMk continuous_id')).mul
      continuous_const).continuousAt
  have vol : ContinuousAt (fun w => (L.tuneSpeed w).volume j) L.w :=
    ClockData.contact_speed_cont h.span.native.pos (S.clock.signed (S.clock.span L.polar)) j
  obtain ⟨w,lim,le,rat⟩ := rat_descenders L.w
  obtain ⟨n,span,a,v⟩ := (lim.eventually (h.span.has_room.and
    ((ap.eventually (eventually_gt_nhds hj)).and (vol.eventually (eventually_gt_nhds lt))))).exists
  exact ⟨w n,fun i => (le n i).le,rat n,{ h with span := span },a,v⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K} [Serre.Available.{0}]
  {H : Fleet R p}

lemma Nibble.of_tune {d δ j ε t a : ℝ} {n : ℕ} {Ω : Anchor.Plaque S} {w}
    (speed : L.w ≤ w) (ht : 0 ≤ t)
    (hit : (L.tuneSpeed w).Nibble H d δ j
      ((L.tuneSpeed w).volume j - (L.volume j - ε)) Ω t a n) :
    L.Nibble H d δ j ε Ω t a n := by
  intro I y U _ r A T hr ar hv v width D base
  let Ω' := (Ω : Set (Offset S.n F))
  have sub : r.inlet A v D L.base L.arm w t Ω' ⊆ r.inlet A v D L.base L.arm L.w t Ω' := by
    refine Set.inter_subset_inter .rfl (U.sees_mono fun x hx => Station.mem_cables.mpr ?_)
    exact (Station.mem_cables.mp hx).slower (mul_nonneg (v.width_pos _).le ht) speed
  have covers := base.forms.covers.subdomain sub
  have g : (T.cap r A).HasReel hv v D L.base L.arm w t Ω' (j*t) :=
    OrderSheet.forms_of_covers (Soft.const (Station.isOpen_link_inlet (r.isOpen_berth ..)) _) covers
  have bill := hit T hr { ar with } hv v width g
  rw [sub_sub_cancel] at bill
  exact bill.trans (clip_mono_left (g.forms.le covers) _ _)

lemma via_rational (rate : ∀ D : Patch l, D.Fit → D.Rational → D.Bite H)
    (h : L.Fit) : L.Bite H := by
  intro d pos j hj ε pe u pu
  obtain ⟨w,le,rat,fit,ok,high⟩ := h.up_tune hj.2 (sub_lt_self _ pe)
  filter_upwards [rate _ fit rat d pos j ⟨hj.1,ok⟩ _ (sub_pos.mpr high) u pu] with Ω x
  obtain ⟨δ,pd,t,ht,a,pa,n,hit⟩ := x
  exact ⟨_,pd,_,ht,_,pa,n,Nibble.of_tune le ht.1.le hit⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Link.Patch
