module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Station
public import OAI.NumberTheory.Langlands.LatticeModifications.Drum
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourVotes
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Wool
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic
import OAI.NumberTheory.Langlands.LatticeModifications.RatesRoll

/-!
# Tour with a drum tape
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel

open CategoryTheory.Langlands
open Gale Rates Filter _root_.Topology
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type u} {U : UFrame I}
  {r : Station I l y} {A : Badges}


variable {d : Drum S I}

private abbrev notes (r : Station I l y) (d : Drum S I) (i : I) (_ : Unit) :
    LeafJob S.chassis :=
  ⟨d.chip r, d.micro r i, d.leaf r i, 0⟩

private def beat (r : Station I l y) (n : d.Note A) (i : I) :
    Tour (r.v i) A.slots (notes r d i) where
  slot _ := ⟨_,n.2⟩
  side _ := n
  color _ := d.color n
  label _ _ := d.here i

private lemma fast (hr : r.Valid U A) (hd : d.Valid r U A) :
    FastJobs U (notes r d) := by
  have h : BigMicro U (d.micro r) := hr.flight.big _ (Badges.mem_atSlot.mp hd.fast.1).1
  constructor
  · simp only [Fintype.sum_unique]
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0) |>.comp h.lg).inv_tendsto_atTop
  · refine ⟨S.chassis.chipAperture (d.chip r),Eventually.of_forall fun i => ?_⟩
    rw [Fintype.sum_unique]
    refine le_trans ?_ (S.chassis.sum_aperture_le (d.chip r) (d.micro r i))
    exact Finset.single_le_sum (f := S.chassis.aperture (d.chip r) (d.micro r i))
      (fun _ _ => S.chassis.aperture_nonneg ..) (Finset.mem_univ (d.leaf r i))
  · intro t
    filter_upwards [h.eventually (eventually_ge_atTop (t (d.chip r)))] with i hi
    exact fun _ => ⟨hi, (abs_zero (α:=ℝ)).le.trans (by positivity)⟩

private lemma beat_votes (hj : FastJobs U (notes r d)) (n : d.Note A) :
    ∃ w, Tendsto (fun i => (beat r n i).votes) U.f (𝓝 w) := by
  obtain ⟨K,hK⟩ := hj.aperture
  let M := ‖S.clock.vote (d.color n)‖
  have h : ∀ᶠ i in U.f, (beat r n i).votes ∈ Metric.closedBall 0 (K*M) := by
    filter_upwards [hK] with i hi
    rw [Fintype.sum_unique] at hi
    have hn := mul_nonneg ((LeafJob.aperture_nonneg _).trans hi) (show 0 ≤ M from norm_nonneg _)
    rw [Metric.mem_closedBall,dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg hn).mpr fun k => (pi_norm_le_iff_of_nonneg hn).mpr fun s => ?_
    simp only [Tour.votes,Fintype.sum_unique]
    split
    · exact (norm_donation_le ..).trans (mul_le_mul_of_nonneg_right hi (norm_nonneg _))
    · rwa [norm_zero]
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall _ _).ultrafilter_le_nhds
    (U.ultra.map (fun i => (beat r n i).votes)) (le_principal_iff.mpr h)
  exact ⟨w,hw⟩

variable [HaveTrajectory]

private lemma beat_inBounds (hd : d.Valid r U A) (n : d.Note A) (N) :
    ∃ C, ∀ᶠ i in U.f, (beat r n i).InBounds C (r.Court A N i) := by
  obtain ⟨M,hm⟩ := hd.compact
  obtain ⟨C,_,hc⟩ := l.heights.site_bound ‖d.color n‖ N (S.levels.isCompact M)
  refine ⟨max ‖d.color n‖ C,?_⟩
  filter_upwards [hm] with i hi
  constructor
  · intro; exact subset_closure ⟨hd.strict _, hd.spread _⟩
  · intro; exact le_max_left ..
  · intros; rfl
  · intro x hx j a
    exact (hc ((beat r n i).site j x) (hx.bound ..) hi le_rfl _ _ _).mono (le_max_right ..)

private def solo {K : LabelKit} (L : Lab K) : Lab.Parts L (fun _ : Unit => L) where
  get _ := id
  isMap _ := .id _
  bij := ⟨fun _ _ h => congrFun h (), fun f => ⟨f (),rfl⟩⟩

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {D : ∀ i, Vox R p (C i)}

private lemma manifest_beat (hr : r.Valid U A) (hd : d.Valid r U A) (n : d.Note A) :
    ∃ w, Manifest U D (r.Court A) w (d.stamp r R)
      (fun i x => d.pin r (D i) i (x.pair ⟨_,n.2⟩) n)
      (fun i => (d.micro r i).tail) := by
  have h := fast hr hd
  obtain ⟨w,hw⟩ := beat_votes h n
  refine ⟨w,_,fun _ => inferInstance,_,beat r n,h,beat_inBounds hd n,hw,?_,?_⟩
  · intro i; simp [LeafJob.mass]
  · intro i
    refine ⟨solo _,fun x => ?_⟩
    apply Weaver.tile_id_eq.mp
    rw [strum,(D i).weave.tile_weave,Fintype.prod_unique]
    rfl

private lemma manifest_tape (hr : r.Valid U A) (q : Gears) (P : Reserve) (t : d.Tape A)
    (hd : d.Good r U t) :
    ∃ w, Manifest U D (r.Court A) w (d.lab r R P A t)
      (d.capsule r D q P A t).cut (d.capsule r D q P A t).mass := by
  induction t with
  | nil =>
    exact ⟨_, manifest (e:=r.Court A) (fun _ _ _ => Or.inr) hr P q⟩
  | cons n t ih =>
    have hv := hd (by simp)
    obtain ⟨w,hw⟩ := manifest_beat (D:=D) hr hv n
    obtain ⟨v,hv⟩ := ih (fun _ => hv)
    exact ⟨_,hw.mul hv⟩

variable [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]


lemma climate [TourAPI] {f : Fleet R p} (hs : f.SweepLaw.{u}) (hD : ∀ i, f.has (D i))
    (hr : r.Valid U A) (q : Gears) (P : Reserve) (t : d.Tape A) (hd : d.Good r U t) :
    ∃ w, r.Climate U A (d.capsule r D q P A t) (r.Court A) w := by
  obtain ⟨w,hw⟩ := manifest_tape (D:=D) hr q P t hd
  exact ⟨w,hw.forecast hs hD⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
