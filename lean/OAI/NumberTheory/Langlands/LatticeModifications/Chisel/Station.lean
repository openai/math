module

public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Chisel.Hangar
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Cyclones
import OAI.NumberTheory.Langlands.LatticeModifications.Gale.TourVotes
import OAI.NumberTheory.Langlands.LatticeModifications.Station.StationSwept
import OAI.NumberTheory.Langlands.LatticeModifications.TrajBasic

/-!
# Tour presentation at a station
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel
open Gale Rates Filter _root_.Topology
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type u} {U : UFrame I}
  {r : Station I l y} {A : Badges}

private def gig (r : Station I l y) (A : Badges) (P : Reserve) (i : I) :
    Tour (r.v i) A.slots (r.jobs P A i) where
  slot t := ⟨t.1.val.slot, Finset.mem_image_of_mem _ t.1.2⟩
  side t := (r.s i).side t.1.val.col
  color t := (r.s i).color t.1.val.col
  label t x := (x.site (r.s i) t.1 (Finset.mem_image_of_mem _ t.1.2)).label

private def give (r : Station I l y) (A : Badges) (P : Reserve) (i : I)
    (b : Badge) (l' : (r.micro i b).Leaf) :=
  donation S ((r.roll A P i).leaf S.chassis b l') ((r.s i).color b.col)

private lemma gig_votes_eq (r : Station I l y) (A : Badges) (P : Reserve) (i : I)
    (k : A.slots) (s : Bool) (a) :
    (gig r A P i).votes k s a =
      ∑ b ∈ A, if b.slot = k.val ∧ (r.s i).side b.col = s then
        (∑ j ∈ (P.bits b).leaves (r.micro i b), give r A P i b j) a
      else 0 := by
  simp only [Tour.votes,Finset.sum_apply,gig,Subtype.ext_iff,ite_apply,Pi.zero_apply]
  refine ((r.roll A P i).sum (fun b j =>
    if b.slot = k.val ∧ (r.s i).side b.col = s then give r A P i b j a else 0)).trans ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases h : b.slot = k.val ∧ (r.s i).side b.col = s
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h,Finset.sum_const_zero]

private lemma gig_votes (hr : r.Valid U A) (P : Reserve) :
    Tendsto (fun i => (gig r A P i).votes) U.f (𝓝 (r.votes A P)) := by
  refine tendsto_pi_nhds.mpr fun k => tendsto_pi_nhds.mpr fun s => tendsto_pi_nhds.mpr fun a => ?_
  simp only [gig_votes_eq,Station.votes]
  refine tendsto_finsetSum _ fun b hb => ?_
  have h := tendsto_pi_nhds.mp (tendsto_sum_donation S (r.x b) (hr.flight.big b hb) (P.bits b)
    (hr.s.color b hb) (fun i => (r.roll A P i).ask b)) a
  split
  · rename_i h'
    refine h.congr' ?_
    filter_upwards [hr.s.side b hb] with i hi
    rw [hi,ite_eq_left h']
    rfl
  · rename_i h'
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hr.s.side b hb] with i hi
    rw [hi,ite_eq_right h']

variable [HaveTrajectory]
  {e : ℕ → ∀ i, Set (r.poses A i)}
  (he : ∀ N i P, P ∈ e N i → r.AllowsMark A N i P ∨ r.Court A N i P)

include he in
private lemma gig_inBounds (hr : r.Valid U A) (P : Reserve) (N) :
    ∃ K, ∀ᶠ i in U.f, (gig r A P i).InBounds K (e N i) := by
  obtain ⟨B,hB⟩ := colorBound hr
  obtain ⟨C,hC⟩ := songBound hr N
  refine ⟨max B C,?_⟩
  filter_upwards [hB,hC,ordered hr] with i hi hi' ho
  constructor
  · intro t; exact subset_closure (ho t.1 t.1.2)
  · intro t; exact (hi t.1 t.1.2).trans (le_max_left ..)
  · intro t x y h h'
    change _ • x.label _ = _ • y.label _
    rw [h,h']
  · intro x hx t a
    exact (hi' t.1 t.1.2 x (he N i x hx) (r.micro i t.1) t.2.val a).mono (le_max_right ..)

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {D : ∀ i, Vox R p (C i)}


include he in
lemma manifest (hr : r.Valid U A) (P : Reserve) (q : Gears) :
    Manifest U D e (r.votes A P) (r.lab R P A)
      (r.capsule D q P A).cut (r.capsule D q P A).mass :=
  ⟨_,fun _ => inferInstance,_, gig r A P,
    Station.jobs_fast hr (fun _ => P),gig_inBounds he hr P,gig_votes hr P,
    r.jobs_mass P A,fun i => ⟨_, r.jobs_strum (D i) P A i⟩⟩

lemma cyclones [TourAPI] {f : Fleet R p} (hs : f.SweepLaw.{u}) (l : S.Scope p) :
    f.Cyclones.{u} l := by
  intro I U C _ _ _ _ _ _ _ D hD y r A hr P
  exact (manifest (e:=r.AllowsMark A) (fun _ _ _ => Or.inl) hr P
    (f.gears S.chassis)).forecast hs hD

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
