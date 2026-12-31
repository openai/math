module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Alarm
public import OAI.NumberTheory.Langlands.PlacesRational
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Packets
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation.Alarm.Sides
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Toll
public import OAI.NumberTheory.Langlands.WeightMonodromy.Incidence.Stitches
import OAI.NumberTheory.Langlands.FrobeniusLabel
import OAI.Analysis.Langlands.Growth.Tropical

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Propagation

/-! # Prime dictionary -/

section
open Real WeightMonodromy Incidence

namespace Alarm
variable (a : Alarm)

def places (s : Finset Nat.Primes) := s.map FinPlace.ratEquiv.symm.toEmbedding

lemma mem_places (q : FinPlace ℚ) (s) : q ∈ places s ↔ q.p ∈ s := by
  rw [places, Finset.mem_map]
  simp [Equiv.symm_apply_eq]

lemma place_mass (s) : Packets.Height.mass (places s) = mass s := by
  rw [Packets.Height.mass, places, Finset.sum_map]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [Packets.weight, FinPlace.q_rat, Equiv.coe_toEmbedding, FinPlace.p_ratEquiv_symm]
  rfl

abbrev bad : Set (FinPlace ℚ) := places a.S

lemma unram (q : FinPlace ℚ) (h : q ∉ a.bad) : q.Unram a.d.K := by
  intro w hw
  exact a.valid.unram w (fun hh => h ((mem_places ..).mpr (by rw [← hw, FinPlace.p_restrict]; exact hh)))

lemma root : log (NumberField.rootDiscr a.d.K) ≤ a.p.R := by
  have h : (0 : ℝ) < |(NumberField.discr a.d.K : ℝ)| :=
    abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero _))
  rw [NumberField.rootDiscr_def, Int.cast_abs, log_rpow h, mul_comm, ← div_eq_mul_inv]
  exact a.rd

lemma phase {L H : Packets.Pins a.d.K} {z i q}
    (e : Packets.Link a.bad a.d.t L H z i q) :
    a.d.χ (H.label i) (a.d.b (L.label z)) = a.d.phase q.p := by
  have h : LField.of (ClosureHom.id ℚ) ≤ a.d.K.toLField := by
    apply le_trans _ (LField.of_base _).le
    rw [LField.of_le_of]
    exact fun τ _ => ⟨τ, ClosureHom.id_galMap_apply _⟩
  have hu : (FinPlace.ratEquiv.symm q.p).Unram a.d.K := by
    rw [show FinPlace.ratEquiv.symm q.p = q from FinPlace.ratEquiv.symm_apply_apply q]
    exact a.unram q e.good
  obtain ⟨g, hg⟩ := e.frob
  obtain ⟨w, hw, eq⟩ := (q.frobenius_label_iff (K := a.d.K) h hu
    (a.d.K.proj (g * q.aFrob * g⁻¹))).mpr ⟨g, by rw [ClosureHom.id_galMap_apply]; rfl⟩
  have eq' : w.arFrob ℚ = a.d.K.proj (g * q.aFrob * g⁻¹) := by simpa using eq
  have wp : w.p = q.p := by rw [← hw, FinPlace.p_restrict]
  rw [← hg, ← eq', ← wp]
  apply a.valid.factor
  rw [wp]
  exact mt (mem_places q a.S).mpr e.good

end Alarm

end

/-! # Incidence layouts and prime tags at an alarm -/

section
open Real WeightMonodromy Incidence _root_.Finset Function
open scoped Ac

namespace Alarm
variable (a : Alarm)

abbrev Q (j) := a.board.low (a.low j)
abbrev U (i) := a.board.high (a.high i)
abbrev group (j) := a.board.group (a.low j)

variable {D : Ac.{0}} [Abel D] [Measured D]

structure Loom (X : D) where
  V : Type
  [finite : Fintype V]
  P : Route V a.d.K.G
  eqn : P.toScale = a.scale
  reg : Finset a.d.K.G → Prop
  full : reg univ
  regular : P.Regular reg
  screen : P.Screen a.bad a.d.t
  A : Atlas a.d.K.G (Sb X)
  law : IncidenceLaw P (len D).sb A reg
  u : Finset Nat.Primes
  sample : a.Sample u

attribute [instance] Loom.finite

namespace Loom
variable {a} {X : D} (r : a.Loom X)

lemma vol : r.P.vol = 1 := by rw [r.eqn]; exact a.vol
lemma tiny : r.P.ε ≤ a.p.e 7500 := by rw [r.eqn]; exact a.tiny

abbrev e := r.P.ε * r.P.vol

lemma slack : 112 * r.e ≤ a.p.err := by
  rw [e, r.vol, mul_one]
  tropical [r.tiny, a.p.large]

lemma margin : 14 * r.e ≤ a.p.err := by
  rw [e, r.vol, mul_one]
  tropical [r.tiny, a.p.large]

variable (j i : a.N)

lemma strong : r.P.StrongConnection (a.Q j) (a.U i) (a.group j) :=
  a.modest.strong (by rw [r.eqn]; rfl) r.regular.toRanged
    (by rw [r.eqn]; exact a.low_ok j)
    (by rw [r.eqn]; exact a.high_ok i)
    (by rw [r.eqn]; exact a.strong j i)
    (a.mark_low j) (a.mark_high i)

lemma conn : r.P.Connection (a.Q j) (a.U i) := (r.strong j i).toConnection

abbrev rowWeight := (a.Q j).lowMass r.P.vol
abbrev colWeight := (a.U i).highMass r.P.vol
abbrev w := r.P.weight (a.Q j) (a.U i)
abbrev cells := r.A.edge (a.Q j) (a.U i)

lemma square : Square (len D).sb
    (r.A.low (a.Q j)) (r.rowWeight j)
    (r.A.high (a.U i)) (r.colWeight i)
    (r.cells j i) (r.w j i) r.e :=
  r.law.square (r.conn j i).low (r.conn j i).high r.full (r.conn j i).cut

abbrev low := Row.mk (a.Q j).Vert (a.Q j).label
  (r.square j j).left.exists_layout.choose
abbrev high := Row.mk (a.U i).Vert (a.U i).label
  (r.square i i).right.exists_layout.choose
def edge := (r.square j i).edges.exists_layout.choose

lemma lo : Settled (r.low j).lay (r.A.low (a.Q j)) r.e :=
  (r.square j j).left.exists_layout.choose_spec.settled
lemma hi : Settled (r.high i).lay (r.A.high (a.U i)) r.e :=
  (r.square i i).right.exists_layout.choose_spec.settled

lemma pres : Presents (len D) (r.edge j i) (uncurry (r.cells j i)) (uncurry (r.w j i)) r.e :=
  (r.square j i).edges.exists_layout.choose_spec

lemma left : (r.edge j i).Refines (len D) (r.low j).lay Prod.fst a.p.err :=
  (r.pres j i).settled.refines (r.square j i).left (r.lo j)
    (fun e => (r.square j i).le_left e.1 e.2) r.slack

lemma right : (r.edge j i).Refines (len D) (r.high i).lay Prod.snd a.p.err :=
  (r.pres j i).settled.refines (r.square j i).right (r.hi i)
    (fun e => (r.square j i).le_right e.1 e.2) r.slack

def key := (r.screen.strongTicket (r.strong j i)).choose

abbrev tag (e : (a.Q j).Vert × (a.U i).Vert) := r.key j i (e.2, a.group j e.1)

lemma ticket : r.P.Ticket (a.Q j) (a.U i) (r.tag j i) :=
  (r.screen.strongTicket (r.strong j i)).choose_spec

lemma link {z h} (hw : 0 < r.w j i z h) :
    Packets.Link a.bad a.d.t (a.Q j).pins (a.U i).pins z h (r.tag j i (z,h)) :=
  r.screen.weightLink (r.ticket j i) (r.conn j i).lowGood (r.conn j i).high.quality.fine hw

def test := r.tag i i ⁻¹' (places r.u : Set _)

lemma flash (e) (he : e ∈ r.test i) (h : 0 < rk ((r.edge i i).split.block e)) :
    a.marks.flash ((r.low i).label e.1) ((r.high i).label e.2) := by
  have hw : 0 < r.w i i e.1 e.2 := h.trans_le
    (((r.pres i i).block_le _).trans ((r.square i i).capped _ _))
  have sp := ((a.d.mem_spikes a.C _).mp
    (r.sample.spikes ((mem_places (r.tag i i e) _).mp he))).2
  change ‖a.d.χ ((a.U i).pins.label e.2) (a.d.b ((a.Q i).pins.label e.1))‖ ∈ _
  rw [a.phase (r.link i i hw)]
  exact sp

open Classical in
lemma size (T : Set ((a.Q j).Vert × (a.U i).Vert)) (s)
    (ht : ∀ z h, (z,h) ∈ T → 0 < r.w j i z h → (r.tag j i (z,h)).p ∈ s) :
    rk ((r.edge j i).split.part T) ≤ a.span⁻¹ * mass s := by
  have h := (r.conn j i).total_mass (r.ticket j i) r.regular.toRanged (places s)
  rw [r.vol, one_mul, place_mass,
    show (a.U i).horiz = _ from a.high_horiz i] at h
  rw [← Set.coe_toFinset T]
  refine ((r.pres j i).part_upper (fun e => (r.square j i).capped _ _) T.toFinset).trans ?_
  apply le_trans _ h
  rw [show T.toFinset = univ.filter (· ∈ T) from by ext; simp, sum_filter, sum_filter]
  refine sum_le_sum ?_
  rintro ⟨z,h⟩ _
  split
  · rename_i hz
    split
    · exact le_rfl
    · rename_i no
      exact le_of_not_gt fun hw => no ((mem_places _ _).mpr (ht z h hz hw))
  · split
    · exact ((len D).nonneg _).trans ((r.square j i).capped z h)
    · exact le_rfl

lemma test_size : rk ((r.edge i i).split.part (r.test i)) ≤ 2 / a.p.M :=
  (r.size _ _ _ r.u (fun _ _ h _ => (mem_places _ _).mp h)).trans r.sample.few

abbrev dulls := dull a.marks (r.low j) (r.high i)

lemma earlier (hji : j < i) :
    rk ((r.edge j i).split.part (r.dulls j i)) ≤ a.span⁻¹ * mass (a.d.stripe j i) := by
  apply r.size
  intro z h hd hw
  have link := r.link j i hw
  have band := a.band j i ((r.conn j i).lowGood.pin_mem z)
    ((r.conn j i).highGood.pin_mem h) link.log
  rw [FinPlace.q_rat] at band
  apply a.d.in_stripe hji band
  intro small
  apply hd
  change ‖a.d.χ ((a.U i).pins.label h) (a.d.b ((a.Q j).pins.label z))‖ ≤ _
  rw [a.phase link]
  exact small

lemma dull_avg :
    avg (Iio i) (fun j => rk ((r.edge j i).split.part (r.dulls j i))) ≤ a.p.ε ^ 2 := by
  apply (avg_mono (fun j hj => r.earlier j i (mem_Iio.mp hj))).trans
  rw [avg, ← mul_sum]
  have h := (a.d.sum_stripe (Iio i) i).trans a.failures
  tropical unfold [Schedule.a] [h, a.p.n, a.p.ep]

end Loom
end Alarm

end
