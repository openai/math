module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Hull
public import OAI.NumberTheory.Langlands.LatticeModifications.MerThrough

/-!
# Stowage invariant at tame points
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p) (b : l.Turn)

open scoped AtSea

local notation "Sea" => l.field.osc

/-- Integral strip dial. -/
abbrev Dial (k : l.Tack) := k.bands.Strip Unit (WI p)

/-- Its meromorphic gauge. -/
def wake {k : l.Tack} (g : Dial k) : Gauge S.n Unit (Sea).WB := Gauge.map WB.of g.u

lemma wake_cape {k : l.Tack} (g : Dial k) : Cape Sea (wake g) 0 :=
  ⟨le_rfl, ((Gauge.wb_pole_zero_iff _).mpr ⟨_, rfl⟩).clean⟩

variable {z}

def Stowed (n : ℕ) (g : Dial b.k) (x : a.String z) : Prop :=
  ∃ G u, a.Echo b.k (wake g) G u b.slip x ∧
    (∀ r, (cuff Sea b.k (wake g) r).Beat (G r) (b.reserve n r)) ∧
    ∀ i j, ‖u i j‖ ≤ Real.exp (-b.aux (b.now n))

lemma Stowed.moored {a : l.Raft} {b : l.Turn} {n g} {x : a.String z}
    (h : a.Stowed b n g x) {N} (d : a.Hull N) (clear : Clear z b.slip) :
    a.Moored N x := by
  obtain ⟨_, _, e, _⟩ := h
  exact e.moored d (wake_cape _) b.slip_pos (by simpa using clear)

/-! ## Boarding -/

local notation "lift" => Gauge.map (algebraMap (WI p) (WR p))

lemma inc_of {n : ℕ} {E : Type} (x : Gauge n E (WI p)) :
    inc Sea (Gauge.map WB.of x) = Gauge.map MF.of (lift x) := by
  ext; exact (MF.of_algebraMap _).symm

variable (l) in
include l in
lemma mer_beat {x y : Gauge S.n Unit (WI p)} {s} (h : Gauge.Congr (iDep p s) x y) :
    Gauge.Beat (Gauge.map WB.of x) (Gauge.map WB.of y) s := by
  have h' : Gauge.Congr (dep p s) (lift x) (lift y) :=
    h.map _ (Tags.comap_depth ..).ge
  exact (Gauge.beat_ofWB _ _).mp (by
    change Gauge.Beat (inc Sea _) (inc Sea _) s
    rw [inc_of, inc_of]
    exact Gauge.beat_of_congr h')

lemma inwind_of (J : Rows l (WR p)) (r) :
    inwind Sea (rows MF.of J) r = Gauge.map MF.of (a.entry z J r) := by
  rw [inwind, gust_twist a z, entry, incoming, breech, breech]
  split
  · ext; exact ((a.sea0 z).frob _).symm
  · rfl

lemma pilot_small (g : Dial b.k) (hg : g.Small (iDep p (b.pre b.k))) (r) :
    Gauge.Beat (a.pilot Sea b.k (wake g) r) 1 b.slip := by
  rw [pilot]; split
  · let y := gust Sea (b.k.hops r) (inc Sea (wake g))⁻¹
    have t : Gauge.Beat y 1 (b.k.amp r * b.pre b.k) := by
      unfold y wake Tack.amp
      rw [← map_inv, ← map_inv, ← map_one (gust ..)]
      refine gust_beat _ _ ?_
      rw [← map_one (inc Sea)]
      refine (Gauge.beat_ofWB _ _).mpr ?_
      rw [← map_one (Gauge.map WB.of)]
      refine mer_beat l ?_
      simpa using (Bands.Strip.small_iff _ _ |>.mp hg).inv
    have le := b.slip_report b.D b.k
    have budget : b.slip + 2 * 0 ≤ b.k.amp r * b.pre b.k := by
      rw [mul_zero, add_zero]
      exact le.trans (le_mul_of_one_le_left (b.slip_pos.le.trans le) (b.k.amp_one r))
    simpa only [mul_one, mul_inv_cancel] using ((t.mul_left (spar_clean Sea (a.seat b.k)).pole
      b.slip_pos.le budget).mul_right (spar Sea (a.seat b.k))⁻¹)
  · exact Gauge.Beat.refl ..

lemma cuff_small (g : Dial b.k) (hg : g.Small (iDep p (b.pre b.k))) :
    Gauge.Beat (cuff Sea b.k (wake g) b.k)
      (Gauge.map WB.of g.u⁻¹) (b.reserve 0 b.k) := by
  have t : Gauge.Beat (wake g) 1 (b.pre b.k) := by
    rw [wake, ← map_one (Gauge.map WB.of)]
    exact mer_beat l ((Bands.Strip.small_iff _ _).mp hg)
  have v : Gauge.Beat (swirl Sea (l.lap b.k.e) (wake g)) 1
      (b.k.fieldSize * b.pre b.k) := by
    refine (Gauge.beat_ofWB _ _).mp ?_
    change Gauge.Beat (inc Sea _) (inc Sea _) _
    rw [← gust_inc, map_one, Tack.fieldSize]; push_cast
    simpa using gust_beat Sea (l.lap b.k.e) (show Gauge.Beat (inc Sea _) (inc Sea _) _
      from (Gauge.beat_ofWB _ _).mpr t)
  rw [cuff, ite_eq_left rfl, map_inv]
  simpa only [wake, one_mul] using (v.mono b.init_here).mul_right (wake g)⁻¹

lemma onboard {x : a.String z} {t s}
    (h : a.Box x t s) (rt : Tide t) (pos : 0 < s) (k : l.Tack) :
    ∃ G u J, a.Spin z Sea G J ∧ a.Pairs J u x ∧
      (∀ r, Gauge.Beat 1 (J r) (t r)) ∧
      (∀ r, Gauge.Beat 1 (G r) (t r)) ∧
      (∀ i j, ‖u i j‖ ≤ Real.exp (-s)) ∧
      ∃ g : Dial k, g.Small (iDep p (t k)) ∧ G k = Gauge.map WB.of g.u⁻¹ := by
  obtain ⟨J, G, g, lines, seams, small, hg, one⟩ := gather h rt k
  obtain ⟨u, sm, aux⟩ := gather_aux h pos
  refine ⟨rows WB.of G, a.jibs WB.of u, rows MF.of J, ?_, ⟨?_, ?_⟩, ?_, ?_, ?_, g, hg,
    by rw [rows, one]⟩
  · intro r
    rw [spent, inwind_of a (z := z), oak_field]
    apply eq_mul_inv_of_mul_eq
    rw [rows, rows, inc_of, ← map_mul, ← map_mul, ← map_mul, seams]
  · intro r v on
    have e := (lines r).lists v on
    rw [Lists] at e
    rw [← e, Coset.toMer_mk, map_mul, oak_field]
  · intro i
    rw [aux, Coset.toMer_mk, map_mul, ← inc_of (l := l), Step.map_upper]
  · intro r
    have t := Gauge.beat_of_congr (lines r).small.symm
    rw [map_one] at t
    exact t
  · intro r
    have t := mer_beat l (small r).symm
    rw [map_one] at t
    exact t
  · exact fun i j => (Tags.mem_integralDepth_iff_mer _).mp (sm i j)

lemma board {x : a.String z} (h : a.Box x b.pre (b.aux (b.now 0))) :
    ∃ g, a.Stowed b 0 g x := by
  obtain ⟨G, u, J, spin, pairs, lines, small, sm, g, hg, one⟩ :=
    a.onboard h b.pre_tide (b.aux_pos _) b.k
  refine ⟨g, G, u, ⟨J, spin, ?_, pairs⟩, ?_, sm⟩
  · exact fun r => (a.pilot_small b g hg r).trans ((lines r).mono (b.slip_report ..))
  · intro r
    by_cases eq : r = b.k
    · rw [eq, one]; exact cuff_small b g hg
    · rw [cuff, ite_eq_right eq, b.init_other eq]
      exact small r

/-! ## Debarkation -/

open Tori Classical

/-- Gauge by which nominal coordinates translate the center. -/
def flag {k : l.Tack} (g : Dial k) (r : l.Tack) : Gauge S.n Unit (WR p) :=
  if k.quay = r.quay then
    ballast pu (a.seat k) *
      lift (Gauge.map (Witt.frob ^ (k.hops r : ℤ)).toRingHom g.u)⁻¹ *
      (ballast pu (a.seat k))⁻¹
  else 1

lemma flag_mer {k} (g : Dial k) (r) :
    Gauge.map MF.of (a.flag g r) = a.pilot Sea k (wake g) r := by
  rw [flag, pilot]; split
  · rw [map_mul, map_mul, map_inv (Gauge.map MF.of) (ballast _ _), spar_field,
      wake, inc_of, map_inv (gust Sea _), map_inv (Gauge.map (algebraMap _ _)),
      map_inv (Gauge.map _), gust, Gauge.merF_of]
    have c (i : ℤ) :
        Gauge.intF (.refl _) i (lift g.u) =
        lift (Gauge.map (Witt.frob ^ i).toRingHom g.u) := by
      ext; exact Frame.frob_zpow_algebraMap ..
    rw [c]
  · exact map_one _

variable {a b}

lemma beat_yard {d} {u : a.Jibs l.field.osc.WB} (pos : 0 < d)
    (small : ∀ i j, ‖u i j‖ ≤ Real.exp (-d)) (i) :
    Gauge.Beat 1 (a.yard Sea u i) d := by
  apply Gauge.beat_of_matrix pos Gauge.Pole.one
  rw [add_zero, yard, Step.matrix_upper, map_one]
  rw [sub_add_cancel_left]
  intro e k m
  simp only [Pi.neg_apply, Matrix.neg_apply, norm_neg, Step.off, Matrix.of_apply]
  split
  · exact small _ _
  · simpa using (Real.exp_pos (-d)).le

lemma Stowed.land {g : Dial b.k} {x : a.String z}
    (h : a.Stowed b b.k.taps g x) (clear : Clear z (S.swing * b.d)) :
    (∀ (r : l.Tack) (v : a.profile.Vertex), a.On r v →
      Coset.Close (dep p (b.goal r))
        (Coset.mk _ (a.flag g r * ballast pu (a.spot v r.e)))
        (Coset.portion r.e (x.lat v))) ∧
    (∀ i, Coset.Close (dep p (b.aux (tick b.more)))
      (Coset.mk _ (a.spare z i)) (x.aux i)) := by
  obtain ⟨G, u, ⟨J, spin, near, pair⟩, seams, small⟩ := h
  constructor
  case right =>
    intro i
    rw [← b.end_tick]
    refine Coset.beat_close (Coset.toMer_mk _).symm (pair.aux i).symm ?_
    simpa using ((beat_yard (b.aux_pos _) small i).map
      MF.ofWB (fun _ => (MF.norm_ofWB _).le)).mul_right (Gauge.map MF.of (a.spare z i))
  let U := a.pilot Sea b.k (wake g)
  let c := wake_cape g
  have cross (r)
      (prev : (inwind Sea U r).Beat (inwind Sea J r) (b.goal r)) :
      (U r).Beat (J r) (b.goal r) := by
    rw [spin r]
    refine c.across _ _ _ (b.goal_tide.pos r).le ?_ ?_ prev
    · simpa using clear.mono (b.report_le b.more r)
    · simpa using (seams r).mono (b.goal_reserve r)
  have plus (e) :
      (U ⟨e, true⟩).Beat (J ⟨e, true⟩) (b.goal ⟨e, true⟩) := by
    refine cross _ ((gust_beat Sea _ (near _)).mono ?_)
    simpa only [Tack.twist, ite_true, pow_one] using
      (b.report_le b.more _).trans b.swing_twist
  have through (r) : (U r).Beat (J r) (b.goal r) := by
    rcases r with ⟨e, _|_⟩
    · exact cross _ ((gust_beat Sea _ (plus e)).mono (b.goal_tide.drift _))
    · exact plus e
  intro r v on
  refine Coset.beat_close (Coset.toMer_mk _).symm (pair.lines r v on).symm ?_
  rw [map_mul, flag_mer, ← spar_field (l := l)]
  have cost : (U r).Clean 0 := by simpa using c.line a (k := b.k) r
  exact (through r).mul (a.plank0_beat z Sea clear r v) cost.pole (b.goal_tide.pos r).le
    (by simpa using b.report_le b.more r)

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
