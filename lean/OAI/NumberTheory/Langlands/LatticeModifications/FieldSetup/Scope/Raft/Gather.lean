module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Heel

/-!
# Gathering strips
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Tori Escape Bands Tags.String
open Rig (K₀ WI WR iDep dep)
open Gauge (Congr)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {a : l.Raft}

local notation "R" => Gauge S.n Unit (WR p)
local notation "A" => Gauge S.n Unit (WI p)
local notation "inc" => Gauge.map (algebraMap (WI p) (WR p))

section grab
variable {r : l.Tack} {z : S.Timbre p} {x : a.String z}
  {t : l.Tack → ℝ} {s d : ℝ} {J J' J'' : Gauge S.n Unit (WR p)}

def Lists (x : a.String z) (r : l.Tack) (J : R) (v : a.profile.Vertex) : Prop :=
  Coset.mk _ (J * a.beam z r v) = Coset.portion r.e (x.lat v)

/-- Changing line by a small strip at vertex v. -/
def Yaw (a : l.Raft) (z : S.Timbre p) (r : l.Tack) (d : ℝ) (v : a.profile.Vertex)
    (J J' : R) : Prop :=
  ∃ u : (std S.n r.i).Strip Unit (WI p), u.Small (iDep p d) ∧
    J' * a.beam z r v = J * a.beam z r v * inc u.u

namespace Yaw

variable {v : a.profile.Vertex}

lemma refl : a.Yaw z r d v J J :=
  ⟨0, fun _ _ => Ideal.zero_mem _, by rw [Strip.u_zero, map_one, mul_one]⟩

lemma trans (h : a.Yaw z r d v J J') (k : a.Yaw z r d v J' J'') :
    a.Yaw z r d v J J'' := by
  obtain ⟨u, p, e⟩ := h
  obtain ⟨u', p', e'⟩ := k
  exact ⟨_, p.combine p', by rw [Strip.u_combine, map_mul, e', e, mul_assoc]⟩

lemma lists (h : a.Yaw z r d v J J') (hx : Lists x r J v) : Lists x r J' v := by
  obtain ⟨_, _, e⟩ := h
  rw [Lists, e, Coset.mk_mul_map]; exact hx

lemma congr (h : a.Yaw z r d v J J') : Congr (dep p d) J J' := by
  obtain ⟨u, m, e⟩ := h
  have k : Congr (dep p d) (inc u.u) 1 := by
    rw [← map_one inc, Gauge.congr_map, Tags.comap_depth]
    exact (Strip.small_iff ..).mp m
  have he := congrArg (Gauge.map (Ideal.Quotient.mk (dep p d))) e
  unfold Congr at k
  rw [map_mul, map_mul, k, map_one, mul_one, map_mul] at he
  exact (mul_right_cancel he).symm

end Yaw

private lemma beam_shift {i} (lane : a.lane r.e i = r.i)
    (eq : (a.step i).factor = r.e) :
    a.beam z r i.succ = a.beam z r i.castSucc *
      (a.step i).singleFactor.chord r.i ((a.tags z).z (.inl i)) := by
  rw [a.beam_succ, chord, ← eq, Step.portion_chord, bank, eq, lane]

private lemma beam_else {i} (ne : (a.step i).factor ≠ r.e) :
    a.beam z r i.succ = a.beam z r i.castSucc := by
  rw [a.beam_succ, chord, Step.portion_chord_off _ _ _ ne.symm, mul_one]

lemma Yaw.back {i} (lane : a.lane r.e i = r.i)
    (h : a.Yaw z r d i.succ J J') : a.Yaw z r d i.castSucc J J' := by
  obtain ⟨u, m, e⟩ := h
  by_cases eq : (a.step i).factor = r.e
  · refine ⟨_, (a.step i).singleFactor.small_reel r.i ((a.tags z).tag (.inl i)) m, ?_⟩
    rw [beam_shift lane eq, ← mul_assoc, ← mul_assoc, mul_assoc (J * _),
      (a.step i).singleFactor.chord_mul _ (a.rank i) _ ((a.tags z).z_val _).symm,
      ← mul_assoc] at e
    exact mul_right_cancel e
  · rw [beam_else eq] at e
    exact ⟨_, m, e⟩

private lemma slip (h : a.Box x t s) (pos : 0 < t r) {i}
    (lane : a.lane r.e i = r.i)
    (sm : Congr (dep p (t r)) J 1) (hit : Lists x r J i.castSucc) :
    ∃ J', a.Yaw z r (t r) i.castSucc J J' ∧ Lists x r J' i.succ := by
  have step : (a.step i).Modifies ((a.tags z).z (.inl i))
      (x.lat i.castSucc) (x.lat i.succ) := x.leg i
  by_cases eq : (a.step i).factor = r.e
  swap
  · exact ⟨_, .refl, by
      rw [Lists, beam_else eq, ← step.portion_off (Ne.symm eq)]
      exact hit⟩
  have hm := step.portion
  rw [eq, ← hit] at hm
  have near : Coset.Close (dep p (t r)) (Coset.mk _ (J * a.beam z r i.succ))
      (Coset.portion r.e (x.lat i.succ)) := by
    refine (Coset.close_mk_of_congr ?_).trans (h.block r _ (a.on_succ lane))
    simpa only [one_mul] using sm.mul (.refl _ (a.beam z r i.succ))
  rw [beam_shift lane eq, ← mul_assoc] at near
  obtain ⟨u, m, e⟩ := Step.lift_strip (s := (a.step i).singleFactor) (a.rank i)
    ((a.tags z).z_val _).symm ((a.boxOK z).jac pos) _ hm near
  rw [Tags.comap_depth] at m
  exact ⟨_ * (a.beam z r i.castSucc)⁻¹,
    ⟨_, m, inv_mul_cancel_right _ _⟩, by
    rw [Lists, beam_shift lane eq, ← mul_assoc, inv_mul_cancel_right, e]⟩

private lemma grab (h : a.Box x t s) (pos : 0 < t r) {v} (hv : a.On r v)
    (sm : Congr (dep p (t r)) J 1) (hit : Lists x r J v) :
    ∃ J', a.Yaw z r (t r) v J J' ∧ ∀ w, v ≤ w → a.On r w → Lists x r J' w := by
  induction v using Fin.reverseInduction generalizing J with
  | last =>
    exact ⟨_, .refl, fun w le _ => le.antisymm (Fin.le_last _) ▸ hit⟩
  | cast i ih =>
    rcases hv.2.eq_or_lt with eq|lt
    · exact ⟨_, .refl, fun w le hw => le.antisymm (eq ▸ hw.2) ▸ hit⟩
    have lane := (a.lane_iff r i).mpr ⟨hv.1, lt⟩
    obtain ⟨J₁, q, e⟩ := slip h pos lane sm hit
    obtain ⟨J₂, q', e'⟩ := ih (a.on_succ lane) (q.congr.symm.trans sm) e
    have k := q.trans (q'.back lane)
    refine ⟨_, k, fun w le hw => ?_⟩
    rcases le.eq_or_lt with he|he
    · exact he ▸ k.lists hit
    · exact e' w he hw

structure CloseLine (x : a.String z) (r : l.Tack) (d : ℝ) (J : R) : Prop where
  small : Congr (dep p d) J 1
  lists (v) : a.On r v → Lists x r J v

lemma gather_from (h : a.Box x t s) (pos : 0 < t r)
    (sm : Congr (dep p (t r)) J 1) (hit : Lists x r J (a.lo r)) :
    ∃ J', a.Yaw z r (t r) (a.lo r) J J' ∧ CloseLine x r (t r) J' := by
  obtain ⟨_, yaw, hx⟩ := grab h pos (a.on_lo _) sm hit
  exact ⟨_, yaw, yaw.congr.symm.trans sm, fun v hv => hx v hv.1 hv⟩

lemma gather_line (h : a.Box x t s) (pos : 0 < t r) :
    ∃ J', CloseLine x r (t r) J' := by
  obtain ⟨j, e, k⟩ := (h.block r _ (a.on_lo _)).frame
  have h0 := k.symm.mul (.refl _ (a.beam z r (a.lo r))⁻¹)
  rw [mul_inv_cancel] at h0
  obtain ⟨_, _, he⟩ := gather_from h pos h0 (by rw [Lists, inv_mul_cancel_right, e])
  exact ⟨_, he⟩

end grab

variable {z : S.Timbre p} {x : a.String z}
  {t : l.Tack → ℝ} {s : ℝ}

/-- Compatible depths. -/
structure Tide (t : l.Tack → ℝ) : Prop where
  pos (r) : 0 < t r
  drift (r) : t r ≤ (p.val:ℝ)^r.twist * t r.aft

variable (a z) in
abbrev entry := incoming (l := l) (a.tags z).frob

private lemma entry_good (rt : Tide t) (J : l.Tack → R) (r)
    (h : CloseLine x r.aft (t r.aft) (J r.aft)) :
    Congr (dep p (t r)) (a.entry z J r) 1 ∧ Lists x r (a.entry z J r) (a.lo r) := by
  constructor
  · refine Congr.mono ?_ (Tags.depth_antitone (rt.drift r))
    rcases r with ⟨_, _|_⟩
    · simpa [Tack.twist, entry, incoming, breech] using h.small
    · simpa [Tack.twist, entry, incoming, breech] using h.small.map _ ((a.boxOK z).fw (rt.pos _))
  · have k := h.lists _ (a.on_hi _)
    rcases r with ⟨e, _|_⟩
    · exact k
    · dsimp [Lists, lo, hi, entry, incoming, breech, Tack.aft, beam] at k ⊢
      rw [x.start, Tags.twist, Coset.portion_shiftMap, a.plank_zero, Gauge.portion_shiftMap]
      rw [show (a.tags z).perm = l.perm from rfl]
      rw [← k, Coset.map_mk, map_mul]

private lemma yaw_all (h : a.Box x t s) (rt : Tide t) (k : l.Tack) :
    ∃ J : l.Tack → R,
      (∀ r, CloseLine x r (t r) (J r)) ∧
        a.Yaw z k (t k) (a.lo k) (a.entry z J k) (J k) := by
  classical
  choose J hJ using fun r => gather_line h (rt.pos r)
  obtain ⟨sm, hx⟩ := entry_good rt J k (hJ _)
  obtain ⟨j, yw, on⟩ := gather_from h (rt.pos k) sm hx
  refine ⟨Function.update J k j, ?_, ?_⟩
  · intro r
    by_cases hr : r = k
    · simpa [hr]
    · simpa [hr] using hJ r
  · simpa [entry, incoming, k.aft_ne]

private lemma seam_small (r : l.Tack) (G : A) (j j' : R) (d)
    (sm : Congr (dep p d) j j')
    (eq : j * a.beam z r (a.lo r) = j' * a.beam z r (a.lo r) * inc G) :
    Congr (iDep p d) G 1 := by
  rw [iDep, ← Tags.comap_depth, ← Gauge.congr_map, map_one]
  have h := sm.mul (.refl _ (a.beam z r (a.lo r)))
  rw [eq, Gauge.Congr, map_mul] at h
  rw [Gauge.Congr, map_one]
  exact mul_left_cancel (h.trans (mul_one _).symm)

/-- Main gathering. Any matching near string has a seam solution: on
each tack `r`, all lattices in that block come from the root frames
`C v = a.beam z r v` by a single multiplier `J r` on the left. The
seam equation specifies the transition with one gauge at the block start.
For the chosen focusing tack `k`, get the gauge strictly strip. -/
lemma gather (h : a.Box x t s) (rt : Tide t) (k : l.Tack) :
    ∃ (J : l.Tack → R) (G : l.Tack → A) (u : (std S.n k.i).Strip Unit (WI p)),
      (∀ r, CloseLine x r (t r) (J r)) ∧
      (∀ r, J r * a.beam z r (a.lo r) =
        a.entry z J r * a.beam z r (a.lo r) * inc (G r)) ∧
      (∀ r, Congr (iDep p (t r)) (G r) 1) ∧
      u.Small (iDep p (t k)) ∧ G k = u.u⁻¹ := by
  obtain ⟨J, on, u, sm, eq⟩ := yaw_all h rt k
  have ex (r) : ∃ g : A,
      J r * a.beam z r (a.lo r) = a.entry z J r * a.beam z r (a.lo r) * inc g ∧
      (r = k → g = u.u) := by
    by_cases hr : r = k
    · exact ⟨u.u, hr ▸ eq, fun _ => rfl⟩
    have front := (entry_good rt J r (on _)).2
    have last := (on r).lists _ (a.on_lo r)
    unfold Lists at front last
    obtain ⟨g, e⟩ := Coset.mk_eq_mk.mp (front.trans last.symm)
    exact ⟨g, e.symm, fun h => (hr h).elim⟩
  choose G e he using ex
  refine ⟨J, G, u.negated, on, e, fun r => ?_, sm.negated,
    by rw [Strip.u_negated, inv_inv, he k rfl]⟩
  exact seam_small _ _ _ _ _
    ((on r).small.trans (entry_good rt J r (on _)).1.symm) (e r)

lemma gather_aux (h : a.Box x t s) (hs : 0 < s) :
    ∃ u : a.Jibs (WI p), (∀ i j, u i j ∈ iDep p s) ∧
      ∀ i, x.aux i = Coset.mk _
        (inc ((a.profile.step (.inr i)).upper (u i)) * a.spare z i) := by
  choose u sm eq using fun i => Step.lift_upper
    ((a.tags z).z_val _).symm ((a.boxOK z).jac hs) (x.auxMod i)
    (by rw [one_mul]; exact h.aux i)
  exact ⟨u, by simpa only [Tags.comap_depth] using sm, by intro i; rw [← eq i, one_mul]⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
