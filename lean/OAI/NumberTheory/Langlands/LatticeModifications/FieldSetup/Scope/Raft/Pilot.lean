module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft.Draft
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Tick

/-!
# Nominal spinning frames and the signal estimate

A gauge g for a single absolute factor generates an exact spin expression
in the residual diagonal model. Propagate g by Frobenius along the orbit,
leaving a discrepancy only on return after a full lap. Perturb the seams
near these nominal seams and replace the residual frames by true root frames.

The estimate here uses the exterior potential L, point-specific for a curve.
A seam perturbation needs its smallness to pay for the conjugation by an
incoming frame. The cost, like the size of this frame, grows proportionally
to L times a p-power `press`; different tacks can have very different costs.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft

open Wall Gale _root_.OAI.NumberTheory.Langlands.Witt Escape
open Rig (WI WR dep iDep Band voice)

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} (a : l.Raft) (z : S.Timbre p) (Q : Osc l.field)

open scoped AtSea

variable (k : l.Tack)
open Classical Tori

/-- Generate from g; reset discrepancy at k. -/
def pilot (g : Gauge S.n Unit Q.WB) (r : l.Tack) :=
  if k.quay = r.quay then
    spar Q (a.seat k) * gust Q (k.hops r) (inc Q g)⁻¹ * (spar Q (a.seat k))⁻¹
  else 1

def cuff (g : Gauge S.n Unit Q.WB) (r : l.Tack) :=
  if r = k then swirl Q (l.lap k.e) g * g⁻¹ else 1

lemma pilot_map {Q' : Osc l.field} (f : Q.Hom Q') (g r) :
    Gauge.map f.mf (a.pilot Q k g r) = a.pilot Q' k (Gauge.map f.wb g) r := by
  simp only [pilot]; split
  · simp only [map_mul, map_inv, spar_map, gust_map, inc_map]
  · exact map_one _

lemma cuff_map {Q' : Osc l.field} (f : Q.Hom Q') (g r) :
    Gauge.map f.wb (cuff Q k g r) = cuff Q' k (Gauge.map f.wb g) r := by
  simp only [cuff]; split <;> simp [swirl_map]

lemma pilot_seam (g r) :
    inwind Q (a.pilot Q k g) r * spar Q (a.seat r) * inc Q (cuff Q k g r) =
      a.pilot Q k g r * spar Q (a.seat r) := by
  have qa : r.aft.quay = r.quay := r.aft_above
  unfold inwind pilot
  rw [qa]
  split
  · rename_i q
    rw [map_mul, map_mul, map_inv _ (spar Q _), gust_spar, ← gust_add,
      add_comm r.twist, cuff]
    split
    · subst r
      rw [k.hops_lap, k.hops_self, gust_zero, map_mul, map_inv, ← gust_inc, map_inv (inc Q)]
      group
    · rw [Tack.hops_add q (by assumption), map_one, mul_one]
  · rename_i q
    rw [cuff, ite_eq_right (fun e => q (by rw [e])), map_one, map_one, mul_one]

/-- Dial's pole estimate, using L = twice exterior height. -/
structure Cape (g : Gauge S.n Unit Q.WB) (L : ℝ) : Prop where
  pos : 0 ≤ L
  coat : g.Clean L

variable {Q k} {g : Gauge S.n Unit Q.WB} {L : ℝ}

namespace Cape

variable (h : Cape Q g L)
include h

lemma clean (r) : (a.pilot Q k g r).Clean (k.amp r * L) := by
  rw [pilot]; split
  · simpa [Tack.amp] using ((spar_clean Q (a.seat k)).mul
      (gust_clean Q (k.hops r) (inc_clean h.coat).inv)).mul
        (spar_clean Q (a.seat k)).inv
  · exact Gauge.Pole.one.clean.mono (mul_nonneg (zero_le_one.trans (k.amp_one r)) h.pos)

lemma line (r) : (a.pilot Q k g r).Clean (k.press r * L) :=
  (h.clean a r).mono (mul_le_mul_of_nonneg_right (k.amp_press r) h.pos)

lemma entry (r) : (inwind Q (a.pilot Q k g) r).Clean (k.press r * L) := by
  by_cases q : k.quay = r.quay
  · rw [← k.amp_twist _ q, mul_comm (k.amp ..), mul_assoc]
    exact gust_clean Q _ (h.clean a _)
  rw [inwind, pilot, ite_eq_right (fun e => q (e.trans r.aft_above)), map_one]
  exact Gauge.Pole.one.clean.mono (mul_nonneg (by simp) h.pos)

/-- The nominal error estimate across one seam. -/
lemma across {G : Rows l Q.WB} {J : Rows l Q.MF} (r)
    {d} (hd : 0 ≤ d) (clear : Clear z (d + 2 * (k.press r * L)))
    (small : (cuff Q k g r).Beat (G r) (d + 2 * (k.press r * L)))
    (near : (inwind Q (a.pilot Q k g) r).Beat (inwind Q J r) d) :
    (a.pilot Q k g r).Beat (a.spun z Q G J r) d := by
  have z0 := (h.entry a (k := k) r).pole
  have h1 := near.mul (a.plank0_beat z Q clear r (a.lo r)) z0 hd le_rfl
  have z1 := z0.mul (spar_clean Q (a.seat r)).pole
  rw [add_zero] at z1
  have h2 := h1.mul (small.map MF.ofWB (fun _ => (MF.norm_ofWB _).le)) z1 hd le_rfl
  have tgt := a.pilot_seam Q k g r
  rw [spent, ← mul_inv_cancel_right (a.pilot Q k g r) (spar Q (a.seat r))]
  refine Gauge.Beat.mul ?_ (a.plank0_beat_inv z Q clear r (a.lo r)) ?_ hd le_rfl
  · rw [← tgt]
    exact h2
  · simpa only [add_zero] using ((h.line a (k := k) r).mul (spar_clean Q (a.seat r))).pole

lemma cuff_clean (r) : (cuff Q k g r).Clean (2 * (k.fieldSize * L)) := by
  have lp := h.pos
  have t := k.size_two
  rw [cuff]; split
  · have sw : (swirl Q (l.lap k.e) g).Clean (k.fieldSize * L) := by
      rw [← Gauge.clean_ofWB_iff]
      change (inc Q (swirl Q _ g)).Clean _
      rw [← gust_inc, Tack.fieldSize]
      push_cast
      exact gust_clean Q _ (inc_clean h.coat)
    refine (sw.mul h.coat.inv).mono ?_
    linarith [mul_le_mul_of_nonneg_right t lp]
  · exact Gauge.Pole.one.clean.mono (by positivity)

end Cape

def keel (a : l.Raft) (k : l.Tack) : Cochar S.n S.Emb :=
  fun e => if k.quay = l.above e then a.seat k else 0

abbrev port := a.spot (Fin.last _)

private lemma portion_crown (Q : Osc l.field) (d : Cochar S.n S.Emb) (e) :
    Gauge.portion e (Palm.crown Q d) = spar Q (d e) := rfl

def Near (a : l.Raft) (Q : Osc l.field) (k : l.Tack)
    (g : Gauge S.n Unit Q.WB) (J : Rows l Q.MF) (s : ℝ) : Prop :=
  ∀ r, (a.pilot Q k g r).Beat (J r) s

lemma Near.map {J s} (near : a.Near Q k g J s)
    {Q' : Osc l.field} (f : Q.Hom Q') :
    a.Near Q' k (Gauge.map f.wb g) (rows f.mf J) s := by
  intro r; rw [← pilot_map]; exact (near r).map _ f.mf_bound

lemma Cape.mastEnd (h : Cape Q g L) {J s} (hs : 0 < s)
    (clear : Clear z (s + 2*(k.fieldSize * L))) (near : a.Near Q k g J s) :
    Palm.Grip Q (a.keel k) a.port (a.stern z Q J) := by
  refine ⟨Gauge.gatherParts (fun e => if k.quay = l.above e then
    (swirl Q (k.hops ⟨e, false⟩) g)⁻¹ else 1), s, hs, ?_⟩
  rw [Gauge.beat_portions]; intro e
  rw [map_mul, map_mul, Gauge.portion_map, Gauge.portion_gather,
    portion_stern, portion_crown, portion_crown]
  let r : l.Tack := ⟨e, false⟩
  have line := (h.line a (k := k) r).mono (mul_le_mul_of_nonneg_right (k.press_le _) h.pos)
  have hit := (near r).mul (a.plank0_beat z Q clear r (Fin.last _)) line.pole hs.le le_rfl
  refine (congrArg (fun x => Gauge.Beat x _ _) ?_).mpr hit
  change _ = a.pilot Q k g r * spar Q (a.port e)
  unfold spar
  rw [Pi.sub_apply, ballast_sub, ← mul_assoc, pilot]
  congr 1
  change spar Q (a.keel k e) *
    inc Q (if k.quay = r.quay then _ else _) * _ = _
  split
  · rename_i q
    have b : a.keel k e = a.seat k := ite_eq_left q
    rw [map_inv, ← gust_inc, map_inv, b]
  · rw [map_one, mul_one]
    exact mul_inv_cancel _

/-- For reception we can request the following on each fiber. Only
the minimum depth s is needed around the arc; we raise the per-tack
depth separately at the very end. -/
structure Sound (a : l.Raft) (z : S.Timbre p) (Q : Osc l.field) (k : l.Tack)
    (g : Gauge S.n Unit Q.WB) (G : Rows l Q.WB) (u : a.Jibs Q.WB)
    (s L : ℝ) : Prop extends Cape Q g L where
  clear : Clear z (s + 2*(k.fieldSize * L))
  small (r) : (cuff Q k g r).Beat (G r) (s + 2*(k.press r * L))
  aux (i) : (a.yard Q u i).Clean (4 * (k.fieldSize * L))

namespace Sound

variable {a z} {G : Rows l Q.WB} {u : a.Jibs Q.WB} {s : ℝ}

lemma signal (h : a.Sound z Q k g G u s L) (hs : 0 < s) :
    a.Near Q k g (a.spun z Q G (a.pilot Q k g)) s := by
  intro r
  refine h.toCape.across _ _ r hs.le (h.clear.mono ?_) (h.small _) (Gauge.Beat.refl ..)
  gcongr
  · exact h.pos
  · exact_mod_cast k.press_le r

lemma trim (h : a.Sound z Q k g G u s L) {J} (near : a.Near Q k g J s)
    {b} (le : 4 * (k.fieldSize * L) ≤ b) :
    a.Trim Q G u J b := by
  have pos := mul_nonneg k.size_pos.le h.pos
  refine ⟨by linarith, ?_, ?_, fun i => (h.aux _).mono le⟩
  · intro r
    refine ((near r).clean (h.toCape.line ..)).mono ?_
    linarith only [le, pos, mul_le_mul_of_nonneg_right (k.press_le r) h.pos]
  · intro r
    exact ((h.small r).clean (h.toCape.cuff_clean _)).mono (by linarith)

end Sound
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Raft
