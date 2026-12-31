module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster.Season
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Warm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Dye.Swatch

/-!
# Charged timbre of the heard germ

The WK receipt on a palette cap factors through charge.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
open AG Space Mint Filter Set Setting Plaques

section law
variable {k : Type} [Field k] [ChowBM k] [Biv (Space k)] [ChowCharge k]

variable (k) in
class Piezo : Prop where
  pull_charge {X Y : Node k} (g : X.Map Y) (w : Y.K) :
    g.pull (EO.charge w) = EO.charge (g.kPull w)

lemma piezo [BMLaws (Space k)] [CycleAPI k] [ChargeAPI k] [WK.StackAPI k] : Piezo k where
  pull_charge _ _ := EO.pullLE_charge (Node.support _) (Node.support _) _ _ _

end law

variable {R : Roster} {S : Shape R} {N : Ordnance S}
variable {a : ℕ} {α : Type} {i : R.I} {q t : Year N a}

class Lit (N : Ordnance S) : Prop where
  body : N.Body
  pose : N.D.Portrait

namespace Year

open Topology.Langlands

lemma co [R.Valid] (q : Year N a) : IsCO q.lock := R.isCO_keystone _

lemma lock_le (le : q ≤ t) : t.lock ≤ q.lock :=
  fun _ hu i hi => J.congruence_anti le.1 (hu i hi)

lemma child [R.Valid] [Lit N] (le : q ≤ t) {x : N.D.Dye α} (m : q.Accept x) :
    ∃ y, t.Accept y ∧ y.Reads 1 0 some x q.lock :=
  Dye.Ok.child m q.co (lock_le le)
    (Lit.pose (N:=N) _ t.co _ q.co.isCompact
      (fun _ p _ => R.pitch_compact_coord q.co.isCompact p _))

variable [ReelBase R]

abbrev step (le : q ≤ t) (i : R.I) (α : Type) [Finite α] : (t.node i α).Map (q.node i α) :=
  q.yes.step t.yes le i α

lemma strict (le : q ≤ t) (i : R.I) (α : Type) [Finite α] :
    (step le i α).Strict := q.yes.step_strict t.yes le i α

open Stars

lemma step_trans {r : Year N a} (h : q ≤ r) (k : r ≤ t) (i : R.I) (α : Type) [Finite α] :
    (step k i α).trans (step h i α) = step (h.trans k) i α := by
  let u := r.yes.down t.yes k i α
  let v := q.yes.down r.yes h i α
  let w := q.yes.down t.yes (h.trans k) i α
  let b (y : Year N a) := band y.yes i α
  have m := Seat.trans (b t) (b r) (b q) u v (step k i α).sub (step h i α).sub
    ((step k i α).trans (step h i α)).sub
  refine m.symm.trans ?_
  change (b t).map _ (u.trans v) _ = (b t).map _ w _
  have e : u.trans v = w := q.yes.down_trans r.yes h i α t.yes k
  simp only [e]

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [EAPI R.k]

structure Sings {X Y : Node R.k} (u : X.Map Y) : Prop where
  parts (z : Y.E) : EO.FiniteParts (u.pull z)
  lift (z : Y.E) : ∃ w, EO.charge w = u.pull z
  ker (w : Y.K) (h : EO.charge w = 0) : u.kPull w = 0

omit [ReelBase R] in
lemma Sings.of_cal {X Y : Node R.k} {u : X.Map Y} (e : u.Strict)
    (c : EO.Calibrates u.map e) : Sings u where
  parts z := by rw [e.pull_eq]; exact c.finiteParts z
  lift z := by rw [e.pull_eq]; exact c.lift z
  ker := c.kernel

variable [Piezo R.k]

omit [ReelBase R] in
lemma Sings.trans {X Y Z : Node R.k} {u : X.Map Y} (s : Sings u) (v : Y.Map Z) :
    Sings (u.trans v) where
  parts z := by rw [Node.Map.pull_trans]; exact s.parts _
  lift z := by rw [Node.Map.pull_trans]; exact s.lift _
  ker w h := by
    have e : EO.charge (v.kPull w) = 0 := by rw [← Piezo.pull_charge,h,map_zero]
    exact (WK.pullG_trans u.map v.map u.sub v.sub (u.trans v).sub w).trans (s.ker _ e)

variable [Subsingleton R.I] [CrownAPI S] [ReelWarm R]

/-- Calibrating in one step, even before the bright range. -/
lemma tunes (q : Year N a) (i : R.I) (α : Type) [Finite α] :
    ∀ᶠ t in atTop, ∃ e : q ≤ t, Sings (step e i α) := by
  obtain ⟨l,bl,hi⟩ := (S.eventually_bright.and (eventually_ge_atTop N.floor)).exists
  obtain ⟨x,hx⟩ := Years.exists_ge (S:=S) (a:=a) (l:=l) q.val
  obtain ⟨y,h⟩ := eventually_atTop.mp (ReelWarm.shape i a bl α x)
  filter_upwards [Years.eventually_ge y.val] with t e
  let z : Years S a l := ⟨_,t.yes,y.property.2.trans e.3⟩
  obtain ⟨k,c⟩ := h z e
  let r : Year N a := ⟨_, x.property.1, hi.trans x.property.2⟩
  have u : q ≤ r := hx
  have v : r ≤ t := k
  refine ⟨u.trans v,?_⟩
  rw [← step_trans u v]
  exact (Sings.of_cal (strict v i α) c).trans _

variable [R.Valid] [Lamp.GlowAPI R] [ScanAPI R] [Lit N] [Finite α]

lemma hear_silent {x : N.D.Dye α} (m : q.Accept x) (w : (q.node i α).K)
    (h : EO.charge w = 0) : q.hear i x w = 0 := by
  obtain ⟨t,e,s⟩ := (q.tunes i α).exists
  obtain ⟨y,my,r⟩ := child e m
  exact (hear_step Lit.body e m my r w).trans (by
    change t.hear i y ((step e i α).kPull w) = 0
    rw [s.ker w h,map_zero])

lemma hear_congr {x : N.D.Dye α} (m : q.Accept x) {v w : (q.node i α).K}
    (h : EO.charge v = EO.charge w) :
    q.hear i x v = q.hear i x w :=
  sub_eq_zero.mp <| (map_sub _ _ _).symm.trans
    (hear_silent m (v-w) ((map_sub _ _ _).trans (sub_eq_zero.mpr h)))

abbrev Fine (q : Year N a) (c : Set N.D.D) := N.D.plaques.Coin q.lock (R.border a) c

variable {c d : Set N.D.D}

abbrev beat (q : Year N a) (i : R.I) (δ : ℤ) (c : Set N.D.D) :=
  q.hear i (Dye.one δ c)

variable [ReelLegend R] [ReelLegible R] (w : (q.node i Unit).K)

lemma beat_add (δ : ℤ) (h : q.Fine c) (k : q.Fine d) (u : q.Fine (c ∪ d))
    (dis : Disjoint c d) :
    q.beat i δ (c ∪ d) w = q.beat i δ c w + q.beat i δ d w := by
  obtain ⟨x,m,s,r,l⟩ := Dye.fork δ dis h k u
  have go e (me : q.Fine e) g (r : x.Reads 1 0 g (Dye.one δ e) q.lock) :
      q.beat i δ e w = q.hear i x ((q.yes.recolor i g).kPull w) :=
    hear_pull Lit.body m _ (fold_reads (Dye.ok_one _ me) m g r) (q.yes.fold_band i g) w
  rw [go _ u _ s, go _ h _ r, go _ k _ l, ← map_add]
  apply hear_congr m
  rw [map_add,← Piezo.pull_charge,← Piezo.pull_charge,← Piezo.pull_charge]
  exact q.yes.recolor_mix i (c := Dye.all) (d := Dye.side false) (e := Dye.side true)
    rfl rfl rfl rfl _

lemma beat_empty (δ : ℤ) : q.beat i δ ∅ w = 0 := by
  have e : q.Fine ∅ := coin_empty ..
  have h := beat_add w δ e e (by simpa) disjoint_bot_left
  rw [union_empty] at h
  exact left_eq_add.mp h

lemma beat_blank (δ : ℤ) (m : q.Fine c) (d : δ ∉ R.band a) :
    q.beat i δ c w = 0 := by
  have x : q.Accept (Dye.one δ c) := Dye.ok_one _ m
  have y : q.Accept (Dye.one δ ∅) := Dye.ok_one _ (coin_empty ..)
  rw [beat, hear_eq_scan Lit.body x
    (Lamp.GlowAPI.blank q.yes i x.clear y.clear d d)]
  exact beat_empty ..

end Year
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Aster
