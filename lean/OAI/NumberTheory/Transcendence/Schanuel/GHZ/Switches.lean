module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Pairs
public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.MeanAgreement
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellGenerator

/-!
# ShiftedLattice prices via switches

We realize a join of two generator representatives by any controlled-cost
assembly of that switch. This applies to the scored bins in every model,
identifying the call price with the limiting heat price.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Matrix ShiftedLattice

structure Console {X : Type} (t : ℝ) (g p q : Gen X) : Prop where
  inL : Routes t 0 p g
  inR : Routes t 0 q g
  out : ∃ A B, Cost t g.portLayout p.portLayout A 0 ∧ Cost t g.portLayout q.portLayout B 0 ∧
    g.mat = p.mat * A + q.mat * B

lemma console_action {X : Type} [Fintype X] [DecidableEq X]
    (g p q : Gen X) (r : PP X) {A B}
    {F : Matrix r.portLayout.port p.portLayout.port ℂ}
    {G : Matrix r.portLayout.port q.portLayout.port ℂ}
    (h : g.mat = p.mat * A + q.mat * B)
    (hp : p.pp.Action r 1 F) (hq : q.pp.Action r 1 G) :
    g.pp.Action r 1 (F * A + G * B) := by
  intro v x hx
  rw [PP.sol_pp] at hx
  subst x
  rw [h, add_mulVec, add_mulVec, mulVec_add,
    ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
  exact (hp ((PP.sol_pp ..).mpr rfl)).add (hq ((PP.sol_pp ..).mpr rfl))

variable {ι : Type}
section
variable {W : Env ι} {R : Reg ι}
  (g p q : ∀ i, Gen (R i)) {hg hp hq}
  (h : ∀ i, Console (W.t i) (g i) (p i) (q i))

include h in
lemma console_lit {r : Rep W R.bulk R}
    (hl : (Rep.song W R p hp).Lit r 1)
    (hr : (Rep.song W R q hq).Lit r 1) :
    (Rep.song W R g hg).Lit r 1 := by
  -- Same mild cost bound as addition in Presentation.Cost
  obtain ⟨a, ha, ha'⟩ := hl
  obtain ⟨b, hb, hb'⟩ := hr
  refine ⟨fun i => max (a i) (b i) +
    (2 * max (g i).portLayout.rad (r.pp i).portLayout.rad + W.t i), ?_, ?_⟩
  · simp only [add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact (ha.max hb).add (((hg.max r.rad).const_mul (by norm_num)).add W.mild_t)
  · filter_upwards [ha', hb']
    rintro i ⟨F, u, hu⟩ ⟨G, v, hv⟩
    obtain ⟨A, B, hA, hB, hmat⟩ := (h i).out
    have u' := u.mul hA
    rw [add_zero] at u'
    have v' := v.mul hB
    rw [add_zero] at v'
    exact ⟨_, u'.add v' (W.t_pos i), console_action _ _ _ _ hmat hu hv⟩

include h in
lemma console_sup [Sound] :
    (Rep.song W R g hg).lat =
      (Rep.song W R p hp).lat ⊔ (Rep.song W R q hq).lat := by
  have hz : W.Mild (fun i => (0:ℝ) / W.eps i) := by simpa using W.mild_const 0
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [← Lat.merge_one, ← Rep.merge_lat]
    exact (console_lit g p q h (Rep.lit_merge_left ..) (Rep.lit_merge_right ..)).lat_le
  · apply Rep.Lit.lat_le
    exact routes_lit (c := fun _ => 0) hz (.of_forall fun i => (h i).inL)
  · apply Rep.Lit.lat_le
    exact routes_lit (c := fun _ => 0) hz (.of_forall fun i => (h i).inR)

end

section
variable {X : Type} [Fintype X]

lemma Tile.pp_player [DecidableEq X] (p : Tile X) (t : ℝ) :
    (p.player t).pp = p.gen.pp.shift t p.pay := by
  rw [PP.shift, ← pp_push]
  exact congrArg Gen.pp (gen_ext rfl <| heq_of_eq (by
    change p.factor t • p.gen.mat = dilation t p.pay X * p.gen.mat
    rw [dilation, Matrix.smul_mul, Matrix.one_mul, Tile.factor]))

lemma Tile.pp_shift [DecidableEq X] (p : Tile X) (r t : ℝ) :
    ((p.shift r).player t).pp = (p.player t).pp.shift t r := by
  rw [PP.shift, ← pp_push]
  exact congrArg Gen.pp (gen_ext rfl <| heq_of_eq (by
    change (p.shift r).factor t • p.gen.mat =
      dilation t r X * (p.factor t • p.gen.mat)
    rw [dilation, Matrix.smul_mul, Matrix.one_mul, smul_smul, mul_comm]
    simp only [Tile.factor, Tile.shift, add_div, Real.exp_add, Complex.ofReal_mul]))

variable [Totals] [Nonempty X]

lemma vol_pp (g : Gen X) (b : VolumeData) : g.pp.vol b = g.vol b := by
  rw [PP.vol, Totals.pp, Gen.total, mul_div_cancel_left₀ _ (by positivity)]

lemma Tile.vol_player (p : Tile X) (b : VolumeData) :
    (p.player b.t).vol b = p.gen.vol b + p.pay := by
  classical
  rw [← vol_pp, p.pp_player, PP.vol, Totals.shift, Totals.pp, Gen.total,
    add_div, mul_div_cancel_left₀ _ (by positivity), mul_div_cancel_right₀ _ (by positivity)]

end

lemma vol_song [Sound] {W : Env ι} {R : Reg ι} (g : ∀ i, Gen (R i)) {hg} :
    vol (Rep.song W R g hg).lat = trim W.U (fun i => (g i).vol (W.bell i)) := by
  simp [vol_floor_lat, Rep.song, vol_pp]

variable {s : Season ι} {X : ThermalReg s.thermalScale}
variable [Sound] (m : Model s)

namespace Series
variable (p : Series s X)

@[implicit_reducible] def addPay (r : ℝ) : Series s X :=
  ⟨fun i => (p.tile i).shift r, p.rad⟩

omit [Sound] in
lemma mild_broadcast : m.W.Mild (fun j => (p.broadcast m j).portLayout.rad / m.W.eps j) :=
  m.mild_div p.rad

omit [Sound] in
lemma song : p.rep m =
    Rep.song m.W (m.post X) (p.broadcast m) (mild_broadcast m p) := rfl

lemma lat_addPay (r : ℝ) :
    (p.addPay r).lat m = shift (p.lat m) r := by
  rw [lat, lat, ← Rep.shift_lat]
  congr 1
  apply Rep.ext; intro j
  exact Tile.pp_shift ..

lemma vol_lat :
    vol (p.lat m) = trim m.W.U (fun j =>
      (p.tile (m.ix j)).gen.vol (m.W.bell j) + (p.tile (m.ix j)).pay) := by
  rw [lat, song, vol_song]
  congr 1
  exact funext fun _ => Tile.vol_player ..

lemma vol_zero (h : ∀ i, (p.tile i).Gem) : vol (p.lat m) = 0 := by
  rw [vol_lat]
  simp [(h _).vol]

end Series

namespace Board
variable {p q : Series s X} (b : Board p q) (r : ℝ)

def fee (j : m.κ) : ℝ :=
  (b.bin (m.ix j)).heat (p.tile (m.ix j)) (q.tile (m.ix j)) r (m.W.bell j)

lemma call_fee (hp : vol (p.lat m) = 0) :
    call (p.lat m) (q.lat m) r = trim m.W.U (b.fee m r) := by
  rw [call, ← gap_shift _ _ (-r), shift_shift, add_neg_cancel, shift_zero,
    gap, hp, sub_zero, sup_comm, ← q.lat_addPay]
  let g : ∀ j, Gen ((m.post X) j) := fun j =>
    (b.bin (m.ix j)).thaw (p.tile _) (q.tile _) r (m.W.t j)
  have hg : m.W.Mild (fun j => (g j).portLayout.rad / m.W.eps j) := m.mild_div b.rad
  have h : ∀ j, Console (m.W.t j) (g j)
      (p.broadcast m j) ((q.addPay (-r)).broadcast m j) := fun j =>
    let t := b.bin (m.ix j)
    { inL := ⟨_, (t.cost_inL _).transpose, Bin.thaw_mul_inL ..⟩
      inR := ⟨_, (t.cost_inR _).transpose, Bin.thaw_mul_inR ..⟩
      out := ⟨_, _, t.cost_inL _, t.cost_inR _, Bin.thaw_mat ..⟩ }
  rw [Series.lat, Series.lat, Series.song, Series.song, ← console_sup (hg := hg) g _ _ h]
  exact vol_song _

end Board

namespace Figure

lemma vol_lat (p : Figure s X) : vol (p.lat m) = 0 := p.vol_zero m p.gem

lemma lift_call (h : m.OK) (p q : Figure s X) (r : ℝ) :
    liftH (call (p.pt m) (q.pt m) r) = call (p.lat m) (q.lat m) r := by
  rw [Component.liftH_call, val_pt _ _ h, val_pt _ _ h]

lemma tends_fee (h : m.OK) (p q : Figure s X) (b : Panel p q) (r : ℝ) :
    Tendsto (b.fee m r) m.W.U (𝓝 (call (p.pt m) (q.pt m) r)) := by
  apply trim_tendsto_iff.mp
  rw [← b.call_fee m r (p.vol_lat m), ← lift_call m h]
  rfl

end Figure

/-! ### Closure -/

omit [Sound] in
lemma Series.gem_wire (a : ℝ) (i) : ((wire X a).tile i).Gem := Tile.gem_wire _

omit [Sound] in
lemma Series.gem_signed (c : ∀ i, Config (X i)) (a b : ℝ) (i) :
    ((signed c a b).tile i).Gem := Tile.gem_signed ..

lemma Model.OK.wire (hm : m.OK) (hX : X.Warm) (a : ℝ) :
    Same (origin m.W (m.post X)) ((Series.wire X a).lat m) := by
  let c : ∀ i, Config (X i) := fun i => (Config.nonempty (hX.dyadic i)).some
  rw [← Series.lat_diag m c a]
  exact hm.signed hX c a a

omit [Sound] in
theorem Frames.of_estimates [HasInterchange] [HasCellAction] : Frames where
  holds _ := {
    relabel p e := ⟨fun i => (p.gem i).rows _, fun m h => by
      rw [Series.lat_relabel]
      exact same_gate (p.safe.same m h) _⟩
    prod p q := ⟨fun i => (p.gem i).prod (q.gem i), fun m h =>
      Series.same_prod (p.safe.same m h) (q.safe.same m h)⟩
    wing p c := ⟨fun i => (p.gem i).wing _, fun m h => by
      rw [Series.lat_wing]
      exact same_gate (p.safe.same m h) _⟩
    wire hX a := ⟨Series.gem_wire _, fun m h => h.wire m hX a⟩
    signed hX c a b := ⟨Series.gem_signed c a b, fun _ h => h.signed hX c a b⟩ }
