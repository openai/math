module

public import OAI.NumberTheory.Langlands.LatticeModifications.SparkGap
public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck.Chase
public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck.Defender
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Shade.TesterBasic

import OAI.NumberTheory.Langlands.LatticeModifications.SalaryGap
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.GradeValid

/-!
# From KS to KS: organizing the comparison

A `Contest` is a fixed target KS problem (pitch, buttons, base
vertex word and yaw). The frames (lamps) and buttons we measure
it in may vary, but we're particularly interested in:

* at the target (narrow, τ zero, factor one), with defender buttons;
* on the VP frame ("paid"), with challenger buttons;
* at the narrow reduction of paid, for comparing buttons.

"Paid" is supplied by a Tour. It's a wide frame admitting
a Shade to its narrow reduction. The narrow reduction compares
passive ranks with the target; the paid frame has extra depth
and is where the main chase takes place. Each Tour has its
own such pair of frames.

Ranks (`prize`, `band`) are **modulo deep** (τ=deep boundary),
on inputs cut by award + deep. Awards are ranges of passive arrows.
This ensures `band` is itself short-window rank of a passive arrow,
over every frame. Charges of such ranks at narrow are monotone in
the buttons by Mirror. They give a lower bound at the target,
provided the narrow passive costs are lower bounds.

The defender must prove a lower bound on the sum of two consecutive
arrow ranks (`Wins`). With that, the upper bound implies
negligible KS defect. Every Tour offers a slightly softened bound
(`Earned`); these suffice by continuity.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Paycheck

open Filter PIT Supply
open scoped Ac Topology

variable {I : Type} {M : Machine I} {s : Station I} {b d : ℕ}
  {p : Lamps M} {punch : XP.Brand M} {a : ℚ}
  {g : Award M} {r : Qty → ℚ → ℝ} {D : Duplex p ℚ}
  {w x : Qty} {c y : ℚ} {A : I → Tokens} {m : I → Marker}

/-! ## Layer contest at the target -/

section

open Cube hiding gap
open Pillar Mirror

structure Contest (s : Station I) (b : ℕ) (punch : XP.Brand M) (d : ℕ)
    (a : ℚ) (g : Award M) (r : Qty → ℚ → ℝ) (D : Duplex p ℚ) extends Test s b punch d a D where
  target : Target s b punch a g r D
  x : Qty
  y : ℚ
  B : I → Tokens
  m : I → Marker
  base_live : XP.Live s.F a x y
  base : OrdMark s x B m
  fits : Fits s B m (full Y)

lemma live_step (z : XP.Live s.F a x y) (w' : XP.Live s.F a w c) (n : ℕ) :
    XP.Live s.F a (x + n • w) (y + n • c) := by
  induction n with
  | zero => simpa using z
  | succ n ih =>
    rw [succ_nsmul, succ_nsmul, ← add_assoc, ← add_assoc]
    exact ih.add w'

namespace Contest
variable (t : Contest s b punch d a g r D)

def word (v : Vtx (d + 1)) (i : I) := t.B i ∪ fill t.Y v i
def width (v : Vtx (d + 1)) := t.x + level v • t.k • t.w
def yaw (v : Vtx (d + 1)) := t.y + level v • t.k • t.c

lemma mark v : OrdMark s (t.width v) (t.word v) t.m :=
  t.base.merge t.target.joinTrim
    (t.walks.fill t.target.joinTrim (by rw [t.target.trim]; exact Buffered.empty) v) (t.fits.fill v)

lemma now v : XP.Live s.F a (t.width v) (t.yaw v) := live_step t.base_live (t.honors 0).live _

lemma more {v z j} (e : Step v z j) i :
    t.word z i = t.word v i ∪ t.Y j i := by rw [word, word, fill_after _ e, Finset.union_assoc]

lemma fit_more {v z j} (e : Step v z j) : Fits s (t.word v) t.m (t.Y j) :=
  t.fits.after_fill t.walks e.src

abbrev Field (i : I) := fun j => M.V i (t.Y j i)
abbrev Run := ∀ i, Mixer (t.Field i)

def defends : t.Run := fun i => ⟨t.E i, fun j => (t.f j).val i⟩

abbrev G (i : I) (v) := M.V i (t.word v i)
abbrev room (i : I) (R : Mixer (t.Field i)) (v) := t.G i v ⊗ₒ R.C
abbrev bolt (i : I) (R : Mixer (t.Field i)) := Fire.bolt (M.book i) (fun v => t.word v i) R

variable (p' : Lamps M) (R : t.Run)

def scene : Scene (fun i => (p' i).C) (d + 1) where
  X i v := (p' i).eval (t.room i (R i) v)
  e i := Fire.lamp (p' i).eval (t.bolt i (R i))

def wrap (P : Vtx (d + 1) → Plate p') : (t.scene p' R).Cut :=
  fun i v => (P v).wr i (t.word v i) (R i).C

def floor : (t.scene p' R).Cut :=
  fun i _ => (p' i).deep _

def ribbon : (t.scene p' R).Cut :=
  t.wrap p' R (fun v => g.plate p' (t.yaw v)) ⊔ t.floor p' R

def prize := (t.scene p' R).bill (t.ribbon p' R) (t.floor p' R)

abbrev game := t.scene p t.defends
def high (j : Bool) : t.game.Cut :=
  t.wrap p t.defends (fun v => D.cut (t.yaw v) j)

lemma round (k) : ∀ᶠ i in s.U.f, Fire.Round (t.game.e i) k := by
  have fit : ∀ᶠ i in s.U.f, ∀ v z j, Step v z j → Disjoint (t.word v i) (t.Y j i) := by
    simp only [eventually_all]
    exact fun _ _ _ e => (t.fit_more e).disj
  filter_upwards [fit, t.play] with i fit run
  intro _
  exact Fire.align_sq (p i).eval (t.bolt i (t.defends i))
    (Fire.bolt_local run _
      (fun _ _ => ⟨_, grade_valid .., le_rfl⟩)
      (fun e _ => ⟨fit _ _ _ e, (t.more e i).symm⟩))

set_option backward.isDefEq.respectTransparency.types false in
lemma agreement : ∀ᶠ i in s.U.f,
    (∀ v, t.high true i v = ⊥) ∧
    t.high false i = t.ribbon p t.defends i ∧
    t.high true i = t.floor p t.defends i := by
  filter_upwards [t.target.narrow, eventually_all.mpr (fun v => t.target.low (t.yaw v)),
    eventually_all.mpr (fun v => t.target.alike (t.now v) (t.mark v))]
    with i n z e
  have bot v : t.high true i v = ⊥ := by
    unfold high wrap Plate.wr
    exact (congrArg (fun U => (p i).wr U _) (z v _)).trans (n.good.bright.wr_bot ..)
  refine ⟨bot, funext fun v => ?_, funext fun v => ?_⟩
  · simp [high, ribbon, wrap, Plate.wr, floor, Lamp.deep, n.zero]
    exact congrArg (fun U => (p i).wr U _) (e v)
  · simp [floor, bot, Lamp.deep, n.zero]

def money : Cash s.U :=
  ⟨s.unit t.m, .of_forall (Target.unit_pos s _)⟩

lemma earns (j) : t.game.earns t.money (t.high j) := by
  intro v z e
  let ax := e.step.choose
  have st : Step v z ax := e.step.choose_spec
  have pay := t.pay t.target (t.target.live.mpr (t.now v)) ax j _ _ (t.mark v) (t.fit_more st)
  refine Tendsto.congr' ?_ pay
  have eq : t.yaw v + t.k • t.c = t.yaw z := by
    rw [yaw, yaw, e.level, add_smul, one_smul, add_assoc]
  filter_upwards [t.target.narrow] with i n
  rw [n.lag, ← t.more st, eq]
  rfl

lemma quote : t.game.quote t.money (t.high false) (t.high true)
    (fun v => r (t.width v) (t.yaw v)) := by
  intro v
  refine Tendsto.congr' ?_ (t.target.quote (t.now v) _ _ (t.mark v))
  filter_upwards [t.target.narrow, t.play] with i n run
  unfold plateQuote
  have rank : n.lit.palet.rank (t.E i) = 1 := run.one
  rw [n.lag]
  congr 1
  symm
  exact (n.lit.palet.gap_wr _ _ (t.E i)).trans (by rw [rank, mul_one]; rfl)

def Wins : Prop :=
  ∀ k, Lower t.money (t.prize p t.defends k)
    (∑ v : Layer (d + 1) k, r (t.width v) (t.yaw v))

lemma settles (win : t.Wins) (k) :
    Small s p t.m (fun i => Cube.gap _ (t.game.e i)
      (t.high false i) (t.high true i) k) := by
  refine Tendsto.congr' ?_ (Scene.defend k t.quote (t.earns false) (t.earns true)
    (t.round k) ?_)
  · filter_upwards [t.target.narrow] with i n
    rw [n.bill]
    rfl
  · intro a l
    filter_upwards [win k a l, t.agreement] with i z eq
    unfold Scene.bill
    rw [eq.2.1, eq.2.2]
    exact z

end Contest

lemma Target.toPledge_of_wins (h : Target s b punch a g r D)
    (win : ∀ t : Contest s b punch d a g r D, t.Wins) :
    XP.Pledge s b punch d a D := by
  refine h.toPledge ?_
  intro t x y l A m mark fits k
  let z : Contest s b punch d a g r D := ⟨t, h, x, y, A, m, l, mark, fits⟩
  exact z.settles (win z) k

end

/-! ## Count transferred rank by ribbons of passive columns -/

section

open Pillar Fire Mirror Cube
section
variable {B : Bench} {p : Lamp B}
variable {X Y : p.C}

lemma push_deep (f : Mor X Y) : f.push (p.deep X) ≤ p.deep Y := by
  unfold Lamp.deep
  rw [← Mor.range_seq, show p.τ.app X ≫ₐ f = f ≫ₐ p.τ.app Y from (p.τ.natural f).symm]
  exact Mor.range_seq_le ..

variable (l : p.Lit)
variable {J : Type} [Finite J]

lemma block_deep (W : J → B.N) :
    l.palet.block (X := W) (fun _ => p.deep _) = p.deep _ := by
  refine (l.palet.block_piled _).unique ?_
  exact ⟨fun _ => push_deep _, fun _ => push_deep _⟩

private lemma keeps {X Y Z T : B.N} (a : Mor X Y) (b : Mor Z T)
    (f : Mor X Z) (g : Mor Y T) (e : a ≫ₐ g = f ≫ₐ b) :
    l.palet.Leads (p.eval.map a).range g (p.eval.map b).range := by
  change (p.eval.map g).push _ ≤ _
  rw [← Mor.range_seq, ← AF.map_seq, e, AF.map_seq]
  exact Mor.range_seq_le ..

lemma block_range {X Y : J → B.N} (a : ∀ j, Mor (X j) (Y j)) :
    l.palet.block (fun j => (p.eval.map (a j)).range) =
      (p.eval.map (bipro.map a)).range :=
  (l.palet.block_piled _).unique
    ⟨fun _ => keeps l _ _ (bipro.incl ..) _ (bipro.incl_map ..).symm,
     fun _ => keeps l _ _ (bipro.proj ..) _ (bipro.map_proj ..)⟩

def revenue (p : Lamp B) {X Y : B.N} (f : Mor X Y) :=
  p.factor * lag (len _) (p.eval.map f).range (p.deep _)

lemma Narrow.revenue_eq (n : Narrow p) {X Y : B.N} (f : Mor X Y) :
    revenue p f = (len _).rk (p.eval.map f) := by
  simp [revenue, n.factor, Fire.lag, Lamp.deep, n.zero]
  rfl

lemma net_through {X Y Z : B.N} (a : Mor X Y) (f : Mor Y Z) :
    p.factor * l.palet.cost ((p.eval.map a).range ⊔ p.deep _) f (p.deep _) =
      revenue p (a ≫ₐ f) := by
  change p.factor * lag (len _)
    ((p.eval.map f).push ((p.eval.map a).range ⊔ p.deep _)) (p.deep _) = _
  rw [Mor.push_sup, revenue, AF.map_seq, Mor.range_seq, lag, lag, sup_assoc,
    sup_eq_right.mpr (push_deep _)]

lemma shade_revenue {n : Lamp B} (nn : Narrow n) {S : p.Shade n} (h : S.Sound)
    {X Y : B.N} (f : Mor X Y) :
    revenue p f = revenue n f := by
  rw [nn.revenue_eq, revenue, ← h.ker, lag_inf]
  have r := (len _).sb_push_add (S.reduce Y) (p.eval.map f).range
  rw [← r, add_sub_cancel_right]
  have go : S.Reduces (p.eval.map f).range (n.eval.map f).range :=
    h.reduces_range (B.F.map f)
  rw [go]
  change p.factor * (len _).rk (S.incl.map ((n.eval.map f).range.incl)) = _
  rw [(len _).rk_monic (h.exact.map_monic (Sb.incl_monic _)), h.length, nn.factor, one_mul]
  rfl

end

namespace Contest
variable (t : Contest s b punch d a g r D)
    (p' : Lamps M) (R : t.Run)
    (i : I)

def band (k) := arc (len _) ((t.scene p' R).e i) (t.ribbon p' R i) (t.floor p' R i) k

def award (v) := g.f i (t.yaw v) (t.word v i) ▷ₐ (R i).C

def diag (k : ℕ) := bipro.map (fun v : Layer (d + 1) k => t.award R i v)

def blow (k : ℕ) := t.diag R i k ≫ₐ diff _ (t.bolt i (R i)) k

variable {p' i}

/-- Compute a rank via the short cost of the blown passive arrow. -/
lemma band_revenue (l : (p' i).Lit) (u : (p' i).Good) (k) :
    (p' i).factor * t.band p' R i k = revenue (p' i) (t.blow R i k) := by
  have eq v : t.ribbon p' R i v =
      ((p' i).eval.map (t.award R i v)).range ⊔ (p' i).deep _ := by
    change (p' i).wr ((p' i).eval.map _).range _ ⊔ _ = _
    rw [u.bright.wr_range, Active.wr_passive]
    rfl
  have b : t.band p' R i k = l.palet.pit (t.bolt i (R i)) _ _ k := l.palet.lamp_arc ..
  erw [b, Palet.pit, Palet.floorCut, Palet.floorCut]
  simp only [eq, floor]
  erw [l.palet.block_sup, block_deep, block_deep, block_range]
  exact net_through ..

def edge (i : I) (v w : Vtx (d + 1)) (j) (_ : Step v w j) :=
  (M.book i).mul (t.word v i) (t.Y j i) (t.word w i)

lemma mirror (n : Narrow (p' i)) (k) :
    t.band p' R i k =
      (clipBoard (t.edge i) k).test n.lit.palet
        (fun v => (g.plate p' (t.yaw v)).cut i (t.word v i)) (fun _ => ⊥) (R i) := by
  unfold clipBoard Board.test
  simp_rw [eval_clip]
  have b : t.band p' R i k = n.lit.palet.pit (t.bolt i (R i)) _ _ k :=
    n.lit.palet.lamp_arc ..
  have z : t.floor p' R i = fun v => (p' i).wr (X := t.G i v) ⊥ (R i).C := by
    funext v
    rw [n.good.bright.wr_bot]
    simp [floor, Lamp.deep, n.zero]
    rfl
  have hi : t.ribbon p' R i = t.wrap p' R (fun v => g.plate p' (t.yaw v)) i := by
    funext v
    change _ ⊔ (p' i).deep _ = _
    simp [Lamp.deep, n.zero]
  rw [b, z, hi]
  rfl

variable [BoardKit]
/-- Rank monotonicity: on Paid with challenger → target defender. -/
lemma check_band {n : Lamps M} (h₀ : Narrow (p i))
    {S : (p' i).Shade (n i)} (shade : S.Sound) (nn : Narrow (n i)) (l : (p' i).Lit)
    (drop : ∀ X Y (f : Mor (C := M.N i) X Y),
      (len _).rk ((n i).eval.map f) ≤ (len _).rk ((p i).eval.map f))
    (defense : (t.defends i).Runs (M.bench i).rank (fun j => t.v j i))
    {x : ∀ j, Spigot (t.Field i j)}
    (run : (R i).Runs (M.bench i).rank x)
    (beat : ∀ j, nn.lit.palet.Beats (t.v j i) (x j)) (k : ℕ) :
    (p' i).factor * t.band p' R i k ≤ t.band p t.defends i k := calc
  _ = revenue (p' i) _ := t.band_revenue R l shade.wide k
  _ = revenue (n i) _ := shade_revenue nn shade _
  _ = t.band n R i k := by rw [← t.band_revenue R nn.lit nn.good k, nn.factor, one_mul]
  _ ≤ t.band n t.defends i k := by
    rw [t.mirror R nn, t.mirror _ nn]
    exact BoardKit.test_le (G := nn.lit.palet) (valid_clipBoard (t.edge i) k) defense run beat ..
  _ = revenue (n i) _ := by rw [← t.band_revenue t.defends nn.lit nn.good k, nn.factor, one_mul]
  _ ≤ revenue (p i) (t.blow t.defends i k) := by rw [nn.revenue_eq, h₀.revenue_eq]; exact drop _ _ _
  _ = _ := by rw [← t.band_revenue t.defends h₀.lit h₀.good k, h₀.factor, one_mul]

omit [BoardKit] in
lemma cash_unit (s : Station I) (p' : Lamps M) (m) (i) :
    (costCash s p' m).unit i = s.unit m i / (p' i).factor := by
  simp [costCash, div_pos (Target.unit_pos s m i) (p' i).pos]

omit [BoardKit] in
lemma cut (band : ∀ᶠ i in s.U.f, ∀ k, (p' i).factor * t.band p' R i k ≤ t.band p t.defends i k)
    {k : ℕ} {z : ℝ} (lo : Lower (costCash s p' t.m) (t.prize p' R k) z) :
    Lower t.money (t.prize p t.defends k) z := by
  intro a l
  filter_upwards [band, lo a l] with i b h
  rw [cash_unit, div_div_eq_mul_div, mul_comm] at h
  refine h.trans_le (div_le_div_of_nonneg_right ?_ (Target.unit_pos ..).le)
  rw [prize, prize, Scene.bill, Scene.bill, mul_add]
  refine add_le_add (b _) ?_
  unfold arcIn
  split
  · simp
  exact b _

end Contest

end

/-! ## VP contests at steeper pitch -/

section

open Cube hiding gap
open Pillar Mirror
variable {a' : ℚ}

def drift (t : Contest s b punch d a g r D) (δ : ℚ) (v : Vtx (d + 1)) :=
  t.y + δ + level v • t.k • (t.c + δ)

namespace Contest

variable (t : Contest s b punch d a g r D)

def cards : Finset Qty := by
  classical exact insert t.w (Finset.univ.image t.width)

lemma chip_mem : t.w ∈ t.cards := by
  classical exact Finset.mem_insert_self _ _

lemma width_mem v : t.width v ∈ t.cards := by
  classical exact Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))

end Contest

/-- One sponsored VP comparison regime (pitch up by δ; defined in wider aperture). -/
structure Tour (t : Contest s b punch d a g r D) where
  a' : ℚ
  δ : ℚ
  pos : 0 < δ
  n : Lamps M
  paid : Lamps M
  h : Holders paid
  σ : Type
  O : Orchard σ
  q : Custodian.Period s h O
  fee : ℚ →+ O.Fee
  sponsor : Sponsor s p b punch d a' g r δ t.cards n q fee
  chip : XP.Live s.F a' t.w (t.c + δ)
  fine v : XP.Live s.F a' (t.width v) (drift t δ v + δ)

namespace Tour

variable {t : Contest s b punch d a g r D} (w : Tour t)

lemma chip_low : XP.Live s.F w.a' t.w t.c :=
  ⟨t.live.white, t.live.nonneg, (le_add_of_nonneg_right w.pos.le).trans w.chip.le⟩

def middle := drift t w.δ

lemma tilt v : t.yaw v + w.δ ≤ w.middle v := by
  rw [Contest.yaw, middle, drift, add_right_comm]
  gcongr
  exact le_add_of_nonneg_right w.pos.le

lemma room {v y} (lo : t.yaw v ≤ y) (hi : y ≤ w.middle v) :
    XP.Live s.F w.a' (t.width v) y :=
  ⟨(t.now v).white, (t.now v).nonneg.trans lo,
    hi.trans ((le_add_of_nonneg_right w.pos.le).trans (w.fine v).le)⟩

lemma start_le v : t.yaw v ≤ w.middle v :=
  (le_add_of_nonneg_right w.pos.le).trans (w.tilt v)
lemma start v : XP.Live s.F w.a' (t.width v) (t.yaw v) :=
  w.room le_rfl (w.start_le v)
lemma raised v : XP.Live s.F w.a' (t.width v) (t.yaw v + w.δ) :=
  w.room (le_add_of_nonneg_right w.pos.le) (w.tilt v)
lemma mid v : XP.Live s.F w.a' (t.width v) (w.middle v) :=
  w.room (w.start_le v) le_rfl

def ask v := r (t.width v) (w.middle v + w.δ)

def Earned :=
  ∀ k, Lower t.money (t.prize p t.defends k)
    (∑ v : Layer (d + 1) k, w.ask v)

end Tour

private lemma slip {F : Face} (lt : a < a') (ne : F.Nonempty) (z : XP.Live F a x y)
    {f : ℚ → ℚ} (cont : Continuous f) (at0 : f 0 = y) :
    ∀ᶠ δ in 𝓝 (0 : ℚ), 0 ≤ f δ → XP.Live F a' x (f δ) := by
  have gap : y < XP.cap F a' x := by
    refine z.le.trans_lt (mul_lt_mul_of_pos_right lt ?_)
    refine Finset.sum_pos' (fun i _ => z.white.nonneg i) ?_
    obtain ⟨i, e⟩ := ne
    obtain ⟨k, h⟩ := z.white.positive _ (Finset.mem_image_of_mem Prod.fst e)
    exact ⟨_, by_contra fun b => h.ne' (z.white.supports _ b), h⟩
  exact ((cont.tendsto _).eventually (gt_mem_nhds (at0.trans_lt gap))).mono
    fun _ l pos => ⟨z.white, pos, l.le⟩

lemma Contest.wins (lt : a < a') (fund : Funding s p b punch d a' g r)
    (t : Contest s b punch d a g r D)
    (ok : ∀ w : Tour t, w.Earned) : t.Wins := by
  intro k z low
  let H δ v := drift t δ v + δ
  let L δ := ∑ v : Layer (d + 1) k, r (t.width v) (H δ v)
  have cont v : Continuous (fun δ => H δ v) := by unfold H drift; fun_prop
  have len : Continuous L :=
    continuous_finsetSum _ fun v _ => (t.target.cont _).comp (cont v)
  have at0 v : H 0 v = t.yaw v := by simp [H, drift, yaw]
  have good : z < L 0 := by simpa only [L, at0]
  obtain ⟨ε, pos, e⟩ := Metric.eventually_nhds_iff.mp
    (((len.tendsto _).eventually (lt_mem_nhds good)).and
      ((slip lt t.target.face t.live (f := fun δ => t.c + δ) (by fun_prop) (add_zero _)).and
        (eventually_all.mpr fun v => slip lt t.target.face (t.now v) (cont v) (at0 v))))
  obtain ⟨a, ap, al⟩ := exists_rat_btwn pos
  obtain ⟨δ, q, u, n, p, h, σ, O, per, f, sponsor⟩ := fund t.cards a (by exact_mod_cast ap)
  obtain ⟨lo, chip, fine⟩ := e (y := δ) (by
    rw [dist_zero_right]
    change |(δ : ℝ)| < ε
    rw [abs_of_pos (by exact_mod_cast q)]
    exact (Rat.cast_lt.2 u).trans al)
  refine ok ⟨_, δ, q, n, p, h, σ, O, per, f, sponsor, chip (add_nonneg t.live.nonneg q.le),
    fun v => fine v ?_⟩ k z lo
  have := t.live.nonneg
  have := t.base_live.nonneg
  unfold H drift
  positivity

end

end OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
