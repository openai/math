module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fit
public import OAI.NumberTheory.Langlands.LatticeModifications.RunCost
public import OAI.NumberTheory.Langlands.LatticeModifications.Pillar.Annual.Twists
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
public import OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Cone

import OAI.NumberTheory.Langlands.LatticeModifications.PIT.ButtonsWind
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Free

/-!
# Rising cubes: defender setup

Paycheck = abstract KH koszul comparison;
see P4 (dep:koszul).
This file deals solely with the tester at the target.
We reduce `XP.Pledge` to showing KS on any Test cube.
All other prices (Rates, Sales, edge pay of moves)
follow from Target. In particular we propagate action
on the awards through twisted words, not assuming them
to be ordinal nor repeating the VP comparison.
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

/-! ## Sticker prices and direct sales -/

section

namespace Narrow
variable {B : Bench} {p : Lamp B} (n : Narrow p)
include n

lemma bill (X : p.C) : p.ν X = len _ X := by
  simp [Lamp.ν, Lamp.deep, n.zero, n.factor]
  simpa using (len _).sb_add_quot (⊥ : Sb X)

lemma lag {X : p.C} (a b : Sb X) :
    p.ν (a.defect b) = gap a b := by
  rw [n.bill]
  have t := (len _).sb_push_add b.proj a
  rw [Sb.ker_proj] at t
  exact eq_sub_of_add_eq t

lemma wr_range {X Y : B.N} (f : Mor X Y) (Z) :
    p.wr (p.eval.map f).range Z = (p.eval.map (f ▷ₐ Z)).range := by
  rw [Lamp.Free.wr_range n.good.rich n.power.some, Active.wr_passive]

lemma free {X Y : B.N} (f : Mor X Y) : p.Free (p.eval.map f).range := by
  rw [← Mor.push_top]
  exact Lamp.Free.push n.good.rich n.power.some (Lamp.Free.top n.good.rich n.power.some) f

lemma rectangle {X Y X' Y' : B.N} (f : Mor X Y) (g : Mor X' Y') :
    p.rectangle (p.eval.map f).range (p.eval.map g).range =
      (p.eval.map (f ⊗ₐ g)).range := by
  rw [Lamp.Free.rectangle_range n.good.rich n.power.some (n.free f), n.wr_range,
    Active.wl_passive, ← Mor.range_seq, ← AF.map_seq]
  rw [wr_seq_wl]
end Narrow

section
variable {C : Ac} [Tensor C] {X Y U V : C}

private lemma prod_zero (f : Mor X Y) : f ⊗ₐ (0 : Mor U V) = 0 := by
  have := (tMap_add f (0 : Mor U V) 0).symm
  simpa using this

private lemma zero_prod (f : Mor X Y) : (0 : Mor U V) ⊗ₐ f = 0 := by
  have := (add_tMap (0 : Mor U V) 0 f).symm
  simpa using this
end
attribute [local simp] prod_zero zero_prod

lemma ble_change {X : ∀ i, (p i).C} {a b c d : ∀ i, Sb (X i)}
    (h : Ble s p m a b) (e : ∀ᶠ i in s.U.f, a i = c i ∧ b i = d i) :
    Ble s p m c d :=
  Tendsto.congr' (e.mono fun i z => by dsimp only; rw [z.1, z.2]) h

namespace Target
variable (h : Target s b punch a g r D)
include h

lemma zero_τ : ∀ᶠ i in s.U.f, (p i).τ = 0 :=
  h.narrow.mono fun _ k => k.zero

lemma low (y) : ∀ᶠ i in s.U.f, ∀ A, (D.lo y).cut i A = ⊥ := by
  filter_upwards [h.zero_τ] with i e A
  rw [h.flat.low]
  change ((p i).τ.app _).push ⊤ = _
  simp [e]

lemma ble_le {X : ∀ i, (p i).C} {P Q : ∀ i, Sb (X i)}
    (e : ∀ᶠ i in s.U.f, P i ≤ Q i) :
    Ble s p m P Q := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [e, h.narrow] with i e n
  rw [n.lag]
  simp [gap, inf_eq_left.mpr e]

lemma joinTrim : JoinTrim s := by
  intro A B
  rw [h.trim]
  exact Buffered.union

lemma walk (k : OrdMark s x A m) : Walk s x A where
  width := ⟨k.width.supports, k.width.current, k.width.le, tendsto_pi_nhds.mpr (by
    intro c
    apply tendsto_order.2
    constructor
    · intro _ z
      exact k.width.le.mono fun _ e => z.trans_le (e c)
    intro d z
    filter_upwards [k.width.upper c ((d - x c) / 2) (by linarith)] with i e
    rw [h.pad] at e
    exact lt_of_le_of_lt e (by linarith))⟩
  allowed := k.allowed
  trim := k.trim
  plain := k.plain

lemma live : D.zone x y ↔ XP.Live s.F a x y := by rw [h.flat.zone]

lemma raise (l : XP.Live s.F a w c) : D.Raises w c :=
  fun _ _ z => h.live.mpr ((h.live.mp z).add l)

lemma quote (l : XP.Live s.F a x y) : D.Quote s x y (r x y) := by
  intro A m k
  refine (h.price l k).congr' ?_
  filter_upwards [h.alike l k, h.low y, h.narrow] with i e z n
  unfold plateQuote
  rw [e, z, n.lag]
  simp [gap, Sb.rk_bot]
  rfl

lemma quotes : XP.Quotes s a D := fun x => ⟨_, h.cont x, fun _ => h.quote⟩

lemma rates : D.Rates s (XP.head s.F a) where
  white z := (h.live.mp z).white
  zone := h.live.mpr
  low := by
    intro x y _ A m k
    refine h.ble_le ?_
    filter_upwards [h.low y] with i e
    rw [e]
    exact bot_le
  anti := by
    intro x y z l t e j A m k
    replace l := h.live.mp l
    replace t := h.live.mp t
    cases j
    · refine ble_change (h.anti t l (sub_nonneg.mp e) A m k) ?_
      exact ((h.alike l k).and (h.alike t k)).mono fun _ a => ⟨a.1.symm, a.2.symm⟩
    · refine h.ble_le ?_
      filter_upwards [h.low y] with i e
      change (D.lo y).cut i _ ≤ _
      rw [e]
      exact bot_le
  kill := by
    intro x y _ A m k
    rw [h.flat.low]
    exact h.ble_le (.of_forall fun _ => Mor.push_mono _ le_top)
  bounded := by
    intro x y l A m k
    exact ⟨_, (h.quote l A m k).eventually (ge_mem_nhds (lt_add_one _))⟩

private def bid (g : Award M) (i : I) (y) (j : Bool) (A) :=
  if j then 0 else g.f i y A

private lemma coupon (l : XP.Live s.F a x y) (k : OrdMark s x A m) (j : Bool) :
    ∀ᶠ i in s.U.f, (D.cut y j).cut i (A i) = ((p i).eval.map (bid g i y j (A i))).range := by
  cases j
  · exact h.alike l k
  filter_upwards [h.low y] with i e
  simpa [bid] using e (A i)

lemma sales : D.Sales s (XP.head s.F a) := by
  intro w c z j
  refine ⟨h.raise z, ?_, ?_⟩
  · intro x y l k A m u
    filter_upwards [h.narrow, h.coupon (h.live.mp l) u k] with i n e
    rw [e]
    exact n.free _
  intro x y l k A B m t u v fit
  replace l := h.live.mp l
  have sale : ∀ᶠ i in s.U.f,
      (D.cut y k).product (D.cut c j) i (A i) (B i) (A i ∪ B i) =
      ((p i).eval.map ((bid g i y k (A i) ⊗ₐ bid g i c j (B i)) ≫ₐ
        (M.book i).mul _ _ (A i ∪ B i))).range := by
    filter_upwards [h.narrow, h.coupon l u k, h.coupon z v j] with i n e f
    rw [Plate.product, e, f, n.rectangle, ← Mor.range_seq, AF.map_seq]
  cases k <;> cases j
  · refine ble_change (h.mix l u z (.inl ⟨_, v⟩) fit) ?_
    exact (sale.and (h.alike (l.add z) (u.merge h.joinTrim (h.walk v) fit))).mono
      fun _ e => ⟨e.1.symm, e.2.symm⟩
  all_goals
    refine h.ble_le ?_
    filter_upwards [sale] with i e
    rw [e]
    simp [bid]

end Target

end

/-! ## Defender earnings at target width -/

section

open Palet Pillar Pillar.Annual

lemma Narrow.lit {B : Bench} {p : Lamp B} (n : Narrow p) : p.Lit :=
  Lamp.lit_power n.good.rich n.power.some

/-- The mixed-ticket defect bounds the charge of any spark posted via the second award. -/
private lemma tidbit {B : Bench} {p : Lamp B} (n : Narrow p)
    {X X' Y Y' Z : B.N}
    (a : Mor X' X) (b : Mor Y' Y) (f : Mor (X ⊗ₒ Y) Z)
    (D : p.Cut Z) (v : Spigot Y') (one : B.rank v.carrier = 1) :
    n.lit.palet.fee (v.post b) (p.eval.map a).range f D ≤
      gap (p.eval.map ((a ⊗ₐ b) ≫ₐ f)).range D := by
  let V := v.carrier
  have eq : a ▷ₐ V ≫ₐ plug (v.post b).val f =
      X' ◁ₐ v.val ≫ₐ (tAssoc ..).inv ≫ₐ ((a ⊗ₐ b) ≫ₐ f) ▷ₐ V := by
    dsimp [Spigot.post, V, plug]
    rw [wr_seq, ← raₐ% tAssoc_inv_nat, ← raₐ% tMap_seq, ← raₐ% tMap_seq,
      Mor.aid_seq, Mor.aid_seq, Mor.seq_aid]
  erw [fee, cost_gap, ← mul_one (gap _ D), ← one]
  refine le_trans ?_ (n.lit.palet.gap_wr ..).le
  apply gap_mono_left
  change (p.eval.map _).push (p.wr _ V) ≤ p.wr _ V
  rw [n.wr_range, n.wr_range, ← Mor.range_seq, ← AF.map_seq, eq,
    ← Mor.seq_assoc, AF.map_seq]
  exact Mor.range_seq_le ..

/-- Charge on one button. -/
def charge (p : Lamps M) (i : I) {Y} (v : Spigot (M.V i Y))
    (A B : Tokens) (P Q : Plate p) : ℝ :=
  gap (((p i).eval.map (plug v.val ((M.book i).mul A Y B))).push (P.wr i A v.carrier))
    (Q.wr i B v.carrier)

lemma cost_eq {i : I} (l : (p i).Lit) {Y} (v : Spigot (M.V i Y)) (A B) (P Q : Plate p) :
    charge p i v A B P Q =
      l.palet.fee v (P.cut i A) ((M.book i).mul A Y B) (Q.cut i B) :=
  (l.palet.cost_gap ..).symm

/-- A button pays at yaw increment c against any base ordinal marked plate. -/
structure Honors (s : Station I) (a : ℚ) (D : Duplex p ℚ) (w : Qty) (c : ℚ)
    {Y} (v : Button M Y) : Prop where
  one : ∀ᶠ i in s.U.f, (M.bench i).rank (v i).carrier = 1
  walk : Walk s w Y
  live : XP.Live s.F a w c
  pays {x : Qty} {y : ℚ} {A : I → Tokens} {m : I → Marker} :
    XP.Live s.F a x y → OrdMark s x A m → Fits s A m Y →
    Tendsto (fun i => charge p i (v i) (A i) (A i ∪ Y i) (D.hi y) (D.hi (y + c)) / s.unit m i)
      s.U.f (𝓝 0)

def Carries (s : Station I) (b : ℕ) (punch : XP.Brand M) (w : Qty) (c : ℚ)
    {Y} (v : Button M Y) :=
  ∀ᶠ i in s.U.f, XP.spark s b punch w c i (Y i) (v i)

variable {Y : I → Tokens} {v : Button M Y}

lemma Carries.chip (e : Carries s b punch w c v) (sp : RoleSpare s.U Y) :
    Chip s b w c Y where
  allowed := ⟨e.mono fun _ h => h.1, e.mono fun _ h => h.2.1⟩
  spare := sp
  plain := e.mono fun _ h => h.2.2.1
  width := e.mono fun _ h => h.2.2.2.1
  struck pos := e.mono fun _ h => h.2.2.2.2.1 pos

lemma Chip.hasWidth (t : Chip s b w c Y) (z : XP.Live s.F a w c) :
    HasWidth s.U s.F Y w :=
  (Approaches.const z.white.supports).congr (t.width.mono fun _ h => h.symm)

namespace Target
variable (h : Target s b punch a g r D)
include h

lemma walk_chip (t : Chip s b w c Y) (z : XP.Live s.F a w c) : Walk s w Y where
  width := t.hasWidth z
  plain := t.plain
  trim := h.trim.symm ▸ t.spare
  allowed := t.allowed

omit h in
lemma unit_pos (s : Station I) (m i) : 0 < s.unit m i := Scale.unit_pos ..

lemma single (e : Carries s b punch w c v) (sp : RoleSpare s.U Y)
    (z : XP.Live s.F a w c) :
    Honors s a D w c v := by
  have t := e.chip sp
  have j := h.walk_chip t z
  refine ⟨e.mono (fun _ a => a.2.2.2.2.2.1), j, z, ?_⟩
  intro x y A m l k fit
  have k' := k.merge h.joinTrim j fit
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    tendsto_const_nhds (h.mix l k z (.inr t) fit)
    (.of_forall fun i => div_nonneg (gap_nonneg ..) (unit_pos s m i).le) ?_
  filter_upwards [e, h.narrow, h.alike l k, h.alike (l.add z) k', h.post z t] with i e n f r post
  obtain ⟨one, key⟩ := e.2.2.2.2.2
  obtain ⟨v₀, rfl'⟩ := post _ key
  refine div_le_div_of_nonneg_right ?_ (unit_pos s m i).le
  rw [cost_eq n.lit, n.lag, f, r, ← rfl']
  exact tidbit n _ _ _ _ _ (by rw [← rfl'] at one; exact one)

variable {Z W : I → Tokens} {u : Button M Z} {t : Button M W} {w' : Qty} {c' : ℚ}

/-- Charge for the composite button bounded by sum over two shorter moves. -/
lemma fuse (cat : Cat s Y Z W) (join : joins s v u t) (sp : RoleSpare s.U W)
    (b₁ : Honors s a D w c v) (b₂ : Honors s a D w' c' u) :
    Honors s a D (w + w') (c + c') t where
  one := by
    filter_upwards [join, b₁.one, b₂.one] with i e x y
    rw [e]
    exact ((M.bench i).rank_tensor ..).trans (by rw [x, y, one_mul])
  live := b₁.live.add b₂.live
  walk := by
    have j := b₁.walk.union b₂.walk h.joinTrim (cat.mono fun _ e => e.disj)
    exact {
      width := cat.add b₁.walk.width b₂.walk.width
      trim := by rw [h.trim]; exact sp
      allowed := j.allowed.mono (cat.mono fun _ e => e.eq.ge)
      plain := (cat.and j.plain).mono fun _ e => e.1.eq ▸ e.2
    }
  pays := by
    intro x y A m l k fit
    have f := fit.shrink cat.left
    have j : Fits s (fun i => A i ∪ Y i) m Z := {
      disj := ((fit.shrink cat.right).disj.and cat).mono fun _ e =>
        Finset.disjoint_union_left.mpr ⟨e.1, e.2.disj⟩
      before := (fit.shrink cat.right).before
    }
    have r := (b₁.pays l k f).add (b₂.pays (l.add b₁.live) (k.merge h.joinTrim b₁.walk f) j)
    rw [add_zero] at r
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds r
      (.of_forall fun i => div_nonneg (gap_nonneg ..) (unit_pos s m i).le) ?_
    filter_upwards [h.narrow, join, cat, fit.disj, f.disj, j.disj, b₁.one, b₂.one] with
      i n e d fw fy fz q₁ q₂
    have word : A i ∪ Y i ∪ Z i = A i ∪ W i := by rw [Finset.union_assoc, d.eq]
    rw [← add_div, word, add_assoc, e]
    refine div_le_div_of_nonneg_right ?_ (unit_pos s m i).le
    rw [cost_eq n.lit, cost_eq n.lit, cost_eq n.lit]
    exact n.lit.palet.fee_twine_le _ _ _ _ _ _ _ _ _
      (link_square M i ⟨fy, rfl⟩ ⟨fz, word⟩ ⟨fw, rfl⟩ d) q₁ q₂

lemma honors (z : XP.Live s.F a w c) {k}
    (hint : Twist s (XP.spark s b punch w c) k v) (sp : RoleSpare s.U Y) :
    Honors s a D (k • w) (k • c) v := by
  induction k using Nat.strong_induction_on generalizing Y with
  | h k ih =>
    rcases hint.peels with ⟨rfl, e⟩ | ⟨i, j, hi, hj, rfl, B, C, x, y, d, e, f, u⟩
    · simpa using h.single e sp z
    rw [add_smul, add_smul]
    exact h.fuse d u sp (ih i (by omega) e (sp.mono d.left)) (ih j (by omega) f (sp.mono d.right))

end Target

/-- One pitched challenge and a selection of defending buttons. -/
structure Test (s : Station I) (b : ℕ) (punch : XP.Brand M) (d : ℕ) (a : ℚ)
    (D : Duplex p ℚ) where
  w : Qty
  c : ℚ
  k : ℕ
  pos : 0 < k
  live : XP.Live s.F a w c
  Y : Fin (d + 1) → I → Tokens
  E : Battery M
  f : ∀ j, StepOp (Y j) E
  v : ∀ j, Button M (Y j)
  walks : Walks s (k • w) Y
  twist j : Twist s (XP.spark s b punch w c) k (v j)
  honors j : Honors s a D (k • w) (k • c) (v j)
  play : Plays s f v

variable (h : Target s b punch a g r D) (t : Test s b punch d a D)
include h

lemma Test.pay (l : D.zone x y) (j) (kind : Bool) :
    OrdPay s x (D.cut y kind) (D.cut (y + t.k • t.c) kind) (t.f j) := by
  intro A m k fit
  cases kind
  · refine Tendsto.congr' ?_ ((t.honors j).pays (h.live.mp l) k fit)
    filter_upwards [h.narrow, t.play] with i n e
    erw [cost_eq n.lit, n.lag, ← Mirror.Mixer.Runs.cost (G := n.lit.palet) e j, cost_gap]
    rfl
  · refine h.ble_le ?_
    filter_upwards [h.low y, h.narrow] with i z n
    unfold StepOp.push Plate.wr
    erw [z, n.good.bright.wr_bot, Mor.push_bot]
    exact bot_le

lemma Target.toPledge
    (cube : ∀ t : Test s b punch d a D, ∀ x y, XP.Live s.F a x y →
      OrdKS s x (fun v => D.hi (y + Cube.level v • t.k • t.c))
        (fun v => D.lo (y + Cube.level v • t.k • t.c)) t.f) :
    XP.Pledge s b punch d a D := by
  refine ⟨h.flat, h.rates, h.sales, h.quotes, h.mints, ?_⟩
  intro k w c pos live Y E f g
  let : ∀ (N : Ac.{0}) [Tensor N] (X : N), Nonempty (Spigot X) := fun _ _ X => ⟨⟨X, 0⟩⟩
  obtain ⟨v, ev⟩ := s.U.eventually_exists.mp (g.armed.mono fun i e =>
    e.runs (fun _ => pos) (M.bench i).rank_tensor (M.bench i).rank_unit
      (fun _ _ h => h.2.2.2.2.2.1))
  have twist j : Twist s (XP.spark s b punch w c) k (Y := Y j) (fun i => v i j) :=
    ev.mono fun i e => e.2 j
  have u j := h.honors live (twist j) (g.spare.mono (.of_forall (axis_within Y j)))
  let t : Test s b punch d a D :=
    ⟨w, c, k, pos, live, Y, E, f, _, ⟨fun j => (u j).walk, g.disj⟩, twist, u,
      ev.mono fun _ e => e.1⟩
  exact ⟨fun j => (u j).walk.plain, h.raise (u 0).live, t.pay h,
    fun x y l => cube t x y (by simpa [Cube.level, XP.head] using l (fun _ => false))⟩

end

end OAI.NumberTheory.Langlands.LatticeModifications.Paycheck
