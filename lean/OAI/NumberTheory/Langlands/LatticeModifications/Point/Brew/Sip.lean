module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Brew
import Mathlib.Tactic.Linarith

/-!
# Brew vouchers
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Wall Insertion

variable {X B I : Type*} [Fintype B] [LinearOrder I] [OrderTop I] [Fintype I]
  {w : Bean X B I} {f : Flare I}
  {J : Type*} [LinearOrder J] [Fintype J]
  {Z : Type*}

namespace Brew
open Filter
variable (b : Brew Z w f J)

variable {R : Roster} {S : Shape R} {D : Till S Z} {L : B → D.Horizon}

def batch (L : B → D.Horizon) (_ : J) := b.k.chunk L

def horizon (L : B → D.Horizon) := ∑ j, b.batch L j

def spared (L : B → D.Horizon) : Drink I J → D.Horizon
  | none => b.horizon L
  | some _ => b.horizon L - b.k.chunk L

lemma spent (d) :
    ∑ j ∈ (b.cup d).keep, b.batch L j = b.spared L d := by
  cases d with
  | none => rfl
  | some x =>
    exact eq_sub_of_add_eq (Finset.sum_erase_add _ (b.batch L) (Finset.mem_univ x.1))

structure WellMade {D : Till S Z} (L : B → D.Horizon) : Prop where
  valid : D.Good
  etch : w.Etched D b.π b.k.u L
  paid : D.Paid b.gate
  localize : 0 ≤ b.gate
  large {d z} : b.Thin d z → 0 < b.gate z → 2*b.m.credit d ≤ b.gate z

variable {b}

namespace WellMade
variable (h : b.WellMade L)
include h

lemma good : b.F.Good D (b.batch L) b.m.shift.τ :=
  b.k.good _ b.m.cash h.valid h.etch

lemma coupon {d : Drink I J} {M : D.Horizon}
    (weak : ∀ᶠ i in D.filter, (M - b.spared L d) i ∈ (D.farm i).special.gd.weak) :
    (b.cup d).Good D (b.batch L) M := by
  have ped : D.Gold (M - ∑ j ∈ (b.cup d).keep, b.batch L j) (b.cup d).pedestal := by
    rw [spent]
    refine Till.gold_of (h.valid.paid_const (b.m.fare d)) ?_
    filter_upwards [weak,h.valid.fine] with i w fi
    change _ - D.fc i (fun _ => b.m.pedestal d) ∈ _
    rwa [fi.fc_const,sub_zero]
  have B : (b.cup d).Budget D (b.batch L) M :=
    ⟨b.fair d,b.m.note d,ped,(b.cup d).raw_gold h.good h.valid ped,h.paid,h.localize,
      fun hA e => h.large ⟨_,hA,((b.fair d).deficit e).le⟩⟩
  cases d with
  | none =>
    exact b.k.wide_gold _ b.m.cash h.valid h.etch b.m.dim B
      (fun _ hA => ⟨(Menu.mem.mp hA).1,Menu.low hA⟩) b.m.warm
  | some x =>
    refine B.good h.good (fun A hA j _ => ?_)
    have c := (Menu.mem.mp hA).1
    have n : (A j).card ≤ w.F.r+1 :=
      (Finset.card_le_card (fun _ a => (mem_colors _).mpr ⟨j,a⟩)).trans c.card_le
    apply le_trans _ b.m.mild
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast n)
      (mul_nonneg (by norm_num) b.m.positive.le)

lemma top : D.Gold (b.horizon L) b.top :=
  (h.coupon (d := none) (M := b.horizon L) (.of_forall fun i => by
    rw [spared,sub_self,Pi.zero_apply]
    exact zero_mem _)).apex

omit h in
lemma weight {i : D.Stage} (hi : D.Fine i) :
    D.fc i b.top = D.fc i (∑ j, b.F.bid j) := by
  change D.fc i ((fun _ => b.m.pedestal none) + ∑ j, b.F.bid j) = _
  rw [map_add,hi.fc_const,zero_add]

end WellMade

variable {z : Z}

lemma serves (c : w.F.r ≤ ties ((b.F.grid z).close 0)) :
    ∃ d, b.Thin d z ∧ (0 < b.gate z → (b.cup d).Eligible z) := by
  have R := (b.k.regular b.m.shift (b.π z)).zero
  let A := (b.F.grid z).close 0
  have m : A ∈ b.m.collect (b.m.route A) :=
    Menu.mem.mpr ⟨R.sorted.chamber R.card_le c,rfl⟩
  exact ⟨_,⟨_,m,(Grid.penalty_zero _).trans_le
    (mul_nonneg (by norm_num) (b.m.credit_pos _).le)⟩,fun p => ⟨m,rfl,p⟩⟩

lemma range (b : Brew Z w f J) (d) : b.stretch d ∈ Set.Icc 1 f.D :=
  match d with
  | none => ⟨Kettle.loft f,le_rfl⟩
  | some _ => ⟨le_rfl,Kettle.loft f⟩

variable {d : Drink I J}

lemma Thin.far (h : b.Thin d z) :
    ∃ n, w.F.dim n = 0 ∧ b.stretch d * b.k.u ≤ w.reach (b.π z) n := by
  have r := b.range d
  obtain ⟨n,u,g⟩ := h.bloom.last r
  refine ⟨n,u,le_trans ?_ (g ())⟩
  have p := b.k.trial r
  have a (i) : 0 ≤ f.t i := by
    by_cases l : i = ⊤
    · rw [l,f.last]
    · exact (f.pos l).le
  refine mul_le_mul_of_nonneg_right ?_ p.money.le
  have l : b.stretch d ≤ f.cut _ () (w.F.idx n) :=
    le_mul_of_one_le_right (zero_le_one.trans r.1) (le_add_of_nonneg_left (a _))
  exact l.trans (le_mul_of_one_le_left (p.hier.pos _ _).le (p.hier.K_one.trans p.prec.le))

def profit (b : Brew Z w f J) (z : Z) (d : Drink I J) :=
  b.top z - (b.cup d).apex z

/-- Tension per signature. -/
def tick (b : Brew Z w f J) (d : Drink I J) (i : I) :=
  f.cut (b.stretch d) () i

abbrev Hot (I J : Type*) [Top I] := J × {c : Shade I // c ≠ Shade.tip}

structure Reply (b : Brew Z w f J) (z : Z) (d : Drink I J)
    (x : Hot I J) (n : w.Node) : Prop where
  near : b.k.P * b.tick d x.2.val.idx * b.k.u ≤ w.reach (b.π z) n
  bill (a) :
    w.x (b.π z) a (w.F.idx n) ≤ w.K * (b.tick d x.2.val.idx * b.k.u)
  earn (tax) : (w.F.idx n = x.2.val.idx → tax = 0) →
    (x.2.val.idx < w.F.idx n → 3 * b.tick d x.2.val.idx ≤ tax) →
    b.profit z (some x) ≤ f.mul x.2 * max 0 (b.k.x (b.π z) (w.F.idx n) + tax)
  fair : d = some x →
    w.F.idx n = x.2.val.idx ∧ b.profit z (some x) = f.mul x.2 * b.k.x (b.π z) x.2.val.idx

lemma Thin.reply (h : b.Thin d z) (x : Hot I J) :
    ∃ n, b.Reply z d x n := by
  have g := b.k.glow (b.π z)
  have r := b.range d
  obtain ⟨n,p⟩ := h.bloom.petal r x.2.val.idx
  refine ⟨n,p.ready (),?_,?_,?_⟩
  · intro a
    exact (b.k.law.x_le (b.k.mix.between b.k.money _) a () _).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right p.price b.k.money.le)
        (zero_le_one.trans b.k.law.big))
  · intro tax u v
    rw [profit,b.share]
    refine sub_le_iff_le_add'.mpr (p.wage r _ ?_ tax u ?_ _ x.2.property)
    · cases d
      · exact add_le_of_le_sub_right g.top
      · exact (add_le_add h.lean.1 le_rfl).trans_eq (zero_add _)
    · intro e
      refine le_trans ?_ (v e)
      unfold tick Flare.cut
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans r.1)) (by norm_num)
  · rintro rfl
    have ⟨_,u,a⟩ := Menu.high h.pick
    have q := p.exact_price b.m.shift h.lean.1 a
    have card : (b.ring z x.1).card ≤ 1 := not_lt.mp (fun l => u ((mem_tied x.1).mpr l))
    rw [profit,b.share]
    refine ⟨q.1,sub_eq_iff_eq_add'.mpr ?_⟩
    exact (Grid.active_of_unique b.m.shift.tol.le a card).symm.trans q.2
