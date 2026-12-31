module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sticky
public import OAI.NumberTheory.Langlands.LatticeModifications.Clerk.Late
public import OAI.NumberTheory.Langlands.LatticeModifications.Pane.Toll
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Reel
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Tick

/-!
# Toll and horn law at speaker lenses

Charging a fee changes every lens cut within its toll. For the horn
we need that, although a deadline coupon may stick out above the
lens, this is exactly recovered by shifting back from a slightly
deeper ask. Use the coupon ribbon (into the *free* head) after
a toll bound, with cashing (into the paying base).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open PIT Ministry Supply Custodian Filter
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Worth.Mask S}
  {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}

variable [Serre.Available.{0}]
variable {Q : Ministry.Floor r h e} {paint : Worth.Paint S r}

section

open Worth LongBridge Pillar Epic.Crate

variable {a : Client M} {m : ℝ}

lemma wings (z : Fly Q a m)
    {u v : s.Pair → ℝ} (hu : SmallFee u) (hv : SmallFee v)
    {H : ℝ} (hH : 0 ≤ H) (h : ∀ i, u i ≤ v i + H) :
    shift (cut Q a v) (-H) ≤ cut Q a u :=
  (z.famous.ballad_push hv hH).ge.trans
    (z.famous.anti hu (hv.add (.const hH)) h)

/-- Paying lens sandwiched by free lens plus H. -/
lemma Bank.toll (B : Bank Q paint) (z : Fly Q a m)
    (d : Bool) {f} (hf : e.P.O.Valid f)
    {H : ℝ} (hH : 0 ≤ H) (bd : ∀ i, e.toll d f i ≤ H) :
    Pane.Toll (lens Q a d f).M (lens Q a d f).L
      (lens Q a d 0).M (lens Q a d 0).L H := by
  have v := B.basic.eagle
  have lo := (toll_small v (d := d) hf).nonneg
  refine ⟨hH,
    z.famous.anti (toll_small v .zero) (toll_small v hf) lo,
    wings z (toll_small v hf) (toll_small v .zero) hH
      (fun i => (bd i).trans (zero_add H).ge), ?_, ?_⟩
  · intro j t hj ht K
    exact z.famous.anti (end_small v .zero hj ht)
      (end_small v hf hj ht) (add_le_add lo le_rfl)
  · intro j t hj ht K
    refine wings z (end_small v hf hj ht)
      (end_small v .zero hj ht) hH (fun i => ?_)
    simp only [endpt, Pi.add_apply]
    rw [show e.toll d 0 i = 0 by rfl]
    rw [zero_add, add_comm _ H]
    exact add_le_add (bd i) le_rfl

/-- Undo clamp by shifting. -/
lemma rooster {H : ℝ} {x y p : BL (slab Q a)}
    (rb : Ribbon (head Q a) x y H)
    (low : shift (head Q a) (-H) ≤ p) :
    (window Q).dial.get x = ((window Q).dial.τ H _).pull ((window Q).dial.get (p ⊓ y)) := by
  have g : head Q a ≤ shift p H := by
    simpa using shift_mono low (le_refl H)
  have e : head Q a ⊓ shift (p ⊓ y) H = x := by
    rw [shift_inf, ← inf_assoc, inf_eq_left.mpr g, rb.chop]
  have t : (window Q).dial.get (head Q a) = ⊤ := (window Q).dial.get_base _
  rw [← e, (window Q).dial.get_inf, t, top_inf_eq]
  exact (window Q).dial.get_move rb.width.le _

/-- Deadline matched to a leaf after clamp;
also recovered from a leaf further along ribbon. -/
def Toes (Q : Ministry.Floor r h e) (a : Client M) (d : Bool) (f : e.P.O.Fee)
    (K : Mask S) (j : ℚ) (n : ℕ) (H w : ℝ) (X : Sb (voice r L a)) : Prop :=
  let p := plateGlass Q (e.toll d f) a
  X ⊓ p.m = p.leaf (clock e) j K n w ∧
    X = ((dial Q).τ H _).pull (p.leaf (clock e) j K n (H + w))

namespace Bank

variable [PrintingKit] (B : Bank Q paint) (z : Fly Q a m)
variable (d : Bool) {f} (hf : e.P.O.Valid f) {j : ℚ} (hj : 0 < (j : ℝ))
include B z hf hj

/-- Two-slot cash yields both matching assertions. -/
lemma bird {H : ℝ} (hH : 0 < H) (bd : ∀ i, e.toll d f i ≤ H)
    {w : ℝ} (hw : 0 ≤ w) :
    ∀ᶠ n in atTop, ∀ K,
      Toes Q a d f K j n H w (heard r a
        (Q.screen (e.coupon n K j (addC (e.via d f) w)))) := by
  have v := B.basic.eagle
  have hg := (v.via_valid d hf).mem
  have low := (B.toll z d hf hH.le bd).lo
  rw [free_head z.famous d] at low
  filter_upwards [cheap v hj (v.usable.sound.shift_mem hg w),
    (seasons _).eventually (B.cash d hf hg hw hj),
    (seasons _).eventually (B.cash d hf hg (add_nonneg hH.le hw) hj)]
    with n sm cash cash' K
  have rib := coupon_ribbon z.famous (sm K) hH
  have eq : addC (addC (e.via d f) w) H = addC (e.via d f) (H + w) :=
    funext fun _ => (add_assoc _ w H).trans (congrArg _ (add_comm w H))
  rw [eq] at rib
  have hget : (window Q).dial.get (deadline Q a n K j (addC (e.via d f) w)) =
      heard r a (Q.screen _) := z.famous.get (sm K)
  rw [← hget]
  have leaf (w : ℝ) :
      (window Q).dial.get ((lens Q a d f).L K (aim e n j w) (e.depth n)) =
        (plateGlass Q (e.toll d f) a).leaf (clock e) j K n w := by
    rw [Prism.leaf, Prism.edge, ask_eq]
    rfl
  constructor
  · erw [inf_comm]
    exact ((window Q).dial.get_inf ((lens Q a d f).M) _).symm.trans
      ((congrArg (window Q).dial.get (cash K a m z)).trans (leaf _))
  · exact (rooster rib low).trans (congrArg ((dial Q).τ H _).pull
      ((congrArg (window Q).dial.get (cash' K a m z)).trans (leaf _)))

omit [PrintingKit] in
lemma pair :
    ∀ᶠ n in atTop, ∀ K,
      heard r a (deadlines Q d f n K j true) ≤ heard r a (deadlines Q d f n K j false) := by
  have v := B.basic.eagle
  have hw := B.basic.imprint.pos
  filter_upwards [cheap v hj (v.via_valid d hf).mem] with n sm K
  have rb := coupon_ribbon z.famous (sm K) hw
  refine (z.famous.get (coupon_step (sm K) hw.le).1).ge.trans
    (((window Q).dial.get_mono ?_).trans (z.famous.get (sm K)).le)
  exact (le_inf rb.below (le_shift _ hw.le)).trans rb.chop.le

end Bank
end

/-! Posting: moving sticky cuts out by a speaker icon. -/

open Worth LongBridge Pillar

variable {a : Client M} {m : ℝ} {Y : (room r L).world}

/-- Stickiness-compatible service of plate cuts. -/
structure Posts (i : Mor (voice r L a) Y) (g : Plate L → Sb Y) : Prop where
  iso : i.IsIso
  eqn (P) : (∀ x, Squeeze r x x P P) → i.push (heard r a P) = g P

variable (Q)

/-- Cabin for posting. -/
def booth (i : Mor (voice r L a) Y) (d : Bool) (f : e.P.O.Fee) :
    Cabin (Mask S) (dial Q) Y :=
  ⟨plateGlass Q (e.toll d f) a, i⟩

abbrev root (d : Bool) (f : e.P.O.Fee) : Vault L :=
  base r (dial Q) Q.screen (e.toll d f)

variable {Q}
namespace Bank

variable (B : Bank Q paint) (st : Q.Stable) (z : Fly Q a m)
variable (d : Bool) {f} (hf : e.P.O.Valid f)

include B z hf

lemma built : (plateGlass Q (e.toll d f) a).Built :=
  ⟨z.famous.flat, z.famous.below (toll_small B.basic.eagle hf)⟩

include st

lemma trunk {i : Mor (voice r L a) Y} {g} (p : Posts i g) :
    (booth Q i d f).Stable (g (root Q d f false)) (g (root Q d f true)) := by
  have h (k) := p.eqn (root Q d f k)
    (fun x => sticky_base st B.basic d hf k x x)
  have sm := toll_small (d := d) B.basic.eagle hf
  rw [← h, ← h]
  have e : (booth Q i d f).top = i.push (heard r a (root Q d f false)) :=
    congrArg i.push (z.famous.get sm)
  refine ⟨p.iso, e, ?_⟩
  rw [Cabin.tail, e, ← Mor.seq_push, ← (dial Q).natural, Mor.seq_push]
  exact congrArg i.push (z.famous.screens_push sm B.basic.imprint.pos.le).symm

/-- Thus horns at any valid posting. -/
lemma plume [PrintingKit] :
    ∃ H ≥ 0, ∀ j : ℚ, 0 < j → ∀ᶠ n in atTop,
      ∀ K {Y : (room r L).world} {i : Mor (voice r L a) Y} {g}, Posts i g →
        let v := deadlines Q d f n K j
        g (v true) ≤ g (v false) ∧
          (booth Q i d f).Horn (clock e) j K n H (g (v false)) (g (v true)) := by
  obtain ⟨R, hR, h⟩ := (toll_small (d := d) B.basic.eagle hf).bound
  let H := R + 1
  have hH : 0 < H := add_pos_of_nonneg_of_pos hR zero_lt_one
  have bd := fun i => (h i).trans (show R ≤ H from le_add_of_nonneg_right zero_le_one)
  refine ⟨_, hH.le, fun j hj => ?_⟩
  have jp : 0 < (j : ℝ) := by exact_mod_cast hj
  filter_upwards [B.bird z d hf jp hH bd le_rfl,
    B.bird z d hf jp hH bd B.basic.imprint.pos.le, B.pair z d hf jp,
    sticky_deadlines st B.basic d hf jp] with n hi lo order stick K Y i g p
  have e0 : addC (e.via d f) 0 = e.via d f := funext fun _ => add_zero _
  rw [e0] at hi
  obtain ⟨h1, h2⟩ := hi K
  obtain ⟨l1, l2⟩ := lo K
  rw [add_zero] at h2
  intro v
  have req (k) := p.eqn (v k) (fun x => stick K k x x)
  have pull (k) : (booth Q i d f).icon.pull (g (v k)) = heard r a (v k) :=
    (congrArg i.pull (req k).symm).trans (p.iso.monic.pull_push _)
  constructor
  · rw [← req, ← req]
    exact i.push_mono (order K)
  constructor
  · rw [pull]; exact h1
  · rw [pull]; exact l1
  · rw [pull]; exact h2.le
  · rw [pull]; exact l2.ge

end Bank
end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
