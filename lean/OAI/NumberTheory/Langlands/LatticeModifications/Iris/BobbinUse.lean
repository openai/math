module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Bobbin
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearCharges

/-!
# Bobbin calculus

Tariff, penalty identity, fiscal calculus. Compatibility with small
lattice operations. Delay in the tariff law is shown using only the other
lattice operations and peeling.
-/

public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open Custodian PIT Pillar Supply Filter Epic.Crate
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {U : UFrame I}
  {W : ℝ} {X : Cord (Iris.desk U h W)} {A : I → Tokens}
variable {book : Books h.gears} {S T : Type*}
variable {w : Bobbin X A} {z : Booklet h book S} {e : U.Epoch}

lemma Fair.smallFee {a : S → ℝ} (ha : Fair a) : SmallFee a := by
  obtain ⟨c,k⟩ := ha.bounded
  exact ⟨ha.nonneg,max 0 c, le_max_left .., fun x => (k x).trans (le_max_right ..)⟩

lemma Fair.of_smallFee {a : S → ℝ} (ha : SmallFee a) : Fair a := by
  obtain ⟨c,_,k⟩ := ha.bound
  exact ⟨ha.nonneg,c,k⟩

lemma Fair.smallFee_comp {a : S → ℝ} (ha : Fair a) (φ : T → S) : SmallFee (a ∘ φ) := by
  obtain ⟨c,k,r⟩ := ha.smallFee.bound
  exact ⟨fun x => ha.nonneg (φ x),c,k,fun x => r (φ x)⟩

variable (u : I → ℝ)

lemma straight_iso : (straight U h W A u).Iso :=
  .of_forall fun _ => Mor.IsIso.aid _

lemma straight_wind (P : Receipt h A) : (straight U h W A u).wind P = P := by
  funext i; simp [Bobbin.wind, Palet.comap]

lemma straight_unwind (P : Receipt h A) : (straight U h W A u).unwind P = P := by
  funext i; simp [Bobbin.unwind, Palet.map]

lemma straight_pay (φ : S → T) (a : T → ℝ) :
    ((straight U h W A u).arm z e φ).pay a = (z.panel e (a ∘ φ)).on A :=
  straight_wind ..

namespace Bobbin

lemma Iso.seen (j : w.Iso) : ∀ᶠ i in U.f, ((h i).c.ev.map (w.m i)).IsIso :=
  j.mono fun i k => (h i).c.ev.map_isIso k

namespace Iso
variable (j : w.Iso)
include j

lemma unwind_wind (P : Receipt h A) : ∀ᶠ i in U.f, w.unwind (w.wind P) i = P i :=
  j.seen.mono fun _ hi => hi.epic.push_pull _

lemma wind_unwind (P : X.Cut) : ∀ᶠ i in U.f, w.wind (w.unwind P) i = P i :=
  j.seen.mono fun _ hi => hi.monic.pull_push _

lemma unwind_pay (φ : S → T) (a : T → ℝ) : ∀ᶠ i in U.f,
    w.unwind ((w.arm z e φ).pay a) i = (z.panel e (a ∘ φ)).on A i :=
  j.unwind_wind _

set_option backward.isDefEq.respectTransparency.types false in
lemma unwind_top : ∀ᶠ i in U.f, w.unwind ⊤ i = ⊤ :=
  j.seen.mono fun _ hi => (Mor.push_top _).trans hi.epic.range

lemma unwind_gap (P Q : X.Cut) :
    ∀ᶠ i in U.f, gap (w.unwind P i) (w.unwind Q i) = gap (P i) (Q i) :=
  j.seen.mono fun _ hi => (Mor.gap_gc ..).trans
    (congrArg _ (hi.monic.pull_push _))

set_option backward.isDefEq.respectTransparency.types false in
lemma unwind_inf (P Q : X.Cut) :
    ∀ᶠ i in U.f, w.unwind (P ⊓ Q) i = w.unwind P i ⊓ w.unwind Q i :=
  j.seen.mono fun _ hi => hi.monic.push_inf _ _

end Iso

lemma scale (i : I) (t : ℝ) :
    (desk U h W).scale i * t = (h i).width * (t / W) := by
  change (h i).width / W * t = _
  rw [div_mul_eq_mul_div, mul_div_assoc]

lemma unwind_delay (w : Bobbin X A) (P : X.Cut) (t : ℝ) :
    w.unwind (X.delay t P) = h.push (t/W) (w.unwind P) := by
  funext i
  unfold unwind Cord.delay Holders.push Palet.map
  rw [scale, ← Mor.seq_push, tau_nat, Mor.seq_push]

lemma wind_pull (w : Bobbin X A) (P : Receipt h A) (t : ℝ) :
    w.wind (h.pull (t/W) P) = X.peel t (w.wind P) := by
  funext i
  unfold wind Holders.pull Cord.peel Palet.comap
  rw [scale, ← Mor.seq_pull, ← tau_nat, Mor.seq_pull]

lemma Iso.unwind_slice (j : w.Iso) (t : ℝ) :
    ∀ᶠ i in U.f, w.unwind (X.slice t) i = h.line (t/W) (fun i => M.V i (A i)) i := by
  rw [Cord.slice, unwind_delay]
  filter_upwards [j.unwind_top] with i hi
  rw [Holders.push, hi, Mor.push_top, TauDepth.tau_range]; rfl

lemma Iso.unwind_peel (j : w.Iso) (P : X.Cut) (t : ℝ) :
    ∀ᶠ i in U.f, w.unwind (X.peel t P) i = h.pull (t/W) (w.unwind P) i := by
  filter_upwards [j.seen, j.wind_unwind P] with i ji k
  refine Eq.trans ?_ (ji.epic.push_pull _)
  apply congrArg
  change _ = w.wind (h.pull (t/W) (w.unwind P)) i
  rw [wind_pull, Cord.peel, Cord.peel, k]

lemma charges_congr {a : S → ℝ} {P Q : Receipt h A}
    (hp : z.Charges e A a P) (hpq : ∀ᶠ i in U.f, P i = Q i) :
    z.Charges e A a Q := by
  refine ⟨hp.small, ?_⟩
  filter_upwards [hp.full, e.eventually_iff.mp hpq] with t ht k
  obtain ⟨E, hE, kE⟩ := ht
  refine ⟨E, hE, ?_⟩
  filter_upwards [kE, k] with i hi ki
  rw [← ki]; exact hi

lemma Charges.paid {a : S → ℝ} {P : X.Cut} (hp : w.Charges z e a P) :
    z.Charges e A a (w.unwind P) := hp

namespace Mounted
variable (j : w.Mounted z e) {a b : S → ℝ} {P Q : X.Cut}
include j

lemma pos : X.Pos := by
  filter_upwards [j.coin, (z.coin U A).pos, j.desk.pos] with i hi p d
  exact pos_of_mul_pos_right (hi.symm ▸ p) d.le

lemma wind {P : Receipt h A} (hp : z.Charges e A a P) : w.Charges z e a (w.wind P) :=
  charges_congr hp ((j.iso.unwind_wind P).mono fun _ => Eq.symm)

lemma pay (φ : S → T) {f : T → ℝ} (hf : SmallFee (f ∘ φ)) :
    w.Charges z e (f ∘ φ) ((w.arm z e φ).pay f) :=
  j.wind (j.use.panel hf)

lemma pay_fair (φ : S → T) {f : T → ℝ} (hf : Fair f) :
    w.Charges z e (f ∘ φ) ((w.arm z e φ).pay f) :=
  j.pay φ (hf.smallFee_comp φ)

set_option backward.isDefEq.respectTransparency.types false in
lemma top : w.Charges z e 0 ⊤ :=
  charges_congr j.use.top (j.iso.unwind_top.mono fun _ => Eq.symm)

lemma slice {t : ℝ} (ht : 0 ≤ t) : w.Charges z e (fun _ => t) (X.slice t) :=
  charges_congr (j.use.line ht) ((j.iso.unwind_slice t).mono fun _ => Eq.symm)

set_option backward.isDefEq.respectTransparency.types false in
lemma inf (hp : w.Charges z e a P) (hq : w.Charges z e b Q) :
    w.Charges z e (a ⊔ b) (P ⊓ Q) :=
  charges_congr (hp.paid.inf hq.paid) ((j.iso.unwind_inf P Q).mono fun _ => Eq.symm)

lemma peel (hp : w.Charges z e a P) {t : ℝ} (ht : 0 ≤ t) :
    w.Charges z e (eraseFee a t) (X.peel t P) :=
  charges_congr (hp.paid.pull j.use ht) ((j.iso.unwind_peel P t).mono fun _ => Eq.symm)

set_option backward.isDefEq.respectTransparency.types false in
lemma meet {J : Type*} (s : Finset J) (f : J → S → ℝ) (P : J → X.Cut)
    (hp : ∀ i ∈ s, w.Charges z e (f i) (P i)) :
    w.Charges z e (maxFee s f) (s.inf P) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [maxFee_empty, Finset.inf_empty] using j.top
  | @insert i s hi ih =>
    rw [Finset.forall_mem_insert] at hp
    rw [maxFee_insert hi, Finset.inf_insert]
    exact j.inf hp.1 (ih hp.2)

lemma loss_coin (P Q : X.Cut) :
    X.loss P Q = Bud.lot U (fun i => gap (P i) (Q i) / (z.coin U A).unit i) :=
  Bud.lot_congr (j.coin.mono fun _ hi => congrArg _ hi)

set_option backward.isDefEq.respectTransparency.types false in
lemma below_iff_light : X.Below P Q ↔ (z.coin U A).Light P Q := by
  rw [Cord.Below, j.loss_coin, ← map_zero (Bud.bill U), Bud.lot_eq_bill]
  rfl

lemma loss_unwind (P Q : X.Cut) :
    X.loss P Q = Bud.lot U
      (fun i => gap (w.unwind P i) (w.unwind Q i) / (z.coin U A).unit i) := by
  rw [j.loss_coin]
  exact Bud.lot_congr ((j.iso.unwind_gap P Q).mono fun _ hi =>
    congrArg (· / _) hi.symm)

set_option backward.isDefEq.respectTransparency.types false in
lemma below_iff_unwind : X.Below P Q ↔ (z.coin U A).Light (w.unwind P) (w.unwind Q) := by
  rw [Cord.Below, j.loss_unwind, ← map_zero (Bud.bill U), Bud.lot_eq_bill]
  rfl

lemma loss (hp : w.Charges z e a P) (hq : w.Charges z e b Q) :
    X.loss P Q = Bud.lot U (z.penalty e A a b) := by
  rw [j.loss_unwind]
  exact Bud.lot_eq.mpr (hp.paid.gap hq.paid j.use)

lemma below (hp : w.Charges z e a P) (hq : w.Charges z e b Q) (k : b ≤ a) :
    X.Below P Q :=
  j.below_iff_unwind.mpr (hp.paid.anti hq.paid j.use (.refl _) k)

lemma close (hp : w.Charges z e a P) (hq : w.Charges z e a Q) : X.Close P Q :=
  ⟨j.below hp hq le_rfl,j.below hq hp le_rfl⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma close_join {R : X.Cut} (pq : X.Close P Q) (qr : X.Close Q R) :
    X.Close P R := by
  simp only [Cord.Close, j.below_iff_light] at *
  exact ⟨pq.1.trans qr.1, qr.2.trans pq.2⟩

set_option backward.isDefEq.respectTransparency.types false in
private lemma delay (t : ℝ) (pq : X.Close P Q) : X.Close (X.delay t P) (X.delay t Q) := by
  simp only [Cord.Close, j.below_iff_light] at *
  exact ⟨pq.1.push _, pq.2.push _⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma close_delay {t : ℝ} (ht : 0 ≤ t)
    (hp : w.Charges z e (addC a t) P) (hq : w.Charges z e a Q) :
    X.Close P (X.delay t Q) := by
  have f : (fun _ => t) ≤ addC a t :=
    fun s => le_add_of_nonneg_left (hq.paid.small.nonneg s)
  have g : eraseFee (addC a t) t = a := by
    funext s
    rw [eraseFee, addC, add_sub_cancel_right]
    exact max_eq_right (hq.paid.small.nonneg s)
  have l := j.inf hp (j.slice ht)
  rw [sup_eq_left.mpr f] at l
  have r := j.peel hp ht
  rw [g] at r
  have k := j.delay t (j.close r hq)
  refine j.close_join (j.close hp l) ?_
  have eq : X.delay t (X.peel t P) = P ⊓ X.slice t := by
    funext i
    rw [Cord.delay, Cord.peel, Mor.push_pull, ← Mor.push_top]
    rfl
  rwa [← eq]

lemma good (φ : S → T) : (w.arm z e φ).Good where
  zero := j.close (j.pay φ (by exact SmallFee.zero)) j.top
  max hf hg := j.close
    (j.pay φ ((hf.smallFee_comp φ).sup (hg.smallFee_comp φ)))
    (j.inf (j.pay_fair φ hf) (j.pay_fair φ hg))
  add {f} hf t ht := j.close_delay (a := f ∘ φ) ht
    (j.pay φ (f := addC f t) ((hf.smallFee_comp φ).add (.const ht)))
    (j.pay_fair φ hf)

end Mounted
end Bobbin
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
