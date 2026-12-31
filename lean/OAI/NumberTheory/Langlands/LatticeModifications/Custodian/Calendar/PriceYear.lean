module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Coupon
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Shelving
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Holders.Display
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap
import Mathlib.Tactic.FieldSimp

/-!
# Displaying yearly costs

Paired gear and lamp cuts (`Holders.Shows`) respect rectangles and
directed gaps; costs in the pledged currency agree.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter PIT Supply
open scoped Ac Topology
open Pillar (Orchard Annual Cash addC Button)

namespace Calendar
variable {I : Type} {M : Machine I} {p : Lamps M} {h : Holders p} {σ : Type}
variable {s : Station I} {O : Orchard σ} {H : Type} [AddCommGroup H]
  {S : Type*} {T J : Type} {q : Calendar s h O H S T J}
variable {k j : H} {A B C : I → Tokens} {m : I → Marker} {a b c : O.Fee}

/-- Price panel at a word. -/
abbrev price (q : Calendar s h O H S T J) (k : H) (A : I → Tokens) (a : O.Fee) :
    h.Cuts (q.annual.wire A) :=
  (q.panel k a).on A

lemma Setup.valid (z : q.Setup) : h.Valid s.U :=
  z.sleeve.mono fun _ v => v.valid

lemma Bid.display (D : q.Bid k A) (z : q.Setup) (ha : O.Valid a) :
    h.Shows s.U (q.price k A a) (q.annual.shelf k A a) :=
  (z.valid.and (D.sal _ ha)).mono fun _ h => ⟨h.1, h.2, rfl⟩

lemma Pledged.par (P : q.Pledged A m) (R : q.Pledged B m) : Par (q.coin A) (q.coin B) :=
  (P.and R).mono fun _ h => h.1.trans h.2.symm

/-- Amounts (gear and lamp) giving the same values. -/
def Pair (q : Calendar s h O H S T J) (A : I → Tokens) (m : I → Marker) (g l : I → ℝ) :
    Prop :=
  (fun i => g i / (q.coin A).unit i) =ᶠ[s.U.f] (fun i => l i / (q.annual.cash m).unit i)

namespace Pair
variable {g l : I → ℝ} (P : q.Pair A m g l) {x : ℝ}
include P

lemma pays (f : (q.coin A).pays g x) : (q.annual.cash m).pays l x := Tendsto.congr' P f


lemma max (f : (q.coin A).max x g) : (q.annual.cash m).max x l :=
  fun ε h => ((f ε h).and P).mono fun _ k => k.2 ▸ k.1

lemma min (f : (q.coin A).min x g) : (q.annual.cash m).min x l :=
  fun ε h => ((f ε h).and P).mono fun _ k => k.2 ▸ k.1

end Pair

variable {X : Battery M} {U V : h.Cuts X} {u v : ∀ i, (p i).Cut (X i)}

lemma Setup.cash (z : q.Setup) (m : I → Marker) (i : I) :
    (q.annual.cash m).unit i = s.unit m i / q.candle i * q.W⁻¹ := by
  change (if 0 < s.unit m i / q.candle i then s.unit m i / q.candle i else 1) *
    (if 0 < q.W⁻¹ then q.W⁻¹ else 1) = _
  rw [ite_eq_left (div_pos (show 0 < s.unit m i from Scale.unit_pos ..) (q.pos i)), ite_eq_left (inv_pos.mpr z.window)]

lemma Pledged.pair (P : q.Pledged A m) (z : q.Setup)
    (f : h.Shows s.U U u) (g : h.Shows s.U V v) :
    q.Pair A m (fun i => gap (U i) (V i)) (fun i => gap (u i) (v i)) := by
  filter_upwards [P, f, f.inf g] with i hi Hu Huv
  have len' : (p i).factor * gap (u i) (v i) = gap (U i) (V i) / (h i).width := by
    change _ * ((len _).sb (u i) - (len _).sb (u i ⊓ v i)) = _
    rw [mul_sub, ← Huv.2.2, ← Hu.2.2, Hu.1.length Hu.2.1, Hu.1.length Huv.2.1,
      ← sub_div]
    rfl
  have sf : 0 < s.unit m i := Scale.unit_pos ..
  rw [hi, z.cash, (div_eq_iff (h i).pos.ne').mp len'.symm]
  have wp := z.window
  have cp := q.pos i
  have lp := (p i).pos
  have hp := (h i).pos
  field_simp

set_option backward.isDefEq.respectTransparency.types false in
lemma Pledged.bridge (P : q.Pledged A m) (z : q.Setup)
    (f : h.Shows s.U U u) (g : h.Shows s.U V v)
    {r : ℝ} (c : (q.coin A).pays (fun i => gap (U i) (V i)) r) :
    (q.annual.cash m).pays (fun i => @Pillar.drop (q.annual.shop i) _ (u i) (v i)) r := by
  simp only [drop_eq_gap]
  exact (P.pair z f g).pays c

lemma Pledged.cost (P : q.Pledged A m) (z : q.Setup)
    (D : q.Bid k A) (R : q.Bid (k+j) C) (ha : O.Valid a) (hc : O.Valid c) (x : Button M B) :
    q.Pair A m (q.toll k A j B C x a c) (q.annual.cost x j k A C a c) := by
  let E : Battery M := fun i => (x i).carrier
  let act (i : I) :=
    Palet.plug (x i).val ((M.book i).mul (A i) (B i) (C i))
  have pa := P.pair z (((D.display z ha).wr E).map act) ((R.display z hc).wr E)
  unfold Pair toll Annual.cost Palet.fee
  simp only [Palet.cost_gap]
  exact pa

/-- Year multiplication. -/
abbrev link (M : Machine I) (A B C : I → Tokens) (i : I) :=
  (M.book i).mul (A i) (B i) (C i)

/-- Product of prices. -/
abbrev mulPrice (q : Calendar s h O H S T J) (k : H) (A : I → Tokens) (j : H)
    (B C : I → Tokens) (a b : O.Fee) : h.Cuts (q.annual.wire C) :=

  fun i => (h i).c.map (link M A B C i) ((h i).g.rect (q.price k A a i) (q.price j B b i))

lemma Setup.show_rect {Y : Battery M} {V : h.Cuts Y} {v : ∀ i, (p i).Cut (Y i)}
    (z : q.Setup) (f : h.Shows s.U U u) (g : h.Shows s.U V v) :
    h.Shows s.U (X := fun i => X i ⊗ₒ Y i)
      (fun i => (h i).g.rect (U i) (V i)) (fun i => (p i).rectangle (u i) (v i)) := by
  filter_upwards [z.sleeve, f, g] with i l e d
  rw [← e.2.2, ← d.2.2]
  exact ⟨l.valid, l.closed e.2.1 d.2.1, l.rectangle e.2.1 d.2.1⟩

lemma Bid.display_mul (D : q.Bid k A) (E : q.Bid j B) (z : q.Setup)
    (ha : O.Valid a) (hb : O.Valid b) (C : I → Tokens) :
    h.Shows s.U (q.mulPrice k A j B C a b) (fun i =>
      (q.annual.plate k a).product (q.annual.plate j b) i (A i) (B i) (C i)) :=
  (z.show_rect (D.display z ha) (E.display z hb)).map (link M A B C)

abbrev pushW (h : Holders p) {X : Battery M} (U : h.Cuts X) : h.Cuts X :=
  fun i => (tau (h i).width _).push (U i)

lemma Setup.show_pushW (z : q.Setup) (f : h.Shows s.U U u) :
    h.Shows s.U (pushW h U) (fun i => ((p i).τ.app _).push (u i)) := by
  filter_upwards [z.sleeve, f] with i l e
  rw [← e.2.2, ← l.alpha]
  exact ⟨l.valid, e.1.sal_push _ e.2.1, e.1.push _ e.2.1⟩

end Calendar

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
