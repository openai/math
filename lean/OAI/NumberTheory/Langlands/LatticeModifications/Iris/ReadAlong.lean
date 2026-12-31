module
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Filament
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Node
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.BobbinUse
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.YearPrint

/-!
# Reading along a filament
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris
open Custodian PIT Pillar Supply Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I} {p : Lamps M}
  {h : Holders p} {s : Station I} {A : Atlas s h}
variable {F G : Filament I} {m : I → Marker} {S T : Finset ℕ}
variable {Z : Type*}


namespace Duet

variable (d : Duet s S T F G m)
include d

lemma red (k : Bisects s S T) : (F.pair G m).Red s :=
  Amber.join (m := m) k (by rw [d.left]; exact d.west)
    (by rw [d.right]; exact d.east) d.marker d.gate

lemma cat (k : Bisects s S T) :
    ∀ᶠ i in s.U.f, CatWords (F.a i) (G.a i) ((F.pair G m).a i) :=
  (d.west.toNode.disjoint d.east.toNode k.disjoint).mono fun _ hi => ⟨hi,rfl⟩

end Duet

lemma Filament.Red.here (f : F.Red s) :
    Tendsto (fun i => s.here (F.a i).width) s.U.f (𝓝 (s.here F.x)) := by
  have : Continuous (fun x : ℚ => (x : ℝ)) := by fun_prop
  exact tendsto_pi_nhds.mpr fun c => this.continuousAt.tendsto.comp
    (tendsto_pi_nhds.mp f.approaches.tendsto c)

namespace Atlas.Valid

variable (k : A.Valid)
include k

lemma restrict (S : Finset ℕ) : (A.restrict S).Valid :=
  ⟨k.instruments, k.printing.onSlots _, k.pad, k.trim⟩

lemma ord (f : F.Red s) : OrdMark s F.x F.a F.m :=
  ⟨f.toNode.to_mark k.pad k.trim, f.plain⟩

lemma unit (b : Bisects s S T) (d : Duet s S T F G m) :
    (A.wire F * A.wire G).unit =ᶠ[s.U.f] s.unit m := by
  have t := (k.ord (d.red b)).toMark.unit_split (m := m) b
  rw [d.left, d.right] at t
  exact t.mono fun _ hi => hi.symm

variable [PrintingKit]

lemma plain (f : F.Red s) : PlainPage s F.a :=
  PrintingKit.ord (k.ord f)

lemma reads (f : F.Red s) : A.Reads F.a (s.here F.x) :=
  ⟨k.printing.page (k.plain f),
   (PrintingKit.claims k.printing).width (k.plain f) f.here⟩

lemma readable {z : Booklet h A.b Z} (hz : A.Imprint z) (f : F.Red s)
    {X : Cord A.d} {w : Bobbin X F.a} (i : w.Iso) (u : X.unit =ᶠ[s.U.f] s.unit F.m) :
    A.Readable z w (s.here F.x) := by
  refine ⟨⟨k.instruments.ready, i, hz.uses k.printing (k.plain f), ?_⟩, k.reads f⟩
  filter_upwards [u, hz.coin_mark k.printing (.ord (k.ord f))] with j hj cj
  rw [hj, cj, Holders.cash_unit, ← mul_assoc, ← div_eq_inv_mul]

lemma bob {z : Booklet h A.b Z} (hz : A.Imprint z) (f : F.Red s) :
    A.Readable z (A.bob F) (s.here F.x) :=
  k.readable hz f (straight_iso _) .rfl

end Atlas.Valid

private lemma iso_move {C : Ac} {X Y X' Y' : C} {a : Mor X Y} {b : Mor X' Y'}
    (k : ArrowEq a b) : b.IsIso → a.IsIso := by
  cases k; exact id

lemma Duet.merges [PrintingKit] (d : Duet s S T F G m) (k : A.Valid) (b : Bisects s S T) :
    Merges A.b A.D.epoch F.a G.a (F.pair G m).a :=
  k.printing.merges (k.plain (d.red b)) (d.cat b)
    ((k.restrict S).printing.frozen ((k.restrict S).plain d.west))
    ((k.restrict T).printing.frozen ((k.restrict T).plain d.east))

lemma Atlas.fee_pay (z : Booklet h A.b Z) (a : Z → ℝ) :
    (A.fee z F).pay a = (z.panel A.D.epoch a).on F.a :=
  straight_pay _ id a

namespace Atlas.Split

variable [PrintingKit] {x y : Booklet h A.b Z} {z : Booklet h A.b (Z × Z)}
variable (b : A.Split S T x y z) (k : A.Valid) (d : Duet s S T F G m)
include b k d

local notation "C" => Filament.a (Filament.pair F G m)

lemma sq :
    ∀ᶠ t in s.U.f, (x.reg A.D.epoch F.a t).Square (y.reg A.D.epoch G.a t)
      (z.reg A.D.epoch C t) (A.b.mul (F.a t).pay (G.a t).pay (C t).pay)
      Prod.fst Prod.snd := by
  filter_upwards [b.square, d.cat b.bisects, ((k.restrict S).reads d.west).page,
    ((k.restrict T).reads d.east).page, (k.reads (d.red b.bisects)).page]
    with t hi c f g h using hi _ _ _ f g h c.pay

lemma iso : (A.stitch F G).Iso := by
  refine A.D.epoch.eventually_iff.mpr ?_
  filter_upwards [d.merges k b.bisects, b.sq k d] with t ht kt
  filter_upwards [ht, kt.iso] with i hi ki using iso_move hi ki

lemma stitch : A.Readable z (A.stitch F G) (s.here (F.x + G.x)) :=
  k.readable b.joint (d.red b.bisects) (b.iso k d) (k.unit b.bisects d)

lemma rect {a c : Z → ℝ} {P : Receipt h F.a} {Q : Receipt h G.a}
    (hp : x.Charges A.D.epoch F.a a P)
    (hq : y.Charges A.D.epoch G.a c Q) :
    (A.stitch F G).Charges z A.D.epoch (Tariff.toll a c)
      ((A.wire F).rect (A.wire G) P Q) :=
  (d.merges k b.bisects).product (b.stitch k d).use (b.sq k d) hp hq

lemma rect_pay {a c : Z → ℝ} (ha : Fair a) (hc : Fair c) :
    (A.stitch F G).Charges z A.D.epoch (Tariff.toll a c)
      ((A.wire F).rect (A.wire G) ((A.fee x F).pay a) ((A.fee y G).pay c)) := by
  rw [Atlas.fee_pay, Atlas.fee_pay]
  exact b.rect k d
    (((k.restrict S).bob b.west d.west).use.panel ha.smallFee)
    (((k.restrict T).bob b.east d.east).use.panel hc.smallFee)

lemma equalizes : (A.fee x F).Equalizes (A.fee y G) (A.joint z F G) := by
  intro a c ha hc
  have hp := b.rect_pay k d ha hc
  exact (b.stitch k d).close hp ((b.stitch k d).pay id (f := Tariff.toll a c) hp.paid.small)

end Atlas.Split
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
