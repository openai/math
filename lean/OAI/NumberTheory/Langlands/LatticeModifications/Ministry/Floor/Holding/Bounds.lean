module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Holding
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Receipt
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Frame.Current
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Slices
import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Arena.Padded

/-!
# Bounds for a held month

Price comparisons and depth, on slices of the year.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian Peak _root_.OAI.NumberTheory.Langlands.LatticeModifications.Lab Wall
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L}
variable {r : Roster} {B : Wall.Shape r} {v : Arena B M}

namespace Floor.Holding

variable {Q : Floor v.wheel h e} {paint : Worth.Paint S v.wheel}
  {f : Frame Ω v.turret} {θ : e.O.Prices v.m.Q} {k : v.Pick} {u : e.O.Sale}
variable (a : Q.Holding paint f θ k u)

include a

lemma ready : (Q.month paint f θ k u).q.Ready where
  toValid := a.profit.valid
  sound := a.profit.usable.sound
  good := .of_forall fun y => by
    have p := (a.operating.aboard.furnished y.2).toGood
    refine ⟨p.rich,?_,p.wr,p.flat⟩
    have b := p.unit_pos
    unfold Lamp.unit Lamp.ν at b ⊢
    exact mul_pos (Lamp.pos _) (pos_of_mul_pos_right b (Lamp.pos _).le)

lemma label_valid (d c) : e.O.Valid (Q.label (rate θ d) c) := by
  cases c
  · exact a.rate_valid d
  · exact (a.rate_valid d).shift a.paid.eagle.usable.sound
      (zero_le_one.trans a.operating.scaled.width)

lemma relaxed {d d' : v.Yaw} (l : v.head.relax d d') (c) :
    Q.label (rate θ d'.2) c ≤ Q.label (rate θ d.2) c := by
  obtain ⟨_,_,p⟩ := a.calibrated
  have z := p.tiler.nonneg.mpr (.eff l.2)
  rw [Prod.snd_sub,map_sub,map_sub,map_sub] at z
  have r : rate θ d'.2 ≤ rate θ d.2 := sub_nonneg.mp z
  cases c
  · exact r
  · exact fun x => add_le_add (r x) le_rfl

variable [PrintingKit]

lemma paidSlice {w : Qty} {Y m} (z : OrdMark v.wide w Y m) :
    ∀ᶠ t in v.U.f, PaidPage v.wheel (Y ∘ Prod.mk t) (m ∘ Prod.mk t) :=
  (Slices.ord a.operating.aboard.pad a.operating.gates.pad a.operating.aboard.trim z).mono
    fun _ => PaidPage.ord

lemma paidPost {j Y m} (z : (Q.month paint f θ k u).q.Post j Y m) :
    ∀ᶠ t in v.U.f, PaidPage v.wheel (Y ∘ Prod.mk t) (m ∘ Prod.mk t) :=
  z.mark.elim fun _ => a.paidSlice

omit [PrintingKit] in
lemma settle_st {m : v.Years → Marker} {X : Battery v.machine}
    {b d : ∀ y, ((Q.envelope f θ).lamp k y).Cut (X y)}
    (h' : ∀ᶠ t in v.U.f, Settled v.wheel h (m ∘ Prod.mk t)
      (X := fun i => X (t,i)) (fun i => b (t,i)) (fun i => d (t,i))) :
    Ble v.st ((Q.envelope f θ).lamp k) m b d := by
  have p : Ble v.wide ((Q.envelope f θ).lamp k) m b d :=
    settle_ble (w := f.leaf e paint k) (X := X) (a := b) (b := d) a.profit.valid h'
  exact p

lemma anti {w : Qty} {d d' : v.Yaw} (z : v.m.zone w d) (z' : v.m.zone w d')
    (l : v.head.relax d d') (c) :
    OrdLE v.st w (((Q.envelope f θ).office k).duo.cut d c)
      (((Q.envelope f θ).office k).duo.cut d' c) := by
  intro Y m o
  have i : ∀ᶠ t in v.U.f, Drift.seq d'.1.drift t ≤ Drift.seq d.1.drift t :=
    l.1.mono fun _ => sub_nonneg.mp
  refine a.settle_st (X := fun y => M.V y.2 (Y y)) ?_
  filter_upwards [a.frame.le k a.paid.eagle i (a.relaxed l c),
    a.frame.small k a.paid.eagle (aperture z) (a.label_valid d.2 c),
    a.frame.small k a.paid.eagle (aperture z') (a.label_valid d'.2 c),
    a.paidSlice (Arena.widen_ord o)] with t le b b' o
  exact a.operating.anti o b b' le

lemma valid : (Q.month paint f θ k u).Valid where
  tiler := a.tiler
  mix := a.profit.usable.mix
  shape _ _ := a.pigment _
  active _ := Iff.rfl
  wide := a.wide
  high _ _ := rfl
  low _ _ := rfl
  anti := a.anti
  ready := a.ready
  deep j b hj hb := by
    classical
    have asks t := a.operating.scaled.depth (a := f.current k j b t)
    let n t := if h : SmallFee (f.current k j b t) then (asks t h).choose else 0
    refine ⟨n,fun Y m o => settle a.profit.valid ?_⟩
    filter_upwards [a.frame.small (a := b) k a.paid.eagle hj ⟨hb.mem,hb.nonneg⟩,
      a.paidPost o] with t h o
    have l : ∀ x, f.current k j b t x ≤ n t * Q.W := by
      rw [show n t = _ from dite_eq_left h]
      exact (asks t h).choose_spec
    exact a.operating.deep o h l
  layer j b hj hb x y :=
    ((a.frame.tends j).eventually (a.stable.coupon hj b ⟨hb.mem,hb.nonneg⟩)).mono
      fun t h => h (f.spot k t) x y

end Floor.Holding
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
