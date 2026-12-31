module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Manifest
public import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.WarmYear
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Postage
import OAI.NumberTheory.Langlands.LatticeModifications.Ministry.Floor.Delivery
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-!
# Moving cargo

Unary agents work with the stencils for pose fees because these use
cargo fees. After extending live unary fees and charging them in a depot,
we transfer the raw reports of the earning action. Sieve and display
then give pushforward and pullback on the joint stage.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Ministry

open Filter PIT Supply Custodian
open scoped Ac _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p}
variable {s : Spire l} {Ω : Worth.Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {r : PIT.Station I} {h : Holders L}


open Holders
open Pillar (Annual Button)

variable {A B Y : I → Tokens} {m : I → Marker} {k l' : Qty}

set_option backward.isDefEq.respectTransparency.types false in
omit [Field F] [NumberField F] in
private lemma thicker {U : UFrame I} {c : Pillar.Cash U}
    {X : Battery M} {P Q : h.Cuts X} (a : h.Thick c P) (l : c.Light P Q) :
    h.Thick c Q := by
  obtain ⟨b, b0, t⟩ := a
  exact ⟨b, b0, t.trans l⟩

set_option backward.isDefEq.respectTransparency.types false in
omit [Field F] [NumberField F] in
private lemma hear {U : UFrame I} {c : Pillar.Cash U}
    {P Q R S : h.Panel} {E : Battery M} {f : StepOp Y E}
    (l : h.Listens c A B f P Q) (v : h.Valid U) (u : RankOne M U E)
    (a : c.Light (P.on A) (R.on A))
    (b : c.Light (Q.on B) (S.on B)) (b' : c.Light (S.on B) (Q.on B)) :
    h.Listens c A B f R S where
  thick := thicker l.thick (light_wr v u a)
  target := thicker l.target (light_wr v u b)
  pull t ht := (light_check _ (light_push (light_wr v u b') t)).trans
    ((l.pull t ht).trans (light_push (light_wr v u a) t))

namespace Floor
namespace Vetted

variable {Q : Floor r h e} {allows : Province l → Prop}
  {d : Bool} {x : Button M Y} {δ : S.clock.Pigment → ℝ} {b : e.P.O.Fee}

variable (v : Q.Vetted allows)
include v
variable [PeriodKit]

lemma rank (w : Q.Agent d x δ b) : RankOne M r.U (carriers x) :=
  (w.license (PeriodKit.sound (v.paid.good d))).earns.rank

variable [PrintingKit]

lemma base (w : Q.Agent d x δ b)
    (za : OrdMark (wing r s d) k A m) (zb : OrdMark (wing r s d) l' B m)
    (r' : Annual.Later (wing r s d) A Y B m) :
    h.Delivers (h.cash (wing r s d) m) A B (mover x) ⊤ (Q.view d (localFee e b)) := by
  have dep := v.bonus.depots v.paid.toBasic d
  have lic := w.license (PeriodKit.sound dep.good)
  have k := dep.good.warm v.paid.deep
  have g := k.base lic.earns (k.post za) (k.post zb) r' w.valid
  exact g.raise v.paid.valid (v.rank w) (v.agree dep w.valid (.ord zb)).2

lemma transport (w : Q.Agent d x δ b)
    (za : OrdMark (wing r s d) k A m) (zb : OrdMark (wing r s d) l' B m)
    (r' : Annual.Later (wing r s d) A Y B m)
    {f} (c : Q.Cargo d f) :
    h.Delivers (h.cash (wing r s d) m) A B (mover x) (Q.view d f) (Q.view d (f + localFee e b)) ∧
    h.Listens (h.cash (wing r s d) m) A B (mover x) (Q.view d f) (Q.view d (f + localFee e b)) := by
  obtain ⟨P, u, dep, g, a, ha, rfl⟩ := c
  obtain ⟨b', hb', e'⟩ := g δ b w.live
  rw [← show b' ∘ P.site s.q = localFee e b from e']
  have lic := w.hereditary v.paid v.bonus P u dep (PeriodKit.sound dep.good) b' hb' e'
  have hc := ha.add hb'.valid
  have k := dep.good.warm v.paid.deep
  have del := k.delivers lic.earns (k.post za) (k.post zb) r' ha hc
  have hear' := k.listens lic.earns.rank lic.detects (k.post za) (k.post zb) r' ha hc
  have s := v.agree dep ha (.ord za)
  have t := v.agree dep hc (.ord zb)
  have valid := v.paid.valid
  have rank := v.rank w
  exact ⟨(del.lower valid rank s.1).raise valid rank t.2,
    hear hear' valid rank s.2 t.2 t.1⟩

variable {a a' : s.Pair → ℝ} {t : ℕ → Stencil s.q.Pair s.q.Pair}

lemma walk (n : Q.Manifest d a b t) (ha' : SmallFee a')
    (eq : a' ⊔ e.toll d b = a + e.toll d b) (w : Q.Agent d x δ b)
    (za : OrdMark r k A m) (zb : OrdMark r l' B m) (r' : Annual.Later r A Y B m) :
    h.Delivers (h.cash r m) A B (mover x) (Q.tag a) (Q.tag a') ∧
    h.Reports (h.cash r m) A B (mover x) (Q.tag a) (Q.tag a') := by
  have p := v.operating.coupled d
  have pass := (v.bonus.print d).gross.passage p za zb (later_cat r') w.slots
  have wa := za.onSlots p.knobs {s.slot d}
  have wb := zb.onSlots p.knobs {s.slot d}
  have later := later_slots r' w.slots
  have hb := (v.cargo d w.valid).small
  have hsum := n.small.add (v.paid.toll w.valid d)
  have send (j) := v.transport w wa wb later (n.west j)
  have src := v.paid.charge (PrintingKit.ord za) n.small
  have tgt := v.paid.charge (PrintingKit.ord zb) ha'
  have rank := v.rank w
  have q := v.paid.toBasic
  constructor
  · refine pass.delivers rank src tgt n.good hb (n.source.entail q _ _ _ za.wild)
      ?_ (fun j => (send j).1)
    exact pass.tgt.joint.samples_lower hsum ha' (fun j => ((n.good j).shift hb).req _ _)
      (n.shifted.sample q _ _ _ zb.wild) (le_sup_left.trans (le_of_eq eq))
  · refine pass.reports rank src tgt n.good hb (n.source.sample q _ _ _ za.wild)
      ?_ (v.base w wa wb later) (fun j => (send j).2)
    have f : a' ⊔ (localFee e b) ∘ (Q.rawBook d).l = _ := eq
    rw [f]
    exact n.shifted.entail q _ _ _ zb.wild

lemma stages (n : Q.Manifest d a b t) (ha' : SmallFee a')
    (eq : a' ⊔ e.toll d b = a + e.toll d b)
    (w : Q.Agent d x δ b) : Q.Stages x a a' := by
  intro k l A B m za zb r'
  obtain ⟨y, z⟩ := v.walk n ha' eq w za zb r'
  have src := (v.paid.frames a).wr A (carriers x)
  have tgt := (v.paid.frames a').wr B (carriers x)
  let f := payment (mover x) A B
  exact ⟨(src.map f).ble tgt (delivers_iff.mp y), (tgt.comap f).ble src z⟩

lemma stages_sum (n : Q.Manifest d a b t) (w : Q.Agent d x δ b) :
    Q.Stages x a (a + e.toll d b) :=
  v.stages n (n.small.add (v.paid.toll w.valid d))
    (sup_eq_left.mpr (le_add_of_nonneg_left n.small.nonneg)) w

lemma paved (law : Worth.Detector r Q.D e Q.Z allows) : Q.Paved where
  toll d _ _ _ _ _ w ha := by
    obtain ⟨_, n⟩ := v.manifest_toll d ha w.valid
    exact v.stages_sum n w
  pair d _ _ _ b a _ w ha hz := by
    rw [show e.toll d (a + b) = e.toll d a + e.toll d b from rfl, add_right_comm]
    obtain ⟨_, n⟩ := v.manifest_pair d ha hz w.valid
    exact v.stages_sum n w
  coupon d _ _ _ _ hb hj hz hz' := by
    filter_upwards [v.manifest_coupon law hj hz d hb, v.small_coupon hj hz',
      v.paid.eagle.coupon_via hj hz.mem hb d] with nj m small add a Y x w
    obtain ⟨_, n⟩ := m a
    exact v.stages n (small a) (add a) w

end Vetted
end Floor
end OAI.NumberTheory.Langlands.LatticeModifications.Ministry
