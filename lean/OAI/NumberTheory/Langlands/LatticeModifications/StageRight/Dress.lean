module

public import OAI.NumberTheory.Langlands.LatticeModifications.StageRight.Paint
public import OAI.NumberTheory.Langlands.Price.Factor
import OAI.NumberTheory.Langlands.StageRightFocus
import OAI.NumberTheory.Langlands.LatticeModifications.Carnival
import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Valid.StudioFactor
import OAI.NumberTheory.Langlands.ClientDance
import OAI.NumberTheory.Langlands.LatticeModifications.Windrow.Blow

/-! # Producing the performance -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.StageRight
open DG _root_.CategoryTheory Windrow
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

private lemma compatible
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {A : Ac.{0}} [Tensor A] (u : Performance C A) (t : Play D A)
    (h : t.orch.Sound) {i : Enh C D}
    (b : u.data.Bridge t.concert.data (acFunctor i.h)) :
    ∃ p : Follows t i u.action, ∀ x a, p.move x a = (b.square a).cmp.app x :=
  ⟨b.modData u.sound h,fun _ _ => rfl⟩

variable [Db.Law]
    {A : Ac.{0}} [Tensor A] [Abel A] [Measured A]
    {S : Store} {W : Stock A S}
    {ι : Type} {U : Studio ι} {J : Graph} {j : J.Map U.seed}
    {L : Lab ι} {m : Seal.Mode}

variable {f : Floor W} {c : Load W j} (s : c.rig.Start L m) (k : Key f.zoom)

local notation "G" => Rig.gauge c.rig L m
local notation "V" => Scene.sec (U.stage L) m
local notation "Y" => Scene.gen (U.stage L) m
local notation "X" => Graph.Rep.pre Y j
local notation "I" => acFunctor (DGCat.Obj.h (DMap.rep (Studio.Gauge.look G)))
local notation "B" => Active.Vault.bank f.vault c.bank
local notation "H" => k.posted U.test

structure Player.Built {s : c.rig.Start L m} {k : Key f.zoom}
    (P : Player s k) : Prop where
  enough : Enough c L m
  inner (a) : (U.stage L).Inner m (P.showpiece.actor a)
  attested : Attested _ _ P.showpiece P.compare
  halo : ∃ w : Halo X I (k.stage U.test).data, (dress s k).Records (z := f.zip) B w ∧
    ∀ x a, (I).Near (P.compare.move ((X).seat x) a) (w.via x a)

namespace Enough

variable [CanvasLaw] (e : Enough c L m)

include s e in
omit [CanvasLaw] in
lemma ink : (G).ink.Good 1 :=
  s.tails.toGood.withView e.good.scale

abbrev bill :=
  (U.test.venue (G).Y.metal.price (e.valid.choose_spec.priced (e.ink s)).feasible).P.price

lemma bills_clear : L.Clear m (e.bill s) := fun _ hz =>
  m.complete ((e.valid.choose_spec.priced (e.ink s)).complete (e.valid.choose_spec.inside hz))

lemma runs : (U.stage L).Runs m (e.bill s) 1 (G).look :=
  (e.valid.choose_spec.look m (e.ink s)).shows

lemma scales {z} (hz : z ∈ L.tube) (a) :
    (e.bill s z).Factor (e.bill s z) ((H).obj a).ob (len A a) :=
  e.valid.choose_spec.post_factor s.tails.metal hz (k.factor a)

lemma access (a) : L.Access (e.bill s) (e.bill s) ((H).obj a) :=
  Windrow.access fun _ h => e.scales s k h a

include e in
lemma factor (P : Player s k) {z} (hz : z ∈ L.tube) (a) :
    ((V).P.price z).Factor ((V).P.price z) (P.showpiece.actor a).ob (len A a) :=
  (e.scales s k hz a).desc (e.runs s hz) fun x =>
    let i := (P.compare.move x a).symm
    ⟨i.hom,i.inv,i.hom_inv,i.inv_hom⟩

include e

omit [Db.Law] in
lemma acoustic : (U.stage L).Acoustic m :=
  e.valid.choose_spec.acoustic _

theorem build : ∃ P : Player s k, P.Built := by
  have t := (e.troupe s k).ready
  obtain ⟨w,h⟩ := t.exists_records
  obtain ⟨u,b,q,n⟩ := e.acoustic.sparse_spotlight (e.bills_clear s) (e.runs s) e.rs
    (fun a => by
      change L.Access _ _ ((H).concert.actor a)
      rw [Play.concert_actor]
      exact e.access s k a)
    (t.halo h) t.laws
  obtain ⟨m₀,w₀⟩ := compatible u H (k.coherent.post _) (i := (G).look.rep) b
  have small (x a) : ∃ y, Nonempty (IsoA ((Y).seat y) (u.action ((Y).seat x) a)) := by
    obtain ⟨z,i,_⟩ := e.rs.cover x
    obtain ⟨p,_⟩ := n z a
    exact ⟨_, ⟨p.symm.trans ((u.action.right a).iso (acIso i))⟩⟩
  obtain ⟨m₁,a,w₁⟩ := Windrow.attest e.acoustic q (e.access s k) (e.bills_clear s)
    (Lab.Access.shows (e.runs s)) ((fromMod m₀).card Y small (fun _ => fromMod_laws ..))
  refine ⟨⟨u,m₁⟩,e,q,a,w,h,fun x b => ?_⟩
  have eqn : m₁.move ((X).seat x) b = m₀.move ((X).seat x) b := w₁ _ b
  change (I).Near (m₁.move ((X).seat x) b) (w.via x b)
  rw [eqn, w₀]
  exact n x b

end Enough
end OAI.NumberTheory.Langlands.LatticeModifications.StageRight
