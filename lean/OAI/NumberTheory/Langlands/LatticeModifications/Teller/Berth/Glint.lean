module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Push.Glints
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.Gangway
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneWitness
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RibRules

/-!
# A mark read at the probes of a live seed

With *any* chosen exposure identifications. For paid photography,
see `Deposit.Shard`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth

open PIT DG Wall _root_.CategoryTheory

variable {I D σ : Type} [AddCommGroup D] [Finite σ]
    {R : Roster} {S : Wall.Shape R} {Q : Counter S σ} {M : Machine I}
    (b : Berth M D Q)

variable (Y : Mint b.B.reader.heart) (Z : b.B.seeds.Rep (b.B.test.Rep Y.metal.C).Obj)

abbrev observe := b.B.test.observe Y.metal.C

abbrev Exposure :=
  (b.B.roll.post Y.up).Frame (Z.post (b.observe Y))

abbrev core (d : Q.E) :=
  (b.relief d).mark Y.metal.C

example (d : Q.E) (a : b.feasible) : (b.till a).mark d = b.core b.mint d := rfl

abbrev behind (d : Q.E) (p) :=
  b.B.edict.lean p (-b.bill d)

/-- Comparison data for glints at a berth; use the corresponding probe glint
(including sign isomorphisms). -/
structure Glint (d : Q.E) where
  leans : b.B.edict.Leans
  eff : b.B.edict.head.eff (b.bill d)
  probe : (b.relief d).Glint (leans.wind _) (leans.fly eff)

variable {b Y Z} {n : ℕ}

namespace On

lemma stocked (h : b.On n) : b.B.Stocked n :=
  h.polished.toStocked

lemma exposure [MintLaw] [RoofLaw] [CoinLaw] [CastLaw] (h : b.On n) :
    Nonempty (b.Exposure b.mint b.seed) :=
  h.stocked.correct.shadow b.B.reader.heart.master.toGood


lemma glint [Test.PushLaw] [ReliefAPI] (h : b.On n) (d) : Nonempty (b.Glint d) := by
  have w := ReliefAPI.bends h.bond.basic
  have e := h.bond.accord.eff d
  suffices Nonempty ((b.relief d).Glint _ (w.toLeans.fly e)) from
    ⟨⟨w.toLeans,e,this.some⟩⟩
  change Nonempty ((b.B.edict.relief (b.bill d)).Glint _ _)
  rw [w.relief e]
  exact (w.push e).has_glint

lemma label (h : b.On n) (d p) :
    Lab.qr (b.B.test.label (b.behind d p)) =
      Lab.qr (b.B.test.label p) + Q.desk.v d := by
  let v := p.val.tag
  change Lab.qr (b.B.edict.head.label (v.width + 0) (v.yaw + -b.bill d)) = _
  rw [h.bond.basic.heading.label_add, h.bond.accord.move,map_add]
  rfl

/-- A resolving tail. (Rich realizes *every* label and nonnegative rank.) -/
lemma tail (h : b.On n) (x d) :
    b.B.test.Tail (fun p => b.B.roll.live x p ∧ b.B.roll.live x (b.behind d p)) := by
  have t := h.stocked.toSetup.tail h.bond.basic.heading x
  refine t.and ?_
  obtain ⟨z,hz⟩ := t
  exact ⟨z - Q.desk.v d,fun p e => hz _ (by
    rwa [h.label,← sub_sub_eq_add_sub])⟩

end On

namespace Exposure

variable (u : b.Exposure Y Z) {x : b.B.seeds.Obj} {p q : b.B.edict.Packet}

abbrev window (l : b.B.roll.live x p) :
    ((b.observe Y).obj (Z.obj x)).obj p ≅ Y.up.obj (b.B.roll.obj x p) :=
  (u.vertex x).iso p l

theorem price [CastLaw] (h : b.On n) (l : b.B.roll.live x p) (r : b.B.roll.live x q) {f}
    (g : b.B.edict.program.Go false p.val q.val f) :
    ((b.observe Y).obj (Z.obj x)).map (b.B.edict.program.arrow p q f) ≫ (u.window r).hom =
      (u.window l).hom ≫
        Y.up.map (b.B.reader.map (b.B.plate x p.val) (b.B.plate x q.val) (b.B.packetMX x p q f)) := by
  rw [← h.stocked.cast.map x g l r]
  exact (u.vertex x).naturality _ l r

end Exposure

namespace Glint

variable {d} (g : b.Glint d) (u : b.Exposure Y Z)
    {x : b.B.seeds.Obj} {p : b.B.edict.Packet}

abbrev tilted (r : b.B.roll.live x (b.behind d p)) :
    ((b.observe Y).obj ((b.core Y d).obj (Z.obj x))).obj p ≅
      Y.up.obj (b.B.roll.obj x (b.behind d p)) :=
  (g.probe.sign _).app p ≪≫ u.window r

/-- *Any* exposure on the shadow of a berth and *any* glint.
Tilted window is built solely by precomposition with the glint,
natural in all representations.
**On every live pass** the mark's forward arrow is
exactly the billed value of the identity probe matrix. -/
theorem reveal [CastLaw] [Test.PushLaw] (h : b.On n)
    (l : b.B.roll.live x p) (r : b.B.roll.live x (b.behind d p)) :
    ((b.observe Y).map ((b.core Y d).arrow (Z.obj x))).app p ≫ (g.tilted u r).hom =
      (u.window l).hom ≫
        Y.up.map (b.B.reader.map (b.B.plate x p.val)
          (b.B.plate x (b.behind d p).val) (MX.id _ _)) := by
  change _ ≫ (g.probe.sign _).hom.app p ≫ _ = _
  rw [← Category.assoc]
  refine (congrArg (fun f => f ≫ (u.window r).hom) (g.probe.mark (Z.obj x) p)).trans ?_
  refine (u.price h l r (g.leans.slide g.eff)).trans ?_
  rw [Playbill.packetMX,MX.wl_id]
  rfl

variable {η : g.leans.wind (-b.bill d) ⟶ 𝟭 _}
    {e : (b.core Y d).T ≅ (b.B.test.Rep Y.metal.C).eta}

/-- Variant for a return leg, any approved probe matrix lifting a unit η. -/
theorem reflect [CastLaw] (h : b.On n)
    (z : g.probe.Returns η e)
    (l : b.B.roll.live x p) (r : b.B.roll.live x (b.behind d p))
    {f} (k : b.B.edict.program.Go false (b.behind d p).val p.val f)
    (i : η.app p = b.B.edict.program.arrow (b.behind d p) p f) :
    ((b.observe Y).map (atV e.hom (Z.obj x))).app p ≫ (u.window l).hom =
      (g.tilted u r).hom ≫
        Y.up.map (b.B.reader.map (b.B.plate x (b.behind d p).val)
          (b.B.plate x p.val) (b.B.packetMX x (b.behind d p) p f)) := by
  refine (congrArg (fun f => f ≫ (u.window l).hom) (g.probe.unmark z (Z.obj x) p)).trans ?_
  refine (Category.assoc ..).trans ?_
  rw [i]
  refine (congrArg (fun f => (g.probe.sign (Z.obj x)).hom.app p ≫ f)
    (u.price h r l k)).trans ?_
  exact (Category.assoc ..).symm

end Glint
end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Berth
