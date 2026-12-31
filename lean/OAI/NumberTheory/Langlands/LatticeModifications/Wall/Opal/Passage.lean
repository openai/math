module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Duet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallLand
public import OAI.NumberTheory.Langlands.AG.API
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Model.AirDay

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications
namespace Wall.Opal

open _root_.CategoryTheory AG Space Ordnance

variable {R : Roster} {S : Shape R} {A B : Ordnance S}

/-- Relaying on rigs; note reading the earlier rig, not just agreeing on a recipe's terms. -/
structure Passage (e : ℕ+) (X : (A.usingLabels B.D).Rig) (Y : B.Rig)
    extends Relay X.cell Y.cell where
  ram : m.layer.e = e
  reads : m.layer.Reads Y.r X.r

namespace Passage

variable {e : ℕ+} {X X' : (A.usingLabels B.D).Rig} {Y Y' : B.Rig}
  (p : Passage e X Y)

def pre (a : (A.usingLabels B.D).Body) (f : X'.Arrow X) :
    Passage e X' Y :=
  ⟨(Relay.arrow a f.cell).trans p.toRelay, by
    change p.m.layer.e * f.map.layer.e = e
    rw [p.ram,f.unit,mul_one], p.reads.trans f.reads⟩

def post (b : B.Body) (f : Y.Arrow Y') :
    Passage e X Y' :=
  ⟨p.toRelay.trans (Relay.arrow b f.cell), by
    change f.map.layer.e * p.m.layer.e = e
    rw [p.ram,f.unit,one_mul], f.reads.trans p.reads⟩

variable [LandAPI S] [ChartedAPI R.k] [ScanAPI R]

lemma eq_map (n : Y.M.Map X.M) (h : n.layer.e = e) (k : n.layer.Reads Y.r X.r) :
    p.m = n :=
  X.nice.toValid.uniq_rise Y.nice.toValid
    (p.reads.uniq k Y.cell.holds.valid X.cell.holds.valid (p.ram.trans h.symm))

lemma unique (b : B.Body) (q : Passage e X Y) : p = q := by
  have := Relay.ext b (p.eq_map q.m q.ram q.reads)
  cases p; cases q; cases this; rfl

variable (a : (A.usingLabels B.D).Body) (b : B.Body)
  {r : Reed S} {U : (A.usingLabels B.D).Cell r.layer} {V : B.Cell r.layer}
  (g : Gem e U V) {i : U.Arrow X.cell} {j : V.Arrow Y.cell} {s : Scan B.D r}

/-- Coherence with both activations of the same selector, one through
the gem. Equality includes the model map and the fee pull. -/
theorem square (v : r.Valid) (hi : Turns (A := A.usingLabels B.D) s i) (hj : Turns s j) :
    (Relay.arrow a i).trans p.toRelay = g.relay.trans (Relay.arrow b j) := by
  refine Relay.ext b (U.nice.toValid.uniq_rise Y.nice.toValid ?_)
  let m := p.m.layer.trans i.layer
  let n := j.layer.trans g.m.layer
  show m = n
  have hm : (m.reed.trans (.down r)).Reads Y.r.scan s :=
    Reed.Map.Reads.trans (f := p.m.layer.reed) (p := Y.r.scan) (q := X.r.scan) p.reads hi
  have hn : (n.reed.trans (.down r)).Reads Y.r.scan s := by
    intro L _ x d
    change r.openDry.app (g.m.layer.sp.app (j.layer.sp.app _)) = _
    rw [g.identity]
    exact hj x d
  refine Layer.Map.ext_of_sp U.holds.valid ?_ ?_
  · change p.m.layer.e * i.layer.e = j.layer.e * g.m.layer.e
    rw [p.ram,i.unit,j.unit,g.ram,mul_one,one_mul]
  · have eq := ScanAPI.unique (X := Y.screen) Y.cell.holds.valid v hm hn
    have : m.sp ≫ r.openDry = n.sp ≫ r.openDry := congrArg Reed.Map.f eq
    rw [cancel_mono] at this
    unfold Layer.Map.reed
    congr

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Opal.Passage
