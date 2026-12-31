module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Center
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Dew
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.LamplightTracks

/-!
# Transfers of the earlier-chamber type.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape
variable {R : Roster} {D : Setting R} {b : Bar R}
  {S : Shape R} {O : Layer S} {T : Trait S} {M : Model O T}
  {p : Scan D O.reed} {r : Ray S b} {d : D.Stone}

open Ordnance
variable {O' : Layer S} {N : Model O' T}

set_option backward.isDefEq.respectTransparency.types false in
lemma Here.map {q : Scan D O'.reed} {x} (h : Here M p r d x)
    (f : M.Map N) (unit : f.layer.e = 1) (e : f.layer.reed.Reads p q) :
    Here N q r d (f.map.app x) where
  time := by
    change O'.t.app _ = _
    rw [← comp_app f.map,f.over,comp_app,f.layer.t,unit,R.ram_one]
    exact h.time
  data := by
    rw [← comp_app f.map,f.over,comp_app,f.layer.base,h.data,S.forget_forget]
  pick := by
    rw [← comp_app f.map,f.over,comp_app,← f.layer.map.naturality,h.pick]
    exact congrArg Subtype.val (e r.i d)

variable [ChartedAPI R.k] {A : Ordnance S}

lemma arrow {X : A.Cell O} {Y : A.Cell O'}
    {q : Scan D O'.reed} (a : X.Arrow Y) (e : a.layer.reed.Reads q p) :
    Traces Y.M X.M q p Eq a.transplant.fee := by
  rintro b r _ _ x y rfl h k d
  obtain rfl := k.uniq X.nice.toValid (h.map a.map a.unit e)
  exact VDivR.eval_pull b.v h.nz a.farmMap.gdMap a.farmMap.away d

lemma slip {X Y : A.Rig} (a : X.Arrow Y) :
    Traces Y.M X.M Y.r.scan X.r.scan Eq a.transplant.fee :=
  arrow a.cell a.reads

variable {u v : Reed S} {X : A.Cell u.layer} {s : Scan A.D u}

lemma tracks {Y : A.Cell v.layer} {t : Scan A.D v}
    {f : v.Map u} (e : f.Reads t s) {a : X.Arrow Y} (h : a.Tracks f) :
    Traces Y.M X.M (dew t) (dew s) Eq a.transplant.fee := by
  refine arrow a ?_
  intro C _ i d
  apply u.dry_injective
  rw [dry_pick]
  change u.openDry.app (a.layer.sp.app _) = _
  rw [← comp_app,h,comp_app]
  change f.f.app (v.dry _) = _
  rw [dry_pick]
  exact e i d

lemma turns {Y : A.Rig} {a : X.Arrow Y.cell} (e : Turns s a) :
    Traces Y.M X.M Y.r.scan (dew s) Eq a.transplant.fee := by
  refine arrow a ?_
  intro C _ i d
  apply u.dry_injective
  rw [dry_pick]
  exact e i d

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
