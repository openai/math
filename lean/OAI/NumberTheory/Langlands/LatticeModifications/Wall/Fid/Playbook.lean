module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.APIs
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Resolve

/-!
# A quick path to checking calibrated degrees

Given laws of intersection and availability of decompositions and cuts,
one can even use the glossary without reading the inductive recipes.
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
open _root_.CategoryTheory AG Space
open scoped Flume

variable [Flume] {R : Roster} {S : Shape R}

/-- Use with leaf calibration in Soundings. -/
structure Cutter {U : Space R.k} {G : GD U} {d} (μ : Cup.Degree G d) : Prop where
  laws : Cup.Laws μ μ.cup
  resolve {X : Space R.k} {H : GD X} {f : X ⟶ U} {n} :
    Cup.Stage G H f → DimLE X n → Resolved H n
  stage {X Y : Space R.k} {H : GD X} {I : GD Y} {f : X ⟶ U}
      {j : Y ⟶ X} {F : I.Map H j} :
    Cup.Stage G H f → Charted Y → ClosedImm j → Cup.Cart F →
      Cup.Stage G I (j ≫ f)

structure Playbook (C : Cadastre S) : Prop where
  raw (l : ℕ) [NeZero l] : Cutter (S.rawDegree l)
  screen {O : Layer S} {D : Setting R} [NeZero O.level] (r : Reading D O) {ν} :
    O.Valid → D.Balanced ν → Cutter (r.rate ν)
  formula {O : Layer S} {D : Setting R} {P : Payload R.k} {M : Farm O} {W : M.Skiff P}
      {r : Reading D O} {ν : D.Trace} {z : M.Crop} :
    Calibrated C r ν W z → D.Balanced ν →
    ∀ (i) (x : M.special.space.Pt) (_ : ptMap M.spIncl x = (z.row i).center)
      {θ} (_ : Oriented W θ) (ls) (_ : ls.length = z.dim),
      (r.rate ν).cup.app M.special.gd M.special.map ls
        (ECy.clip {x} (ECy.cap (eulerAt M.param.sec M.spIncl) (O.fdim z.dim) θ)) =
        z.dim.factorial * z.mass ls i

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
