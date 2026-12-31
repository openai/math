module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Mark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reservoir.Wellspring
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.VaultAPI

/-!
Reader-facing goals for vertical calibration.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open AG Space _root_.CategoryTheory
open scoped Flume

variable [Flume] {R : Roster} {S : Shape R}

/-- Formula for arbitrary intersection via the layer tax. -/
structure RateFormula (C : Cadastre S) : Prop where
  facts {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) {ν} :
    O.Valid → D.Balanced ν → RecipeFacts C r ν
  formula {D : Setting R} {O : Layer S} [NeZero O.level] (r : Reading D O) {ν}
    {X : Space R.k} {H : GD X} {f : X ⟶ O.sp} {n} (z : ECy X n) (ls : List H.lineR) :
    O.Valid → D.Balanced ν → Present n H f →
    n = S.overhead O.level + ls.length → (∀ x ∈ ls, x ∈ Cup.port H) →
    Computes C r ν H f z ls ((r.rate ν).cup.app H f ls z)

/-- Which crops are calibrated (by the given criterion for a framing). -/
structure Certified (C : Cadastre S) : Prop where
  rate : RateFormula C
  /-- Any model with a properly realized total orientation (payload allowed). -/
  model {O : Layer S} {P : Payload R.k} {M : Farm O} {W : M.Skiff P} {D : Setting R}
    (r : Reading D O) {ν : D.Trace} :
    W.Valid → M.special.gd.Tiled → D.Balanced ν →
    Calibrated C r ν W (W.revenue (r.rate ν))
  /-- The ordinary ledgers. -/
  belt {A : Ordnance S} (h : A.Armed) (h' : A.Forge) {ν} (hν : A.D.Balanced ν) (X : A.Rig) :
    Calibrated C X.r ν X.M.skiff ((A.belt ν).crop X)
  /-- The peak ledgers. -/
  vault {A : Ordnance S} {f} {F : A.Fort f} (h : F.Vetted) {ν} (hν : A.D.Balanced ν) (i) :
    Calibrated C (F.X i).r ν (F.X i).skiff ((F.vault ν).crop i)
  /-- Any accepted Epoch. -/
  epoch {A : Ordnance S} {r : Reservoir} (h : Reservoir.wellspring.Fits r)
    {e : A.Epoch} {ν} (he : r.accept ν e) (X : A.Rig) :
    Calibrated C X.r ν X.M.skiff (e.ledger.crop X)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
