module

public import OAI.NumberTheory.Langlands.Plaque
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Leaf
public import OAI.NumberTheory.Langlands.AG.Space.Lift
public import OAI.NumberTheory.Langlands.AG.QC.IsIsoOf
public import OAI.NumberTheory.Langlands.AG.Grass.Pre

/-!
# Slicing and inserting centers with auxiliary factors
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox

open Set _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R} (c : S.Center)

/-- Plain change of coordinate packaging; the identity from finitely
supported vectors to vectors. -/
def clipBasis (d : ℕ) :
    QC.free (pt R.k) (Fin d) ≅ QC.column (pt R.k) (Fin d) :=
  QC.isoOfEquiv (fun _ => Finsupp.linearEquivFunOnFinite ..) (by intros; rfl)

def sashMap (u : c.profile.Aux) :
    c.loft ⟶ ProjSpace (pt R.k) (Fin (c.profile.dim u + 1)) :=
  c.profile.castDress c.a R.k ≫ pi.π _ u ≫ (c.profile.sashIso R.k u).hom ≫
    (Grass.congr 1 (clipBasis _)).inv

open Shape.Center

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E] {c}

/-- Map to all auxiliary factors (unary tuple). -/
def clipMarker {z : c.Quill} (s : c.Shoot (c.pleat z)) [s.X.IsPerfect R.p] :
    s.X ⟶ S.auxiliary :=
  let col : ∀ j (u : (S.profile j).Aux), s.X ⟶ S.auxSlot ⟨j,u⟩ :=
    c.unary (fun u => perfection.homLift R.p (s.toCenter ≫ (c.trim z).ι ≫ sashMap c u))
  pi.lift (fun j => col j.1 j.2)

def clipBare [S.NoAux] (s : c.Shoot (𝟙 _)) : s.X ⟶ S.auxiliary :=
  pi.lift (fun j => ((c.isEmpty_aux).false j).elim)

variable {Y : Space R.k} {g : Y ⟶ c.carpet}
  [MarkerOrientation R.p R.k R.n R.E] [ChainOrientation R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E]

open Classical

structure Clipped (s : c.Shoot g) (q : s.X ⟶ S.auxiliary)
    (power : Ray S c.i → A Y) (coeff : Ray S c.i → Op s.X.toPt) : Prop where
  power_eq (e) : A.pull q (S.trimPower c.i e.exp) = A.pull s.toCenter (power e)
  entry {a} (b : s.X ⟶ bounded R.p R.k R.σ c.profile.word a) (hb : BProper b) :
    BProper (prod.lift b q) ∧
    assemble (fun e => (coeff e).post b rfl) = s.orient.post (prod.lift b q) rfl
  slice (L : SlotLevel c.profile.word) {ζ} (u : s.Leaf L.range ζ)
      (x : S.Scroll c.i L.a) (e : Ray S c.i) :
    let sq := pb.isPullback (mark L) (prod.lift u.port q)
    let j := sq.lift (prod.lift u.sheet q) (𝟙 s.X) rfl
    BRep (mark L) ∧ OpenImm j ∧
    s.period u x (power e) =
      spot (s.orient.integral (((interpret L (Pi.single e x)).base sq).thenAs
        (flatOp j) (sq.lift_snd ..)))

/-- Compatibility with calibrated packed interpretation across the Shoot. -/
structure Clip (c : S.Center) : Prop where
  marker {z : c.Quill} (s : c.Shoot (c.pleat z)) [s.X.IsPerfect R.p] :
    Clipped s (clipMarker s)
      (fun e => c.curl z e.exp)
      (fun e => Op.capOut (A.pull s.toCenter (c.curl z (c.profile.dim - e.exp))) _ s.orient)
  bare [S.NoAux] (s : c.Shoot (𝟙 _)) :
    Clipped s (clipBare s) (fun _ => 1) (fun _ => s.orient)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox
