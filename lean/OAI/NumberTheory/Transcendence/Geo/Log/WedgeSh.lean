module

public import OAI.NumberTheory.Transcendence.Geo.Log.FormsSh
public import OAI.NumberTheory.Transcendence.Geo.Log.Wedge
public import OAI.NumberTheory.Transcendence.Geo.ModSh.ExteriorTop

/-! # Exterior powers of the sheaf of differentials -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

namespace Diff

variable {A B : Type*} [CommRing A] [CommRing B] {P : Prelog A} {Q : Prelog B}
variable (D : Diff P) {n : ℕ}

def wedgePiece (n : ℕ) : Wedge A n D.Omega ≃ₗ[A] D.cdga.Piece n :=
  (Wedge.equiv ..).trans (GA.Exterior.power ..)

@[simp] lemma wedgePiece_wedge (v : Fin n → D.Omega) :
    D.wedgePiece n (Wedge.wedge A n v) = D.wedge n v := rfl

lemma coe_wedgePiece (x : Wedge A n D.Omega) :
    (D.wedgePiece n x : D.cdga) = Wedge.val x := rfl

lemma Allows.pieceMap_wedgePiece {D : Diff P} {E : Diff Q} {f : A →+* B}
    {φ : P.Hom Q f} (h : D.Allows E φ) (x : Wedge A n D.Omega) :
    h.pieceMap _ (D.wedgePiece n x) =
      E.wedgePiece n (Wedge.mapₛₗ n h.omegaMap x) := by
  induction x using Wedge.induction with
  | zero => simp
  | ι v => simp [h.pieceMap_wedge]
  | add x y hx hy => simp [hx, hy]
  | smul c x hx => simp [hx]

end Diff

namespace DiffSh

variable {X Y : Site} {A : RingSh X} {B : RingSh Y}
variable {P : PrelogSh A} {Q : PrelogSh B}
variable (D : DiffSh P)

lemma good_prod {n : ℕ} {U : X.Obj} (v : Fin n → D.omega.Fam U)
    (h : ∀ i, D.omega.Good (v i)) :
    D.cdga.sheets.Good (fun p x => (List.ofFn (fun i => (D.stalk p).ι (v i p x))).prod) := by
  induction n with
  | zero =>
    simp only [List.ofFn_zero, List.prod_nil]
    exact D.cdga.sheets.good_one _
  | succ n ih =>
    simp only [List.ofFn_succ, List.prod_cons]
    exact (D.map_ι (h 0)).mul (ih (fun i => v i.succ) (fun i => h i.succ))

def wedge (n : ℕ) : D.omega.Alt (D.piece n) (Fin n) where
  stalk p := (D.stalk p).wedge n
  good := fun _ v h => D.good_prod (fun i p x => v p x i) h

@[simp] lemma wedge_stalk (n : ℕ) (p) : D.wedge n p = (D.stalk p).wedge n := rfl

def exteriorPiece (n : ℕ) : (D.omega.exterior n).Equiv (D.piece n) where
  stalk p := (D.stalk p).wedgePiece n
  good := ((D.omega.generates_wedge n).map_iff (D.piece n)
    (fun p => ((D.stalk p).wedgePiece n).toLinearMap)).mpr (D.wedge n).good

@[simp] lemma exteriorPiece_stalk (n : ℕ) (p) :
    D.exteriorPiece n p = (D.stalk p).wedgePiece n := rfl

lemma Allows.naturality_exteriorPiece {D : DiffSh P} {E : DiffSh Q}
    {f : Geom Y X} {a : RingSh.Map f A B} {φ : P.Map Q a} (h : D.Allows E φ) (n : ℕ) :
    (h.pieceMap n).precomp (D.exteriorPiece n).toHom =
      (h.omegaMap.exterior n).postcomp (E.exteriorPiece n).toHom := by
  ext p x
  exact (h p).pieceMap_wedgePiece x

end DiffSh

namespace ModSh

variable {X : Type} [TopologicalSpace X] {A : RingSh (TopSite X)} {P : PrelogSh A}
variable {D : DiffSh P} {x : X}

lemma VBAt.piece (h : D.omega.VBAt x) (i : ℤ) : (D.piece i).VBAt x := by
  cases i with
  | ofNat n =>
    exact (h.exterior n).of_bijective ((D.exteriorPiece n).toHom.homRegAt x)
      (Filter.Eventually.of_forall fun y => (D.exteriorPiece n y).bijective)
  | negSucc n =>
    exact vbAt_of_subsingleton (Filter.Eventually.of_forall fun y =>
      (D.stalk y).piece_subsingleton_neg (Int.negSucc_lt_zero n))

lemma VB.piece (h : D.omega.VB) (i : ℤ) : (D.piece i).VB :=
  fun x => (h x).piece i

lemma VBOfRank.piece {r : ℕ} (h : D.omega.VBOfRank r) (n : ℕ) :
    (D.piece n).VBOfRank (r.choose n) :=
  (h.exterior n).of_equiv (D.exteriorPiece n)

end ModSh

end OAI.NumberTheory.Transcendence
