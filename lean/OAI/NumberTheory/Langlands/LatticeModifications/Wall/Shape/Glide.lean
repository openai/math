module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Flight
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Shear
public import OAI.NumberTheory.Langlands.AG.Limits

/-! Joint chart using rung and wing parameters. -/

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space Increment

variable {R : Roster} {S : Shape R} {A B : R.Alg}

section Riser

def reedRise (S : Shape R) (m : ℕ∞) : R.meadow S.Rung ⟶ S.atlas m where
  app z := jet m (rise z)
  naturality f z := by erw [map_jet,wmap,map_rise]; rfl

variable {m : ℕ∞}

/-- Slice by the rung variables, centered at x. -/
def riser (x : S.atlas m (baseAlg R.k)) : R.meadow S.Rung ⟶ S.atlas m :=
  S.reedRise m ≫ (shoveIso x).hom

lemma riser_jet (x : S.FullMat (baseAlg R.k)) (m : ℕ∞) (z : R.meadow S.Rung A) :
    (riser (jet m x)).app z = jet m (launch x A * rise z) := by
  change Matrices.map (R.jetMap _ (fromBase A)) _ * _ = _
  rw [jet,jet,map_mul]
  congr 1
  exact map_jet ..

end Riser

/-- Parameters for the joint glide. -/
abbrev Platform (S : Shape R) (l : ℕ) :=
  R.meadow S.Rung ×ₛ S.loft l

def Platform.zero {l : ℕ} : S.Platform l A :=
  (fun _ => 0, loft.zero)

variable {l : ℕ} [NeZero l] (k : ℕ)

/-- Flight, or flight without twisting back the close (`k=0`). -/
def sail (y : S.FullMat A) (v : S.loft l A) : S.FullMat A :=
  if h : k = 0 then fly l 1 y v.2
  else letI : NeZero k := ⟨h⟩
       fly k (twistW R _) y v.2

lemma sail_pos [NeZero k] (y : S.FullMat A) (v : S.loft l A) :
    sail k y v = fly k (twistW R _) y v.2 :=
  dite_eq_right (NeZero.ne k)

lemma sail_still (y : S.FullMat A) (v : S.loft l A) :
    sail 0 y v = fly l 1 y v.2 := dite_eq_left rfl

lemma map_sail (f : A ⟶ B) (y : S.FullMat A) (v : S.loft l A) :
    Matrices.map (wmap f) (sail k y v) =
      sail k (Matrices.map (wmap f) y) ((S.loft l).map f v) := by
  rcases eq_or_ne k 0 with rfl|h
  · erw [sail_still, sail_still, fly_map _ _ _ 1 (by simp)]
    rfl
  let : NeZero k := ⟨h⟩
  erw [sail_pos, sail_pos, fly_map _ _ _ (twistW R _) (map_twistW f)]
  rfl

lemma sail_zero (y : S.FullMat A) :
    sail k y (loft.zero (l := l)) = y := by
  unfold sail
  split
  · exact fly_zero ..
  · rename_i h
    let : NeZero k := ⟨h⟩
    exact fly_zero ..

variable (l) (x : S.FullMat (baseAlg R.k)) (m : ℕ∞)

/-- Joint glide chart. -/
def glide : S.Platform l ⟶ S.atlas m where
  app z := jet m (sail k (launch x _ * rise z.1) z.2)
  naturality f z := by
    erw [map_jet,map_sail,map_mul,map_launch,wmap,map_rise]
    rfl

lemma glide_zero :
    (glide l k x m).app Platform.zero = jet m x := by
  change jet _ (sail k (launch x _ * rise 0) loft.zero) = _
  rw [sail_zero,launch_base,rise_zero,mul_one]

variable {l}

lemma glide_riser (z : R.meadow S.Rung A) :
    (glide l k x m).app (z,loft.zero) = (riser (jet m x)).app z := by
  rw [riser_jet]
  exact congrArg (jet m) (sail_zero ..)

lemma glide_flight [NeZero k] (v : S.loft l A) :
    (glide l k x m).app (fun _ => 0,v) = (flight l k x m).app v := by
  change jet _ (sail k (launch x _ * rise 0) v) = _
  rw [rise_zero,mul_one,sail_pos]
  rfl

lemma glide_act (z : R.meadow S.Rung A) (v : S.loft l A) :
    (glide l l x m).app (z,v) =
      (wing_fits m v).act ((riser (jet m x)).app z) := by
  rw [riser_jet]
  change jet _ (sail l _ v) = _
  rw [sail_pos]
  have tag (j) :
      JetRing.of R.p = S.tags m (fun _ => (0 : R.Coord A)) j := by
    simp [tags,Ground.tag]
  refine Eq.trans ?_ (Changes.Fit.map_act _ (oar_fit v) _ _ tag _ (map_twistW_jet m))
  exact congrArg (jet m) (funext fun i => fly_act ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
