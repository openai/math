module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.AngleLaw
public import OAI.NumberTheory.Langlands.MeadowOpen
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis

/-! Product formula for atlas orientation and its compatibility
with wing projection. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape

open AG Space Ground Ground.meadow

variable {R : Roster} (S : Shape R) {m l : ℕ} [NeZero m] [NeZero l]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
variable (h : (m:ℕ∞) ≤ l)

def wingTruncOp : Op (reindex (G := R.toGround) (S.wingIn h)) :=
  (R.meadowOp _).base (R.meadowSquare (S.wingIn_bijective h)).flip

variable [Basis R.toGround] [FlatBasic R.k]

omit [NeZero l] in
lemma chain_wingTruncOp :
    (R.meadowOp _).chain (S.wingTruncOp h) = R.meadowOp _ :=
  (R.meadow_split (S.wingIn_bijective h)).symm

variable [Good (pt R.k)] [AngleLaw R]
variable (x : S.atlas l (baseAlg R.k))

lemma atlas_extra :
    S.atlasOp l = boxOp (S.extraSquare h x) (S.atlasOp m) (R.meadowOp _) := by
  let y := (S.forget h).app x
  rw [AngleLaw.reeds x, AngleLaw.reeds y]
  change Op.chain _ _ = boxOp _ (Op.chain _ _) _
  rw [R.meadow_split (S.fullIn_bijective h)]
  have fy := (reeds_open y).bsmooth.flat
  rw [boxOp_left (R.meadowSquare (S.fullIn_bijective h)) (S.extraSquare h x) _ _
    (R.meadow_strong _).rep (R.meadow_strong _).rep (flatOp _) fy.rep
    (S.reedsSquare h x).w rfl, flatOp_base fy]

lemma divide_atlas_extra :
    (S.atlasOp m).divide (show S.forget h ≫ _ = _ from Subsingleton.elim ..) (S.atlasOp l) =
      (R.meadowOp _).base (S.extraSquare h x).flip := by
  rw [S.atlas_extra h x]
  have f := (R.meadow_strong _).rep.base (S.extraSquare h x).flip
  exact (AngleLaw.atlas S m).divide_then f _ _

lemma divide_atlas_wing :
    (S.atlasOp m).divide (show S.forget h ≫ _ = _ from Subsingleton.elim ..) (S.atlasOp l) =
      (S.wingTruncOp h).base (S.wingSquare h x).flip := by
  rw [S.divide_atlas_extra h x, wingTruncOp, Op.base_base]
  rfl


variable [ChowPointAPI R.k] [LocalDegreeAPI R.k]
variable {X Y : Space R.k} [Good X] [Good Y]
    {f : X ⟶ S.atlas m} {g : Y ⟶ S.atlas l}
    {a : Y ⟶ X}

lemma wing_degree_raise (s : IsPullback a g f (S.forget h))
    (y : pt R.k ⟶ Y) (hi : IsolatedAt (g ≫ wing x) y)
    (z : CH X) :
    localDegree (g ≫ wing x) y
      (((S.atlasOp m).divide (Subsingleton.elim ..) (S.atlasOp l)).act s.flip z)
      ((R.meadowOp _).eval (ptClass _)) =
    localDegree (f ≫ wing ((S.forget h).app x)) (y ≫ a) z
      ((R.meadowOp _).eval (ptClass _)) := by
  have sq := s.paste_vert (S.wingSquare h x)
  have hm := R.meadow_strong (S.Wing m)
  have hl := R.meadow_strong (S.Wing l)
  have gm := hm.rep (.id_horiz _)
  have gl := hl.rep (.id_horiz _)
  rw [← S.chain_wingTruncOp h, Op.chain,
      Op.thenAs_eval _ _ _ (.of_good _), S.divide_atlas_wing h x, Op.base_act]
  refine localDegree_base sq hi z ((pt_duality _).strong hm) _
    (n := 0 - -(Fintype.card (S.Wing l) : ℤ)) ?_
  rw [← Op.thenAs_eval _ _ (Subsingleton.elim _ (toPt _)) (.of_good _),
    ← Op.chain, S.chain_wingTruncOp]
  exact (pt_duality _).strong hl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
