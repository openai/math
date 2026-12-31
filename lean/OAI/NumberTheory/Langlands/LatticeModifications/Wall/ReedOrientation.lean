module

public import OAI.NumberTheory.Langlands.AG.Fiberwise
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ground.MeadowBasis
public import OAI.NumberTheory.Langlands.MeadowOpen

/-! Basic strength and center invariance. -/

@[expose] public section
noncomputable section

open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG Space

namespace Ground

variable (G : Ground) {ι : Type} [Fintype ι] {X : Space G.k}
variable [ChowBM G.k] [Biv (Space G.k)] [Orientation G.k]
variable [G.Basis] [FlatAPI G.k]

lemma chart_strong {f : X ⟶ G.meadow ι} (hf : OpenImm f) :
    (G.chartOp ι f).Strong (-(Fintype.card ι : ℤ)) := by
  simpa only [chartOp, Nat.cast_zero, neg_zero, add_zero] using
    (G.meadow_strong ι).thenAs hf.bsmooth.strong (show _ = toPt X from Subsingleton.elim ..)

variable [Good (pt G.k)]

omit [FlatAPI G.k] in
lemma meadow_good (ι : Type) [Fintype ι] : Good (G.meadow ι) :=
  (G.meadow_strong ι).rep (.id_horiz _)

lemma chart_good {f : X ⟶ G.meadow ι} (hf : OpenImm f) : Good X :=
  (G.chart_strong hf).rep (.id_horiz _)

lemma chart_cyclic [OpenSurjAPI G.k] {f : X ⟶ G.meadow ι} (hf : OpenImm f) :
    (G.chartOp ι f).Cyclic := by
  have := G.meadow_good ι
  have := G.chart_good hf
  exact (G.meadow_homotopy ι).cyclic.restrict hf

end Ground

namespace Shape

variable {R : Roster} (S : Shape R)

local instance {l : ℕ∞} {A : R.Alg} : Group (S.atlas l A) :=
  inferInstanceAs (Group (S.Matrices _))

def multiply (l : ℕ∞) : prod (S.atlas l) (S.atlas l) ⟶ S.atlas l :=
  ⟨fun z => z.2 * z.1, fun _ _ => (map_mul (Matrices.map _) _ _).symm⟩

instance (l : ℕ∞) : IsIso (totalMap (S.multiply l)) := by
  rw [Space.isIso_iff_bijective]
  intro A
  constructor
  · rintro ⟨x,u⟩ ⟨y,v⟩ e
    change (u * x,u) = (v * y,v) at e
    obtain ⟨h,rfl⟩ := Prod.mk.inj e
    rw [mul_left_cancel h]
  rintro ⟨x,u⟩
  exact ⟨(u⁻¹ * x,u), Prod.ext (mul_inv_cancel_left _ _) rfl⟩

variable {l : ℕ} [NeZero l]
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Ground.Basis R.toGround]
  [FlatAPI R.k] [Good (pt R.k)] [OpenSurjAPI R.k] [ChowPointAPI R.k] [LocalDegreeAPI R.k]

lemma shove_orientation (x : S.atlas l (baseAlg R.k)) :
    (S.atlasOp l).chain (flatOp (shove x)) = S.atlasOp l := by
  have hx : (S.atlasOp l).Cyclic := R.chart_cyclic reed_open.2
  have : Good (S.atlas l) := R.chart_good reed_open.2
  let p (x : S.atlas l (baseAlg R.k)) := (ptIso R.k).hom ≫ ofPoint x
  have e : insertParam _ (p 1) ≫ S.multiply l = 𝟙 _ := by
    ext A y
    have h : (S.atlas l).map (fromBase A) 1 = 1 := map_one (Matrices.map _)
    change (S.atlas l).map (fromBase A) 1 * y = y
    rw [h,one_mul]
  exact total_rigid hx (p 1) hx e (p x)

lemma reeds_orientation (x : S.atlas l (baseAlg R.k)) :
    S.atlasOp l = R.chartOp _ (reeds x) := by
  rw [← S.shove_orientation x⁻¹]
  have hf := (OpenImm.of_isIso (shoveIso x).inv).bsmooth.flat
  have hg := (reed_open (S := S) (l := l)).2.bsmooth.flat
  change ((R.meadowOp _).chain (flatOp (S.reed l))).chain (flatOp (shoveIso x).inv) = _
  rw [Op.chain_assoc _ _ _ (R.meadow_strong _).rep hg.rep hf.rep rfl, flatOp_thenAs hg hf]
  rfl

end Shape

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
