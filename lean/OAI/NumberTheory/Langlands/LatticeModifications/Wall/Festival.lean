module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Fruit
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CenterOrchard
public import OAI.NumberTheory.Langlands.LatticeModifications.Mosaic.Moss

/-! # Paired integration on the orchard -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
open _root_.CategoryTheory AG Space

variable {R : Roster} {S : Shape R}

variable (c : S.Center)

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Wall.Roster.orchard_seed (R : Roster) :
    R.orchardSeed = latSpace.stdHom .. := by
  ext A x : 2
  exact latSpace.F_std (σ := R.σ) ..

abbrev field : c.orchard ⟶ S.auxiliary := c.bark ≫ S.arenaAccent

def rows (e : c.profile.Aux → ℕ) (j : S.Aux) : ℕ :=
  c.unary (f := fun i => (S.profile i).Aux → ℕ) e j.1 j.2

lemma rows_eq (e : c.profile.Aux → ℕ) :
    c.rows e = auxD S ↔ e = c.profile.dim := by
  constructor
  · intro h
    funext a
    exact congrFun h ⟨c.i,a⟩
  · rintro rfl
    funext ⟨i,a⟩
    cases c.eq i
    rfl

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]

def fair (p : MvPolynomial c.profile.Leg ℚ) (e : c.profile.Aux → ℕ) :
    A c.orchard :=
  c.a.dye R.p R.k c.blossom p * A.pull c.field (basket S (c.rows e))

variable [ChainOrientation R.p R.k R.n R.E] [TileOrientation R.p R.k R.n R.E]
  [ChainOrientationLaws R.p R.k R.n R.E] [TileOrientationLaws R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [TrimOrientLaws R] [FruitLaw R]

open Classical in
lemma fair_integral (p e) :
    c.orchardOrient.integral (c.fair p e) =
      if e = c.profile.dim then
        (c.a.mossOrient R.p R.k).integral (c.a.dye R.p R.k (c.a.mossTile ..) p)
      else 0 := by
  have u {X : Space R.k} (f : X ⟶ c.a.tile R.p R.k) :
      c.a.dye R.p R.k f p = A.pull f (c.a.dye _ _ (𝟙 _) p) := by
    rw [c.a.pull_dye R.p R.k,Category.comp_id]
  have ha := TrimOrientLaws.aux S
  have hb := c.a.tileBase_proper R.p R.k
  have hc := hb.base c.orchard_pb
  rw [c.orchard_orient]
  refine (Op.integral_thenAs _ _ ha hc rfl _).trans ?_
  rw [fair,mul_comm,field,
    Op.integral_pull_mul _ hc, u, Mosaic.mossOrient, u (c.a.mossTile ..),
    ← Op.pull_integral _ hb, ← Op.pull_integral _ hb, R.orchard_seed,A.pull_comp,
    mul_comm,Op.integral_pull_mul _ ha,FruitLaw.integral]
  simp only [c.rows_eq]
  split <;> simp

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center
