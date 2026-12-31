module

import OAI.NumberTheory.Langlands.AG.DimensionBasic
import OAI.NumberTheory.Langlands.AG.Fibers
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Pair
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Dimension
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.HTheory.ComponentCover
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.RAdic.Laws
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.Semilinear
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Realization

/-!
# Pure semilinear pair law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open AlgebraicGeometry.Langlands
open _root_.CategoryTheory EtaleTheory AG Space


open HTheory

def SemiPair [Cohomology] : Prop :=
  ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : Ω)]
    (p n : ℕ) [Fact p.Prime] [CharP Ω p], 0 < n →
    ∀ (σ : Ω →+* Ω), (∀ x, (σ x) ^ (p^n) = x) →
    ∀ (X : Var Ω) (d : ℕ), PureDim X.obj.left d →
    ∀ (h h' : X.obj.left ⟶ X.obj.left),
      h ≫ X.obj.hom = X.obj.hom ≫ sp σ →
      h ≫ h' = 𝟙 _ → h' ≫ h = 𝟙 _ →
      X.Enough ℓ (Finset.range (2*d+1)) ∧
      ∀ i j, i+j=2*d →
        LinearMap.trace _ _ (Cohomology.act ℓ j h) =
          (↑(p^n : ℕ) : ℚ_[ℓ])^d * LinearMap.trace _ _ (Cohomology.act ℓ i h')

def PowerLaw [Cohomology] : Prop :=
  ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : Ω)]
    (X : Var Ω) (i p n : ℕ) [Fact p.Prime] [CharP Ω p]
    (hp : InChar p X.obj.left), Cohomology.act ℓ i (hp.power n) = LinearMap.id

attribute [local instance] etaleCohomology


variable {Ω : Type} [Field Ω]

private lemma scheme_dim {U : Spc} [IsScheme U] [Nonempty U.Pt] {d : ℕ}
    (h : PureDim U d) : dim U = d := by
  apply le_antisymm
  · refine dim_le_iff.mpr (fun x => ?_)
    obtain ⟨y,hy,e⟩ := pt_exists_isMin_scheme x
    exact WithBot.coe_le_coe.mpr ((dimCl_le e).trans_eq (h y hy))
  · obtain ⟨y,hy,-⟩ := pt_exists_isMin_scheme (Classical.ofNonempty : U.Pt)
    exact (WithBot.coe_le_coe.mpr (h y hy).symm.le).trans (dimCl_le_dim y)

lemma comp_dim (X : Var Ω) (C : Components X.obj)
    {d : ℕ} (hd : PureDim X.obj.left d) (a : C.ι) :
    dim (C.Y a).left = d := by
  have := (C.csp a).conn
  have : IsScheme (C.Y a).left := (C.sp a).smooth.representable.scheme
  apply scheme_dim
  exact Dim.etale X ⟨_,(C.sp a).smooth,(C.sp a).proper⟩ (C.inc a) hd
    (C.pieces.openImm a).etale

theorem semiPair [RAdic.ExistsLaws] (power : PowerLaw)
    (mark : ∀ (K : Type) [Field K] [IsAlgClosed K]
      (ℓ : ℕ) [Fact ℓ.Prime] (T : HTheory K ℚ_[ℓ]), T.EtaleLaws →
      ∃ P : T.Marking, Marked P) :
    SemiPair := by
  intro Ω _ _ ℓ _ _ p n _ _ hn σ hσ X d hd h h' over l r
  have : IsIso h := ⟨h',l,r⟩
  have b : InChar p (spec Ω) := inChar_spec.mpr (CharP.cast_eq_zero Ω p)
  have hp := b.pull X.obj.hom
  have eq : b.power n ≫ sp σ = 𝟙 _ := by
    have e : (InChar.ringPow (CharP.cast_eq_zero Ω p) n).comp σ = RingHom.id Ω :=
      RingHom.ext hσ
    rw [b.power_spec]
    exact congrArg sp e
  let g : X.obj ⟶ X.obj := Over.homMk (hp.power n ≫ h) (by
    rw [Category.assoc,over,← Category.assoc, hp.natural b, Category.assoc,eq,Category.comp_id]
  )

  have same (i) : Cohomology.act ℓ i g.left = Cohomology.act ℓ i h := by
    change Cohomology.act ℓ i (hp.power n ≫ h) = _
    rw [Cohomology.act_comp,power ℓ X]
    rfl
  obtain ⟨c,t⟩ := RAdic.ExistsLaws.laws (NeZero.ne (ℓ : Ω))
  obtain ⟨P,m⟩ := mark Ω ℓ _ t
  obtain ⟨C,-⟩ := componentCover (X := X.obj) ⟨X.smooth,X.proper⟩
  obtain ⟨a,e⟩ := marked_pair m t.basic C (comp_dim X C hd) hp hn g h rfl
  refine ⟨a, fun i j he => ?_⟩
  rw [← same]
  apply e i j he (Cohomology.act ℓ i h')
  change (Cohomology.act ℓ i g.left).comp _ = _
  rw [same, ← Cohomology.act_comp,l]
  exact congrArg ModuleCat.Hom.hom ((EtaleTheory.H ℓ i).map_id _)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
