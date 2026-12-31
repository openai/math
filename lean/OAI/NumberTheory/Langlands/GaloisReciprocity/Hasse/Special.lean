module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Dimension
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Finite
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Var.BC

/-!
# Comparing tests across extensions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space


variable [Cohomology] [FiniteDimensionality] [Var.GeometricBC] {ℓ : ℕ} [Fact ℓ.Prime]
  {F K : Type} [Field F] [Field K]

section

variable [CharZero K] [CharZero F]


lemma test_res (f : ClosureHom F K) (T : RepTrace (QpBar ℓ) (AbsGal K))
    (m : ℕ) (X : Var F) (Y : Var K) (b : X.BaseOver f.base Y) (g : X.obj ⟶ X.obj) :
    (T.pull f.galMap.toMonoidHom).test m (AlgClosure F) X g =
      T.test m (AlgClosure K) Y (b.lift g) := by
  -- As in Var.BaseOver.res, but also the endomorphism
  let c := Y.changeOver (algebraMap K (AlgClosure K))
  obtain ⟨e,h,he⟩ := (b.trans c).identify ℓ m f.bar (RingHom.ext f.commutes)
  let t : X.raw ℓ m ≃ₗ[ℚ_[ℓ]] Y.raw ℓ m := e.trans (Y.actual ℓ m _).symm
  unfold RepTrace.test RepTrace.pull
  dsimp only
  refine T.of_equiv (t.baseChange _ _ _ _) ?_ ?_
  · intro σ
    exact ((he _ σ (f.bar_galMap σ) (Y.galMap σ) rfl rfl).trans
      (Y.actual_gal ℓ m _ σ).symm).base _
  · have eq : ((b.trans c).lift g).left = Var.fiberMap (AlgClosure K) (b.lift g) := by
      apply (b.trans c).sq.hom_ext
      · rw [Var.BaseOver.lift_top]
        exact congrArg (c.top ≫ ·) (b.lift_top g).symm
      · exact Over.w _
    specialize h g
    rw [eq] at h
    exact (h.trans (Y.actual_pull ℓ m _ _).symm).base _

end

namespace CoeffSystem

open IsLocalRing

variable [NumberField F] {E : Type} [Field E]
  {L : CoeffSystem F E} {σ : E →+* ℂ} {v : FinPlace F}

local notation "k₀" => resField v.Comp
local notation "k₁" => resField (AlgClosure v.Comp)
local notation "r" => ContinuousMonoidHom.toMonoidHom (residueGal v.Comp (AlgClosure v.Comp))

lemma specialFormula (td : TestDescent) {d : ℕ} (hd : L.PureDimension d)
    (M : L.GoodModel σ v)
    (h : ∀ (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k₁)] (m : ℕ)
        (X : Var (integers v.Comp)) (Y : Var v.Comp) (Z : Var k₀)
        (a : X.BaseOver (algebraMap _ _) Y) (b : X.BaseOver (residue _) Z),
      PureDim Y.obj.left d →
      ∃ e : Y.bar ℓ m (AlgClosure v.Comp) ≃ₗ[QpBar ℓ] Z.bar ℓ m k₁,
        (∀ s, Matches e ((Y.bar ..).ρ s) ((Z.bar ..).ρ (r s))) ∧
        ∀ g, Matches e (Y.barMap _ _ _ (a.lift g)) (Z.barMap _ _ _ (b.lift g))) :
    SpecialFormula d M where
  dim j := total_dim _ (M.special_pure hd j)
  test {ℓ} _ _ ι T m dual := by
    refine (L.weight σ m ι (T.pull v.loc.galMap.toMonoidHom) dual).trans ?_
    refine ((L.map σ).test_change v.loc.base _ _ _ _ (test_res v.loc T m)).trans ?_
    refine (M.identification.test_eq _ _ (td v.Comp ℓ m T)).trans ?_

    refine M.data.test_pair d _ _ _ _ _ _ (fun j => total_dim _ (M.generic hd j)) ?_
    intro X Y Z a b dy g
    obtain ⟨e,e₁,e₂⟩ := h ℓ m X Y Z a b dy
    unfold RepTrace.test RepTrace.pull
    dsimp only
    refine T.of_equiv e ?_ ?_
    · exact e₁
    · exact e₂ g

end CoeffSystem
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
