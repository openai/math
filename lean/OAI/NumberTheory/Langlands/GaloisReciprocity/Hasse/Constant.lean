module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Setup
public import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.RepTrace.Cyclic
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Trace
import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Identify
import OAI.NumberTheory.Langlands.RootsBase

/-!
# The constant system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

namespace Constant

open _root_.NumberField AlgebraicGeometry.Langlands.EtaleTheory _root_.CategoryTheory AG Space

variable {F : Type} [Field F]
  {R : Type} [CommRing R]

def cover (X : Space ℤ) : TorsorCover Unit X where
  Y := X
  π := 𝟙 X
  etale := (OpenImm.of_isIso _).etale
  finite := .of_isIso _
  right _ := 𝟙 _
  one := rfl
  mul _ _ := rfl
  over _ := rfl
  fibers := ⟨fun x => ⟨x,rfl⟩, fun _ _ h => ⟨(),h,fun _ _ => rfl⟩⟩

def datum (X : Var R) : Datum R ℚ where
  X := X
  G := Unit
  T := cover _
  U := .trivial _ _ ℚ

/-- Constant coefficients (over ℚ). -/
def coeff (X : Var R) := (datum X).single

abbrev inc := algebraMap ℚ ℂ

variable (X : Var F)

lemma pure {d : ℕ} (h : PureDim X.obj.left d) : (coeff X).PureDimension d := fun _ => h

lemma selfDual : (coeff X).system.SelfDual := by
  intro i g _
  rw [FRep.char_dual]
  rfl

variable [NumberField F]

lemma representation [Cohomology] [FiniteDimensionality]
    (m : ℕ) {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar ℓ ≃+* ℂ) :
    ((coeff X).system.rep inc m ι).Iso (X.rep ℓ m) := by
  refine RepTrace.iso_of (fun T => ?_)
  have : Unique (coeff X).system.ι := inferInstanceAs (Unique Unit)
  rw [RepTrace.weight, System.rep, System.V, T.cyclic.pi_id,
    Fintype.sum_unique, Piece.trace_V _ _ _ T.cyclic]
  change (↑(Fintype.card Unit))⁻¹ * ∑ g : Unit,
    T.val _ (Var.repMap ℓ m (𝟙 X.obj)) * _ = _
  simp only [Fintype.card_unit, Nat.cast_one, inv_one, one_mul, Fintype.sum_unique, Var.repMap_id]
  change _ * (ι.symm.toRingHom.comp inc) ((1 : FRep ℚ Unit).char _) = _
  rw [FRep.char_one, Pi.one_apply, map_one, mul_one]
  rfl

variable (Y : Var (𝓞 F)) (v : FinPlace F)

def toCompleted : 𝓞 F →+* integers v.Comp := algebraMap _ _

def localModel : Var (integers v.Comp) := Y.change (toCompleted v)

/-- Special fiber (via the completed valuation ring). -/
def fiber : Var (resField v.Comp) :=
  (localModel Y v).change (IsLocalRing.residue (integers v.Comp))

/-- Closed points of the special fiber (Frobenius cycles; with
trivial Unit index matching coefficient system convention). -/
abbrev Points := Σ _ : Unit, Cycle
  (Special.frob (Ω := resField (AlgClosure v.Comp)) (X := fiber Y v))

lemma good_local (T : Var (integers v.Comp))
    (b : X.BaseOver (algebraMap F v.Comp) (T.change (algebraMap _ v.Comp))) :
    ∃ M : (coeff X).GoodModel inc v, M.data = (coeff T).map inc := by
  refine ⟨⟨_, Classical.choice ?_⟩,rfl⟩
  apply aligned_family
  intro _
  let f := IsPullback.isoIsPullback _ _ (X.changeOver _).sq b.sq
  refine ⟨Over.homMk f.hom (IsPullback.isoIsPullback_hom_snd ..),
    inferInstanceAs (IsIso f.hom), ?_⟩
  exact ⟨fun _ => LinearEquiv.refl _ _, IsLocallyConstant.const _, fun _ _ _ => rfl⟩

lemma good (b : Y.BaseOver (algebraMap (𝓞 F) F) X) :
    ∃ M : (coeff X).GoodModel inc v, M.data = (coeff (localModel Y v)).map inc := by
  let c := (Y.changeOver (toCompleted v)).trans ((localModel Y v).changeOver (algebraMap _ v.Comp))
  obtain ⟨a,-⟩ := b.factor (u := algebraMap F v.Comp) c rfl
  exact good_local X v _ a

lemma formal_local (T : Var (integers v.Comp)) (M : (coeff X).GoodModel inc v)
    (r : M.data = (coeff T).map inc)
    {Z : PowerSeries ℂ} (h : M.Zeta Z) :
    let U := T.change (IsLocalRing.residue (integers v.Comp))
    let f := Special.frob (Ω := resField (AlgClosure v.Comp)) (X := U)
    FormalProduct (fun c : Σ _ : Unit, Cycle f => 1 - Polynomial.X ^ c.2.degree) Z := by
  dsimp only
  let S := ((coeff T).map inc).change (IsLocalRing.residue (integers v.Comp))
  have j : S.IsZeta (resField (AlgClosure v.Comp)) Z := by
    unfold CoeffSystem.GoodModel.Zeta CoeffSystem.GoodModel.special at h
    rwa [r] at h
  apply j
  intro c
  obtain ⟨g,hg⟩ := (S.obj c.1).exists_atCycle c.2
  refine ⟨g,hg,?_⟩
  have dim : Module.finrank ℂ (S.obj c.1).U = 1 :=
    (FRep.dim_map (1 : FRep ℚ Unit) inc).trans (by simp)
  have rev := Polynomial.reverse_X_sub_C (1 : ℂ)
  rw [map_one, one_mul] at rev
  rw [show g = 1 from rfl, map_one, LinearMap.charpoly_one, dim, pow_one, rev,
    Polynomial.sub_comp, Polynomial.one_comp, Polynomial.X_comp]
  rfl

lemma formal (b : Y.BaseOver (algebraMap (𝓞 F) F) X)
    {Z : PowerSeries ℂ} (h : ∀ M : (coeff X).GoodModel inc v, M.Zeta Z) :
    FormalProduct (fun c : Points Y v => 1 - Polynomial.X ^ c.2.degree) Z := by
  obtain ⟨M,r⟩ := good X Y v b
  exact formal_local X v _ M r (h M)

end Constant
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
