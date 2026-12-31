module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source.Model
import OAI.NumberTheory.Langlands.GeoDescent
import OAI.NumberTheory.Langlands.FRep.Range
import OAI.ArithmeticGeometry.Langlands.ZpMatRep.Draws.IntegralRestriction
import OAI.ArithmeticGeometry.Langlands.PEmbeddingSurjective
import OAI.NumberTheory.Langlands.FRep.IsContinuous.StableBasis
import OAI.RepresentationTheory.Langlands.MatRep
import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-!
# Integral model and expanded effective matrix
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source

open Analysis.Langlands ArithmeticGeometry.Langlands RepresentationTheory.Langlands

open Filter
open scoped Topology ComplexConjugate
open FRep

variable {ℓ : ℕ} [Fact ℓ.Prime]

public lemma descend {X : FRep (QpBar ℓ) G} (hc : X.IsContinuous)
    (n : ℕ) (hn : X.dim = n) (j : A →+* QpBar ℓ) :
    ∀ᶠ E : LField in atTop, ∃ (v : FinPlace E) (τ : PEmbedding ℓ v.Comp)
      (R : IntegralMatrix v.Comp n),
      (∀ x, τ.val (algebraMap E v.Comp x) = j (E.emb x)) ∧ (big τ.val R).Iso X := by
  filter_upwards [hc.eventually_descent j] with E h
  obtain ⟨⟨v, τ⟩, e⟩ := pEmbeddingRes_surjective (j.comp E.emb)
  obtain ⟨Y, hY, i⟩ := h v τ e
  have d : Y.dim = n := by simpa using i.dim.trans hn
  obtain ⟨b, hb⟩ := hY.exists_stable_basis ((Module.finBasis _ _).reindex (finCongr d))
  obtain ⟨R, hr⟩ := Matrix.exists_hom_lift (Y.toMatrix b)
    (integers v.Comp).subtype Subtype.val_injective
    (fun g a c ↦ ⟨⟨_, hb g a c⟩, rfl⟩)
  refine ⟨v, τ, R, fun x ↦ DFunLike.congr_fun e x, Iso.trans ?_ i⟩
  apply (map_ofMatrix_iso ((integers v.Comp).subtype.mapMatrix.toMonoidHom.comp R)
    τ.val).symm.trans
  rw [hr]
  exact (iso_ofMatrix _ b).symm.map _

variable [PeriodRings] [GeoAPI]

def Green (U : FinPlace ℚ → Prop) (X : FRep (QpBar ℓ) G) := X.Geometric ∧ X.Effective ∧
  ∀ v, U v → X.UnramifiedAt v

variable {U : FinPlace ℚ → Prop}

namespace Green

variable {X Y : FRep (QpBar ℓ) G}

lemma one : Green U (1 : FRep (QpBar ℓ) G) :=
  ⟨geometric_one, (fun τ ↦ by simp [ht_one]), fun _ _ => unramifiedAt_one⟩

lemma iso (h : Green U X) (e : X.Iso Y) : Green U Y :=
  ⟨e.geometric_iff.mp h.1, e.effective_iff.mp h.2.1,
    fun _ hv => e.unramifiedAt_iff.mp (h.2.2 _ hv)⟩

lemma pi {I : Type} [Fintype I] {V : I → FRep (QpBar ℓ) G}
    (h : ∀ i, Green U (V i)) : Green U (FRep.pi V) :=
  ⟨geometric_pi_iff.mpr fun i ↦ (h i).1,
    ((effective_pi_iff fun i ↦ (h i).1).mpr fun i ↦ (h i).2.1),
    fun _ hv => unramifiedAt_pi_iff.mpr fun i => (h i).2.2 _ hv⟩

lemma transport (h : Green U X) (σ : Gp ℓ) : Green U (X.map σ.toRingHom) := by
  refine ⟨h.1.map σ, (fun τ ↦ ?_), fun _ hv => (unramifiedAt_map_iff _).mpr (h.2.2 _ hv)⟩
  have e := h.1.ht_map σ τ
  rw [show σ.toRingHom.comp τ = τ from Subsingleton.elim _ _] at e
  rw [e]
  exact h.2.1 τ

end Green

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]

private lemma restrict {I : Type} [Fintype I] [DecidableEq I] (τ : PEmbedding ℓ K)
    (S : MatRep (integers K) G I)
    (hs : Green U (S.map (τ.val.comp (integers K).subtype)).rep) :
    ∃ k, ∃ M : ZpMatRep ℓ G (Fin k), Green U M.barRep ∧
      ∀ m, ∃ f : Mat k (ZMod (ℓ ^ m)) →+ Matrix I I (Word K m),
        ∀ g, f (M.red m g) = (S g).map (Word.mk m) := by
  let := normedAlgebraOfIsometry _ (isometry_pClosure K ℓ τ.resChar_eq)
  have := LocalFld.finiteDimensional ℚ_[ℓ] K
  obtain ⟨k, M, d⟩ := ZpMatRep.Draws.exists_rep (p := ℓ) S
  refine ⟨k, M, Green.iso ?_ d.barRep.symm, d.backward_mod⟩
  refine Green.pi fun i ↦ ?_
  obtain ⟨σ, e⟩ := PEmbedding.exists_map_eq τ ⟨i.toRingHom, isometry_of_isAlgebraic i⟩
  have ei : σ.toRingHom.comp τ.val = i.toRingHom := congrArg Subtype.val e
  rw [← ei]
  exact (hs.transport σ).iso
    (map_ofMatrix_iso (S.map (τ.val.comp (integers K).subtype)) σ.toRingHom)

public lemma expand {n} (τ : PEmbedding ℓ K) (R : IntegralMatrix K n)
    (hg : (big τ.val R).Geometric) (he : (big τ.val R).Effective) :
    ∃ k, ∃ M : ZpMatRep ℓ G (Fin k), Expands R M ∧ M.barRep.Geometric ∧ M.barRep.Effective ∧
      ∀ v, (big τ.val R).UnramifiedAt v → M.barRep.UnramifiedAt v := by
  let U := (big τ.val R).UnramifiedAt
  let I : Bool → Type
    | false => Fin n
    | true => Unit
  let : ∀ b, Fintype (I b)
    | false => inferInstanceAs (Fintype (Fin n))
    | true => inferInstanceAs (Fintype Unit)
  let : ∀ b, DecidableEq (I b)
    | false => inferInstanceAs (DecidableEq (Fin n))
    | true => inferInstanceAs (DecidableEq Unit)
  let S : ∀ b, MatRep (integers K) G (I b)
    | false => R
    | true => MatRep.line 1
  let τ' := τ.val.comp (integers K).subtype
  have g : Green U ((MatRep.pi S).map τ').rep := by
    rw [MatRep.map_pi]
    refine Green.iso (Green.pi ?_) (MatRep.rep_pi _).symm
    intro b
    cases b
    · exact ⟨hg, he, fun _ => id⟩
    change Green U ((MatRep.line 1).map τ').rep
    rw [MatRep.map_line, show τ'.toMonoidHom.comp (1 : G →* _) = 1 by ext; simp]
    refine Green.iso ?_ (MatRep.rep_line _).symm
    rw [line_one]
    exact Green.one
  obtain ⟨k, M, h, s⟩ := restrict τ _ g
  refine ⟨k, M, fun m ↦ ?_, h⟩
  obtain ⟨f, hf⟩ := s m
  let sub (b : Bool) : Mat k (ZMod (ℓ ^ m)) →+ Matrix (I b) (I b) (Word K m) := {
    toFun := fun A ↦ (f A).submatrix (Sigma.mk b) (Sigma.mk b)
    map_zero' := by rw [map_zero]; rfl
    map_add' := by intros; rw [map_add]; rfl }
  have eq (b a) : sub b (M.red m a) = (S b a).map (Word.mk m) := by
    rw [← MatRep.pi_sub]
    dsimp [sub]
    rw [hf]
    rfl
  refine ⟨sub false, {
    toFun := fun A ↦ sub true A () ()
    map_zero' := by simp
    map_add' := by intros; simp
    }, fun a ↦ ⟨eq _ _, ?_⟩⟩
  change sub true _ () () = 1
  rw [eq, Matrix.map_apply]
  change Word.mk m (MatRep.line 1 a () ()) = 1
  rw [MatRep.line_entry, MonoidHom.one_apply, map_one]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Source
