module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Generated
public import OAI.NumberTheory.Transcendence.MatrixApprox.PiKronecker

/-!
# Indexed finite tensor products
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MatrixApprox
open Function (Injective Surjective Bijective)

/-! ## GL -/

section
variable {ι : Type*} [DecidableEq ι] [Fintype ι] {m n : ι → Type*}
variable [∀ i, Fintype (m i)] [∀ i, Fintype (n i)]

section
variable [∀ i, DecidableEq (m i)]
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Indexed finite tensor product of invertible matrices. -/
def glITens : (∀ i, GL (m i) R) →* GL (∀ i, m i) R :=
  MonoidHom.toHomUnits
    { toFun := fun x => piKronecker (fun i => (x i).val)
      map_one' := piKronecker_one
      map_mul' := fun _ _ => piKronecker_mul _ _ }

variable (x : ∀ i, GL (m i) R)

@[simp]
lemma glITens_val :
    (glITens x).val = piKronecker (fun i => (x i).val) := rfl

@[simp]
lemma glITens_inv_val :
    ((glITens x)⁻¹).val = piKronecker (fun i => ((x i)⁻¹).val) := rfl

lemma map_glITens (σ : R →+* S) :
    GeneralLinearGroup.map σ (glITens x) =
      glITens (fun i => GeneralLinearGroup.map σ (x i)) :=
  Units.ext (piKronecker_map (fun i => (x i).val) σ).symm

lemma glDual_glITens :
    glDual (glITens x) = glITens (fun i => glDual (x i)) := rfl

lemma glITens_split (i : ι) :
    glITens x = glReindex (Equiv.piSplitAt i m).symm
      (glTens (x i, glITens (fun j : {j // j ≠ i} => x j))) :=
  Units.ext (piKronecker_split (fun i => (x i).val) i)

lemma glITens_unique [Unique ι] :
    glITens x = glReindex (Equiv.piUnique m).symm (x default) :=
  Units.ext (piKronecker_unique (fun i => (x i).val))

lemma glITens_empty [IsEmpty ι] : glITens x = 1 :=
  (congrArg _ (Subsingleton.elim x 1)).trans (map_one glITens)

end

variable {K : Type*} [Field K] {A : ∀ i, Matrix (n i) (m i) K}

lemma minj_piKronecker (h : ∀ i, Injective (A i).mulVec) :
    Injective (piKronecker A).mulVec := by
  classical
  choose B hB using (fun i => minj_iff_leftInverse.mp (h i))
  exact minj_iff_leftInverse.mpr ⟨piKronecker B, by
    rw [← piKronecker_mul, funext hB, piKronecker_one]⟩

lemma msurj_piKronecker (h : ∀ i, Surjective (A i).mulVec) :
    Surjective (piKronecker A).mulVec := by
  rw [← minj_transpose, ← piKronecker_transpose]
  exact minj_piKronecker (fun i => minj_transpose.mpr (h i))

lemma mbij_piKronecker (h : ∀ i, Bijective (A i).mulVec) :
    Bijective (piKronecker A).mulVec :=
  ⟨minj_piKronecker (fun i => (h i).1), msurj_piKronecker (fun i => (h i).2)⟩

end

variable {ι : Type} [Fintype ι] {m n : ι → Type}

lemma twist_piKronecker (σ : GalC) (A : ∀ i, Matrix (n i) (m i) ℂ) :
    twist σ (piKronecker A) = piKronecker (fun i => twist σ (A i)) :=
  (piKronecker_map A σ).symm

lemma IsRationalPoint.piKronecker {K : Type} [Field K] [Algebra K ℂ]
    {A : ∀ i, Matrix (n i) (m i) ℂ} (h : ∀ i, IsRationalPoint K (A i)) :
    IsRationalPoint K (piKronecker A) := by
  intro σ hσ
  rw [twist_piKronecker]
  exact congrArg _ (funext fun i => h i σ hσ)

variable [DecidableEq ι]
variable [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]
variable [∀ i, DecidableEq (n i)] [∀ i, Fintype (n i)]

lemma twist_glITens (σ : GalC) (x : ∀ i, GL (m i) ℂ) :
    twist σ (glITens x) = glITens (fun i => twist σ (x i)) :=
  map_glITens x σ.toRingHom

namespace RSys

variable {K L : IntermediateField ℚ ℂ} {I J : Type*}
variable (X : ∀ i, RSys K I (m i)) (Y : ∀ i, RSys K I (n i))

/-- Indexed finite tensor product. -/
@[simps]
def iTens : RSys K I (∀ i, m i) where
  P := glITens (fun i => (X i).P)
  T j := glITens (fun i => (X i).T j)

lemma iTens_jump (σ : GalC) :
    (iTens X).jump σ = glITens (fun i => (X i).jump σ) := by
  rw [jump, iTens_P, twist_glITens, ← map_inv, ← map_mul]
  rfl

lemma iTens_gen (j : Gen K I) :
    (iTens X).gen j = glITens (fun i => (X i).gen j) :=
  match j with
  | .inl _ => rfl
  | .inr σ => iTens_jump X σ.val

lemma restrict_iTens (s : J → I) :
    (iTens X).restrict L s = iTens (fun i => (X i).restrict L s) := rfl

lemma Reads.iTens {X : ∀ i, RSys K I (m i)} {U : ∀ i, RSys L J (m i)} {r : Gen K I → J}
    (h : ∀ i, Reads r (U i) (X i)) :
    Reads r (iTens U) (iTens X) where
  read j := by
    rw [iTens_T, iTens_gen]
    exact congrArg _ (funext fun i => (h i).read j)

lemma dual_iTens : (iTens X).dual = iTens (fun i => (X i).dual) := rfl

lemma dR_piKronecker (f : ∀ i, Matrix (n i) (m i) ℂ) :
    (iTens X).dR (iTens Y) (piKronecker f) = piKronecker (fun i => (X i).dR (Y i) (f i)) := by
  rw [dR, iTens_P, iTens_P, glITens_val, glITens_inv_val, ← piKronecker_mul,
    ← piKronecker_mul]
  rfl

variable {X Y}

lemma IsHom.iTens {f : ∀ i, Matrix (n i) (m i) ℂ}
    (h : ∀ i, (X i).IsHom (Y i) (f i)) :
    (iTens X).IsHom (iTens Y) (piKronecker f) := by
  refine isHom_iff_gen.mpr ⟨.piKronecker (fun i => (h i).rat), fun j => ?_⟩
  rw [iTens_gen, iTens_gen, glITens_val, glITens_val, ← piKronecker_mul, ← piKronecker_mul]
  exact congrArg _ (funext fun i => (h i).gen_comm j)

lemma Isomorphic.iTens (h : ∀ i, (X i).Isomorphic (Y i)) :
    (iTens X).Isomorphic (iTens Y) := by
  choose f hf hfb using h
  exact (IsHom.iTens hf).isomorphic (mbij_piKronecker hfb)

lemma Subquotient.iTens (h : ∀ i, (X i).Subquotient (Y i)) :
    (iTens X).Subquotient (iTens Y) := by
  choose _ _ _ _ hi hi' hp hp' using h
  exact .of_mono_epi (.iTens hi) (minj_piKronecker hi') (.iTens hp) (msurj_piKronecker hp')

variable (X)

lemma iTens_split (i : ι) :
    iTens X =
      ((X i).tens (iTens (fun j : {j // j ≠ i} => X j))).reindex
        (Equiv.piSplitAt i m).symm :=
  RSys.ext (glITens_split _ _) (funext fun _ => glITens_split _ _)

lemma iTens_unique [Unique ι] :
    iTens X = (X default).reindex (Equiv.piUnique m).symm :=
  RSys.ext (glITens_unique _) (funext fun _ => glITens_unique _)

lemma iTens_empty [IsEmpty ι] :
    iTens X = (unit K I).reindex (Equiv.ofUnique _ _) := by
  rw [show unit K I = trivialSys K I Unit from rfl, reindex_trivialSys]
  exact RSys.ext (glITens_empty _) (funext fun _ => glITens_empty _)

variable {P : Pred K I} {X}

lemma Pred.iTens_of_tens
    (unit : P (unit K I))
    (tens : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄, P A → P B → P (A.tens B))
    (reindex : ∀ ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
      ⦃A : RSys K I a⦄ (e : a ≃ b), P A → P (A.reindex e))
    (h : ∀ i, P (X i)) : P (iTens X) := by
  induction hk : Fintype.card ι using Nat.strong_induction_on generalizing ι with
  | h k ih =>
    cases isEmpty_or_nonempty ι with
    | inl _ =>
      rw [iTens_empty]
      exact reindex _ unit
    | inr ne =>
      obtain ⟨i⟩ := ne
      rw [iTens_split X i]
      apply reindex
      refine tens (h i) (ih _ ?_ (fun j => h j) rfl)
      rw [← hk]
      exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)

lemma Pred.TensorClosed.iTens (h : P.TensorClosed) (hX : ∀ i, P (X i)) :
    P (iTens X) :=
  Pred.iTens_of_tens h.unit h.tens
    (fun _ _ _ _ _ _ _ e ha => h.reindex ha e) hX

lemma GeneratedBy.iTens {q : Type} [DecidableEq q] [Fintype q] {Z : RSys K I q}
    (h : ∀ i, (X i).GeneratedBy Z) :
    (iTens X).GeneratedBy Z :=
  Z.tensorClosed_principal.iTens h

end RSys
end OAI.NumberTheory.Transcendence.Groups
