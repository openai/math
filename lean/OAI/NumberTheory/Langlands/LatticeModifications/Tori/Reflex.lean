module

public import OAI.NumberTheory.Langlands.AdeleModulus
public import OAI.NumberTheory.Langlands.TraceNorm
public import OAI.NumberTheory.Langlands.BasicTop
public import OAI.NumberTheory.Langlands.LatticeModifications.Cochar

/-!
# Idelic motion

Diagonal translation on the left via reflex norm. If a single axis moves
multiple legs, use equal inputs there. Toric data in this gauge simply consist
of the cocharacters and base, with diagonal condition at good primes
(`apartment` in Fit).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tori

variable {n : ℕ} {F E Leg : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Fintype Leg]

/-- Reflex norm with positive cocharacter convention. -/
def reflex (η : Cochar n (F →ₐ[ℚ] E)) : Idele E →ₜ* (Fin n → Idele F) where
  toFun x j := ∏ σ, Idele.norm σ.toRingHom x ^ η σ j
  map_one' := by ext1; simp
  map_mul' := by intros; ext1; simp [mul_zpow, Finset.prod_mul_distrib]
  continuous_toFun := continuous_pi fun _ => continuous_finsetProd _ fun _ _ =>
    (Idele.norm _).continuous.zpow _

theorem reflex_apply (η : Cochar n (F →ₐ[ℚ] E)) (x : Idele E) (j) :
    reflex η x j = ∏ σ, Idele.norm σ.toRingHom x ^ η σ j := rfl

lemma reflex_add (η η' : Cochar n (F →ₐ[ℚ] E)) (x : Idele E) :
    reflex (η+η') x = reflex η x * reflex η' x := by
  ext1; simp only [Pi.mul_apply, reflex_apply, Pi.add_apply, zpow_add, Finset.prod_mul_distrib]

@[simp] lemma reflex_zero (x : Idele E) : reflex (0 : Cochar n (F →ₐ[ℚ] E)) x = 1 := by
  ext1; simp [reflex_apply]

lemma reflex_neg (η : Cochar n (F →ₐ[ℚ] E)) (x : Idele E) :
    reflex (-η) x = (reflex η x)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ←reflex_add]; simp

/-- Diagonal entries of the translation factor. Ideles of log-modulus `s`
shift absolute clocks forward by `s`. The translation hence uses *negative*
cocharacters. -/
def translate (η : Leg → Cochar n (F →ₐ[ℚ] E)) : (Leg → Idele E) →ₜ* (Fin n → Idele F) where
  toFun x := ∏ i, reflex (-η i) (x i)
  map_one' := by simp
  map_mul' := by intros; simp [Finset.prod_mul_distrib]
  continuous_toFun := continuous_finsetProd _ fun _ _ =>
    (reflex _).continuous.comp (continuous_apply _)

variable (η : Leg → Cochar n (F →ₐ[ℚ] E)) (x : Leg → Idele E)

lemma translate_apply : translate η x = ∏ i, reflex (-η i) (x i) := rfl

def left : (Leg → Idele E) →ₜ* MGL n (Adele F) :=
  (show (Fin n → Idele F) →ₜ* MGL n (Adele F) from
    ⟨MGL.diag, MGL.continuous_diag⟩).comp (translate η)

lemma left_apply : left η x = MGL.diag (translate η x) := rfl

def motion (h : MGL n (Adele F)) : MGL n (Adele F) := left η x * h

class ReflexLaws : Prop where
  map_reflex {n : ℕ} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [IsGalois ℚ E]
      (η : Cochar n (F →ₐ[ℚ] E)) (x : Idele E) (σ : F →ₐ[ℚ] E) (j) :
    Idele.map σ.toRingHom (reflex η x j) =
      ∏ θ : Gal(E/ℚ), Idele.map θ.toRingHom x ^ η ((θ⁻¹).toAlgHom.comp σ) j
  time_reflex {n : ℕ} {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
      (η : Cochar n (F →ₐ[ℚ] E)) (x : Idele E) (j) :
    Idele.time F (reflex η x j) = Idele.time E x ^ ∑ σ, η σ j

end OAI.NumberTheory.Langlands.LatticeModifications.Tori
