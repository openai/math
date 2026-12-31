module

public import OAI.NumberTheory.Langlands.RingHom.Explicit
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Field
public import OAI.NumberTheory.Langlands.WeightMonodromy.Degree.Fibers

/-!
# Combine component bounds
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Degree

open Langlands

open Langlands.FRep

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
  {E : IntermediateField ℚ (AlgClosure ℚ)}
  {X V W : FRep (QpBar p) (AbsGal F)} {ι : AlgClosure ℚ →+* QpBar p}
  {σ τ : Gal(AlgClosure ℚ/E)}
open Subgroup (zpowers mem_zpowers)
variable {Γ : Type} [Group Γ]


variable {π : AbsGal F →* Γ} {δ : Γ} {J Ω : Type}

/-- Encode the action on a component, with slack Ω. -/
def Record (X : FRep (QpBar p) (AbsGal F)) (ι : AlgClosure ℚ →+* QpBar p)
    (f : J → Gal(AlgClosure ℚ/E)) (y : Fiber π δ) (r : ℕ) (Ω : Type) : Prop :=
  ∃ c : J → Ω → Fin r.factorial,
    (∀ i, Function.Injective (c i)) ∧
    ∀ i j u v, c i u = c j v → On X ι (f i) (f j) y

omit [NumberField F] in
theorem record_of_code {f : J → Gal(AlgClosure ℚ/E)} {y : Fiber π δ} {r : ℕ}
    {R : Type} [Finite R] (hr : Nat.card R ≤ r)
    (c : J → Ω → Equiv.Perm R) (hc : ∀ i, Function.Injective (c i))
    (h : ∀ i j u v, c i u = c j v → On X ι (f i) (f j) y) :
    Record X ι f y r Ω := by
  classical
  let := Fintype.ofFinite R
  obtain ⟨e⟩ : Nonempty (Equiv.Perm R ↪ Fin r.factorial) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_perm, Fintype.card_fin]
    exact Nat.factorial_le (by simpa [Nat.card_eq_fintype_card] using hr)
  exact ⟨fun i => e ∘ c i, fun i => e.injective.comp (hc i),
    fun i j u v he => h i j u v (e.injective he)⟩

theorem count [Finite Γ] [TraceTheorem] (h : HY X ι E) (q : QuotOK X π)
    (f : J → Gal(AlgClosure ℚ/E))
    (hf : ∀ i j, (∀ t ∈ dataField X ι E, f i t = f j t) → i = j)
    (y : ∀ i, Fiber π (delta i)) {r : ℕ}
    (first : Record X ι f (y (cOne Γ)) r Ω)
    (all : ∀ i, Record X ι f (y i) X.dim Unit) :
    Nat.card J * Nat.card Ω ≤
      r.factorial * X.dim.factorial ^ (Nat.card (Classes Γ) - 1) := by
  classical
  obtain ⟨c,hc,a⟩ := first
  choose d _ b using all
  let g : J × Ω → Fin r.factorial × ({i // i ≠ cOne Γ} → Fin X.dim.factorial) :=
    fun (j,w) => (c j w, fun i => d i j ())
  have t := Nat.card_le_card_of_injective g (by
    rintro ⟨j,u⟩ ⟨k,v⟩ he
    have e := congrArg Prod.fst he
    have ha : ∀ i, On X ι (f j) (f k) (y i) := by
      intro i
      by_cases hi : i = cOne Γ
      · subst i; exact a j k u v e
      exact b i j k () () (congrFun (congrArg Prod.snd he) ⟨i,hi⟩)
    obtain rfl : j = k := hf j k (agree_dataField h (agree_all q h y ha))
    exact Prod.ext rfl (hc j e))
  have co : Nat.card {i // i ≠ cOne Γ} = Nat.card (Classes Γ) - 1 := by
    let := Fintype.ofFinite (Classes Γ)
    simp [Nat.card_eq_fintype_card, Fintype.card_subtype_compl]
  simpa [Nat.card_prod,Nat.card_fun,co] using t

/-- Relative degree. -/
def rel (E D : IntermediateField ℚ (AlgClosure ℚ)) (h : E ≤ D) : ℕ :=
  (IntermediateField.inclusion h).toRingHom.degree

private theorem familyAux (E D k : Type) [Field E] [Field D] [Field k]
    [CharZero E] [CharZero D] [Algebra E D] [Algebra D k] [Algebra E k]
    [IsScalarTower E D k] [FiniteDimensional ℚ D] [IsAlgClosed k] [Normal E k] :
    ∃ f : Fin (Module.finrank E D) → Gal(k/E),
      ∀ a b, (∀ t, f a (algebraMap D k t) = f b (algebraMap D k t)) → a = b := by
  have : FiniteDimensional E D := Module.Finite.of_restrictScalars_finite ℚ _ _
  let g := (Fintype.equivFinOfCardEq (AlgHom.card E D k)).symm
  let f := fun i => (g i).liftNormal k
  refine ⟨fun i => AlgEquiv.ofBijective (f i) (AlgHom.normal_bijective _ _ _ (f i)), ?_⟩
  intro a b hab
  apply g.injective
  ext x
  exact ((g a).liftNormal_commutes k x).symm.trans ((hab x).trans
    ((g b).liftNormal_commutes k x))

theorem existsFamily (E D : IntermediateField ℚ (AlgClosure ℚ)) (h : E ≤ D)
    [FiniteDimensional ℚ D] :
    ∃ f : Fin (rel E D h) → Gal(AlgClosure ℚ/E),
      ∀ a b, (∀ t ∈ D, f a t = f b t) → a = b := by
  let := (IntermediateField.inclusion h).toRingHom.toAlgebra
  have : IsScalarTower E D (AlgClosure ℚ) := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  obtain ⟨f,hf⟩ := familyAux E D (AlgClosure ℚ)
  exact ⟨f, fun a b hab => hf a b fun t => hab _ t.property⟩
