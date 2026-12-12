module

public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.ImplicitEquations
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.CoefficientSpaces
public import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.NegativeTwists
import OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.NilpotentLifting
import OAI.NumberTheory.Vojta.Geometry.WittTransition.ElementaryMatrices
import OAI.NumberTheory.Transcendence.Fields.Kaehler

/-!
Spreading: choose data over finitely generated rings so that all identities
can be transferred simply by applying ring homomorphisms. The list of
functions in the certificate is chosen here and will not change as jet
length and scale vary.

* `spread_table` secures `Table` by enlarging the list in F (closing
  for the multiplication table with a common denominator cleared)
  and then taking the list of scalars in k sufficiently large.
* `spread_frame` secures `Wire` whenever both lists are sufficiently
  large. This spreads simple equations and their derivative data,
  as well as Gaussian elimination (`Jacobian.factor_spread`).
* `prepare` combines these by eventuality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate

open Filter hiding map
open MvPolynomial KaehlerDifferential

variable {I k F A : Type} [Fintype I] [Field k] [Field F] [Algebra k F]

private lemma contains {J V : Type} [Finite J] (v : J → V) :
    ∀ᶠ S : Finset V in atTop, ∀ i, v i ∈ S := by
  classical
  rw [eventually_all]
  exact fun i => (eventually_ge_atTop {v i}).mono fun _ h => h (by simp)


private lemma spread_poly {J : Type} (P : MvPolynomial J k) :
    ∀ᶠ D : Finset k in atTop, ∀ {Λ : Type} [CommRing Λ] (ρ : Λ →+* k),
      ↑D ⊆ Set.range ρ → ∃ Q, map ρ Q = P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    filter_upwards [eventually_ge_atTop ({a} : Finset k)] with D hd Λ _ ρ h
    obtain ⟨x, rfl⟩ := h (hd (Finset.mem_singleton_self a))
    exact ⟨C x, map_C ..⟩
  | add _ _ ha hb =>
    filter_upwards [ha, hb] with D ha hb Λ _ ρ h
    obtain ⟨a, rfl⟩ := ha ρ h
    obtain ⟨b, rfl⟩ := hb ρ h
    exact ⟨_, map_add _ a b⟩
  | mul_X _ i ha =>
    filter_upwards [ha] with D ha Λ _ ρ h
    obtain ⟨a, rfl⟩ := ha ρ h
    exact ⟨a * X i, by rw [map_mul, map_X]⟩

private lemma descend {Λ T J : Type} [CommRing Λ] [CommRing T]
    (ρ : Λ →+* k) (φ : T →+* F) (c : Λ →+* T)
    (hc : φ.comp c = (algebraMap k F).comp ρ)
    (x : J → T) (p : MvPolynomial J Λ) :
    φ (eval₂Hom c x p) = aeval (φ ∘ x) (map ρ p) := by
  rw [map_eval₂Hom, hc, aeval_def, eval₂_map]
  rfl

/-! Multiplication table. -/


/-- Enlarge to a list spanning a finite algebra. -/
private lemma span_algebra [Algebra.IsAlgebraic k F] (S : Finset F) :
    ∃ V : Finset F, S ⊆ V ∧ 1 ∈ V ∧ ∀ i j : ↥V, ∃ c : ↥V → k,
      (i : F) * (j : F) = ∑ l, algebraMap k F (c l) * (l : F) := by
  classical
  let B := Algebra.adjoin k (S : Set F)
  obtain ⟨u, hu⟩ : B.toSubmodule.FG :=
    fg_adjoin_of_finite S.finite_toSet (fun x _ => Algebra.IsIntegral.isIntegral x)
  let V := insert 1 (S ∪ u)
  refine ⟨V, fun _ hi => Finset.mem_insert_of_mem (Finset.mem_union_left _ hi),
       Finset.mem_insert_self .., fun i j => ?_⟩
  have hv : ↑V ⊆ (B : Set F) := by
    rw [Finset.coe_insert, Finset.coe_union]
    refine Set.insert_subset (B.one_mem) (Set.union_subset Algebra.subset_adjoin ?_)
    exact Submodule.span_le.mp hu.le
  have hp : (i : F) * (j : F) ∈ Submodule.span k (Set.range (Subtype.val : ↥V → F)) := by
    have incl : (u : Set F) ⊆ V :=
      fun _ hi => Finset.mem_insert_of_mem (Finset.mem_union_right _ hi)
    rw [Subtype.range_val]
    apply Submodule.span_mono incl
    rw [hu]
    exact B.mul_mem (hv i.2) (hv j.2)
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).mp hp
  exact ⟨c, by simpa [Algebra.smul_def] using hc.symm⟩


omit [Fintype I] in
open scoped IntermediateField.algebraAdjoinAdjoin in
private lemma common_denom {J : Type} [Finite J] (t : I → F)
    (u : J → IntermediateField.adjoin k (Set.range t)) :
    ∃ z : F, ∀ i, ∃ P : MvPolynomial I k, (u i : F) = z * aeval t P := by
  let B := Algebra.adjoin k (Set.range t)
  let K := IntermediateField.adjoin k (Set.range t)
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ↥B) u
  obtain ⟨z, hz⟩ := isUnit_iff_exists_inv'.mp
    (IsLocalization.map_units (S := ↥K) (M := nonZeroDivisors ↥B) d)

  refine ⟨z, fun i => ?_⟩
  obtain ⟨x, hx⟩ := hd i
  rw [Algebra.smul_def] at hx
  have hm : (x : F) ∈ (aeval (R := k) t).range := by
    rw [aeval_range]
    exact x.2
  obtain ⟨P, hP⟩ := hm
  refine ⟨P, ?_⟩
  change aeval t P = _ at hP
  rw [hP]
  change (u i : F) = ((z * algebraMap B K x : K) : F)
  rw [hx, ← mul_assoc, hz, one_mul]


omit [Fintype I] in
private lemma field_table {t : I → F} (ht : IsTranscendenceBasis k t) (S₀ : Finset F) :
    ∃ S, S₀ ⊆ S ∧ ∃ z ∈ S, ∃ V : Finset F, V ⊆ S ∧ 1 ∈ V ∧
    ∀ x : ↥S, ∀ i : ↥V, ∃ P : ↥V → MvPolynomial I k,
      (x : F) * (i : F) = z * ∑ j, aeval t (P j) * (j : F) := by
  classical
  have := ht.isAlgebraic_field
  obtain ⟨V, hV, h1, h⟩ := span_algebra (k := ↥(IntermediateField.adjoin k (Set.range t))) S₀
  choose u hu using h
  obtain ⟨z, hz⟩ := common_denom t (fun (x, i, j) => u x i j)
  let S := insert z V
  refine ⟨S, hV.trans (Finset.subset_insert ..), z, Finset.mem_insert_self ..,
    V, Finset.subset_insert .., h1, ?_⟩
  rintro ⟨x, hx⟩ i
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact ⟨(fun j => if j = i then 1 else 0), by simp [apply_ite, ite_mul]⟩
  let a : ↥V := ⟨x, h⟩
  choose P hP using fun j => hz (a, i, j)
  refine ⟨P, (hu a i).trans ?_⟩
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [← mul_assoc, ← hP]; rfl

omit [Fintype I] in
private lemma spread_table {t : I → F} (ht : IsTranscendenceBasis k t) (S₀ : Finset F) :
    ∃ S : Finset F, S₀ ⊆ S ∧ ∀ᶠ D : Finset k in atTop,
      ∀ {Λ T : Type} [CommRing Λ] [CommRing T]
        (ρ : Λ →+* k) (φ : T →+* F) (c : Λ →+* T) (s : Set T) (t' : I → T),
        φ.comp c = (algebraMap k F).comp ρ →
        ↑D ⊆ Set.range ρ → φ '' s = S → Function.Injective φ → φ ∘ t' = t →
          Nonempty (Table c s t') := by
  classical
  obtain ⟨S, hS, z, hz, V, hV, h1, h⟩ := field_table ht S₀
  choose P hP using h
  refine ⟨S, hS, ?_⟩
  filter_upwards [eventually_all.mpr fun x => eventually_all.mpr fun i =>
    eventually_all.mpr fun j => spread_poly (P x i j)] with D hD
  intro Λ T _ _ ρ φ c s t' hc hd hs inj ht'
  choose Q hQ using fun x i j => hD x i j ρ hd
  choose v _ hv using fun i : ↥V => hs.ge (hV i.2)
  obtain ⟨z', _, hz'⟩ : z ∈ φ '' s := hs.symm ▸ hz

  obtain ⟨C, hC⟩ := Finite.exists_le (fun (x, i, j) => (Q x i j).totalDegree)
  refine ⟨{ J := ↥V
            v := v
            one := ⟨⟨1, h1⟩, inj ((hv _).trans (map_one φ).symm)⟩
            z := z'
            C := C
            step := ?_ }⟩
  intro x hx i
  have mem : φ x ∈ S := by
    rcases hx with rfl | h
    · rw [map_one]; exact hV h1
    · exact hs.le ⟨x, h, rfl⟩
  let a : ↥S := ⟨φ x, mem⟩
  refine ⟨Q a i, fun j => hC (a, i, j), inj ?_⟩
  simp only [map_mul, map_sum, hz', hv, descend ρ φ c hc, hQ, ht']
  exact hP a i

/-! Preparing a frame. -/

variable [DecidableEq I]

private lemma two_term (U : TargetData k F I A) (x : F) (i : I)
    (P : MvPolynomial (Option I) k) :
    let e := aeval (R := k) (Option.elim' x U.t)
    U.b.coord i (D k F (e P)) =
      e (pderiv (some i) P) + e (pderiv none P) * U.b.coord i (D k F x) := by
  dsimp only
  induction P using MvPolynomial.induction_on with
  | C => simp
  | add _ _ hp hq => simp only [map_add, hp, hq]; ring
  | mul_X _ j hp =>
    simp only [map_mul, Derivation.leibniz, map_add, map_smul, smul_eq_mul, hp, aeval_X]
    cases j with
    | none => simp; ring
    | some r =>
      rcases eq_or_ne r i with rfl|h <;>
        simp [← U.hb, *] <;> ring


private lemma spread_frame [CharZero F] (U : TargetData k F I A)
    (ht : IsTranscendenceBasis k U.t) (a : A) :
    ∀ᶠ S : Finset F in atTop, ∀ᶠ D : Finset k in atTop,
      ∀ {Λ T : Type} [CommRing Λ] [CommRing T]
        (ρ : Λ →+* k) (φ : T →+* F) (c : Λ →+* T) (s : Set T)
        (t y g : I → T) (j : T),
        φ.comp c = (algebraMap k F).comp ρ →
        ↑D ⊆ Set.range ρ → φ '' s = S → Function.Injective φ →
        φ ∘ t = U.t → φ ∘ y = U.f a → (∀ i, φ (g i) = (U.f a i)⁻¹) → φ j = U.jac a →
          Nonempty (Wire c s t y g j) := by
  classical
  choose P eq ne using fun i => simple_equation ht (U.f a i)
  let l i := (aeval (Option.elim' (U.f a i) U.t) (pderiv none (P i)))⁻¹
  let b i r := U.b.coord r (D k F (U.f a i))
  let M := Matrix.of fun i r => b i r / U.f a i
  obtain ⟨f, _, fact⟩ := Jacobian.factor_spread M (U.hne a)
  filter_upwards [eventually_ge_atTop f, contains U.t, contains (U.f a),
    contains (fun i => (U.f a i)⁻¹), contains l, contains (Function.uncurry b),
    contains (Function.uncurry (M⁻¹ : Matrix I I F))] with S hfactor htS hyS hgS hlS hbS hnS
  filter_upwards [eventually_all.mpr fun i => spread_poly (P i)] with d hd
  intro Λ T _ _ ρ φ c s t y g j hc hρ hs inj ht hy hg hj

  choose Q eQ using fun i => hd i ρ hρ
  choose L hL eL using fun i => hs.ge (hlS i)
  choose B hB eB using fun i r => hs.ge (hbS (i, r))
  choose N hN eN using fun i r => hs.ge (hnS (i, r))
  change ∀ i r, φ (B i r) = b i r at eB
  obtain ⟨ls, -, eM, hls⟩ := fact φ inj s (fun _ hx => hs.ge (hfactor hx))
  have pt (i) : φ ∘ Option.elim' (y i) t = Option.elim' (U.f a i) U.t := by
    funext r; cases r with
    | none => exact congrFun hy i
    | some r => exact congrFun ht r
  refine ⟨{
    P := Q
    eq_zero := ?_
    L := L
    d_none := ?_
    B := B
    d_some := ?_
    M := ls.prod
    entry := ?_
    det := ?_
    N := Matrix.of N
    right_inv := ?_
    ls := ls
    prod := rfl
    small := hls
    contains := ?_
    mat_mem := fun i r => ⟨hB i r, hN i r⟩
  }⟩
  · intro i
    apply inj
    rw [descend ρ φ c hc, pt, eQ, eq, map_zero]
  · intro i
    apply inj
    rw [map_mul, eL, descend ρ φ c hc, pt, ← pderiv_map, eQ, map_one]
    exact inv_mul_cancel₀ (ne i)
  · intro i r
    apply inj
    rw [map_mul, eL, descend ρ φ c hc, pt, ← pderiv_map, eQ, map_neg, eB]
    have h := two_term U (U.f a i) r (P i)
    dsimp only at h
    rw [eq, map_zero, map_zero] at h
    rw [eq_neg_of_add_eq_zero_left h.symm, mul_neg, ← mul_assoc,
      show l i * _ = 1 from inv_mul_cancel₀ (ne i), one_mul]
  · intro i r
    apply inj
    rw [map_mul, hg, eB]
    change φ.mapMatrix ls.prod i r = _
    rw [eM]
    exact div_eq_inv_mul ..
  · apply inj
    rw [RingHom.map_det, eM, hj]
    rfl
  · have hN' : φ.mapMatrix (Matrix.of N) = M⁻¹ := Matrix.ext fun i r => eN i r
    have e : φ.mapMatrix (ls.prod * Matrix.of N) = φ.mapMatrix 1 := by
      rw [map_mul, map_one, eM, hN']
      exact Matrix.mul_nonsing_inv M (isUnit_iff_ne_zero.mpr (U.hne a))
    exact Matrix.ext fun i r => inj (congrArg (fun m => m i r) e)
  · have sub {x : T} (h : φ x ∈ S) : x ∈ s := by
      obtain ⟨x', hx', e⟩ := hs.ge h
      exact inj e ▸ hx'
    intro i
    have ht' : φ (t i) = _ := congrFun ht i
    have hy' : φ (y i) = _ := congrFun hy i
    exact ⟨sub (ht'.symm ▸ htS i), sub (hy'.symm ▸ hyS i),
      sub ((hg i).symm ▸ hgS i), hL i⟩

/-! Assembly. -/

private lemma models (S : Finset F) (d : Finset k) :
    ∃ (Λ : Subalgebra ℤ k) (T : Subalgebra ℤ F) (c : Λ →+* T) (gen : ↥S → T),
      Algebra.FiniteType ℤ Λ ∧ Algebra.FiniteType ℤ T ∧
      (T : Set F) ⊆ Algebra.adjoin k (S : Set F) ∧
      (∀ x, (c x : F) = algebraMap k F x) ∧
      (∀ x, (gen x : F) = x) ∧ (d : Set k) ⊆ Set.range (Subtype.val : Λ → k) := by
  let i := IsScalarTower.toAlgHom ℤ k F
  let Λ := Algebra.adjoin ℤ (d : Set k)
  let T := Algebra.adjoin ℤ ((S : Set F) ∪ i '' d)
  have h : Λ ≤ T.comap i := Algebra.adjoin_le (fun x hx =>
    Algebra.subset_adjoin (Or.inr ⟨x, hx, rfl⟩))
  refine ⟨Λ, T, ((i.comp Λ.val).codRestrict T (fun x => h x.2)).toRingHom,
    fun x => ⟨x, Algebra.subset_adjoin (Or.inl x.2)⟩,
    Algebra.FiniteType.adjoin_of_finite d.finite_toSet,
    Algebra.FiniteType.adjoin_of_finite (S.finite_toSet.union (d.finite_toSet.image i)),
    ?_, fun _ => rfl, fun _ => rfl, fun x hx => ⟨⟨x, Algebra.subset_adjoin hx⟩, rfl⟩⟩
  change T ≤ (Algebra.adjoin k (S : Set F)).restrictScalars ℤ
  apply Algebra.adjoin_le
  change _ ⊆ (Algebra.adjoin k (S : Set F) : Set F)
  rintro x (hx | ⟨y, _, rfl⟩)
  · exact Algebra.subset_adjoin hx
  · exact Subalgebra.algebraMap_mem (Algebra.adjoin k (S : Set F)) y

/-- The spread data needed for all lengths and scales. -/
lemma prepare [CharZero k] [Fintype A] (U : TargetData k F I A) :
    ∃ (S : Finset F), Covers U S ∧
    ∃ (Λ : Subalgebra ℤ k) (T : Subalgebra ℤ F) (c : Λ →+* T) (gen : ↥S → T)
      (t : I → ↥S) (y g : A → I → ↥S) (j : A → ↥S),
      Algebra.FiniteType ℤ Λ ∧ Algebra.FiniteType ℤ T ∧
      (T : Set F) ⊆ Algebra.adjoin k (S : Set F) ∧
      (∀ x, (c x : F) = algebraMap k F x) ∧
      (∀ x, (gen x : F) = x) ∧
      (∀ i, (t i : F) = U.t i) ∧ (∀ a i, (y a i : F) = U.f a i) ∧
      (∀ a i, (g a i : F) = (U.f a i)⁻¹) ∧ (∀ a, (j a : F) = U.jac a) ∧
      Nonempty (Table c (Set.range gen) (gen ∘ t)) ∧
      ∀ a, Nonempty (Wire c (Set.range gen) (gen ∘ t) (gen ∘ y a) (gen ∘ g a) (gen (j a))) := by
  classical
  have := charZero_of_injective_algebraMap (algebraMap k F).injective
  have ht : IsTranscendenceBasis k U.t := by
    rw [OAI.NumberTheory.Transcendence.Fields.tb_iff_li_span, ← show ⇑U.b = D k F ∘ U.t from funext U.hb]
    exact ⟨U.b.linearIndependent, U.b.span_eq⟩
  have hc : ∀ᶠ S : Finset F in atTop, Covers U S := by
    filter_upwards [contains U.t, contains (Function.uncurry U.f),
      contains (fun (a, i) => (U.f a i)⁻¹), contains U.jac, contains (fun a => (U.jac a)⁻¹)]
      with S h₁ h₂ h₃ h₄ h₅
    exact ⟨h₁, fun a i => h₂ (a, i), fun a i => h₃ (a, i), h₄, h₅⟩
  obtain ⟨S₀, hS₀⟩ := eventually_atTop.mp
    (hc.and (eventually_all.mpr (spread_frame U ht)))
  obtain ⟨S, le, hT⟩ := spread_table ht S₀
  obtain ⟨hc, he⟩ := hS₀ S le
  obtain ⟨d, hT, he⟩ := (hT.and (eventually_all.mpr he)).exists
  obtain ⟨Λ, T, c, gen, hΛ, hTf, hsub, hc', hg, hd⟩ := models S d
  refine ⟨S, hc, Λ, T, c, gen, fun i => ⟨_, hc.pilot i⟩, fun a i => ⟨_, hc.chart a i⟩,
    fun a i => ⟨_, hc.inv a i⟩, fun a => ⟨_, hc.jac a⟩, hΛ, hTf, hsub, hc', hg,
    fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl, ?_⟩

  let ρ := Λ.val.toRingHom
  let φ := T.val.toRingHom
  have heq : φ.comp c = (algebraMap k F).comp ρ := RingHom.ext hc'
  have hs : φ '' Set.range gen = S := by
    rw [← Set.range_comp, show φ ∘ gen = Subtype.val from funext hg, Subtype.range_val]
  constructor
  · exact hT ρ φ _ _ _ heq hd hs Subtype.val_injective (funext fun _ => hg _)
  · intro a
    exact he a ρ φ _ _ _ _ _ _ heq hd hs Subtype.val_injective (funext fun _ => hg _)
      (funext fun _ => hg _) (fun _ => hg _) (hg _)

end OAI.NumberTheory.Vojta.Geometry.DenseOpen.WittTransfer.TwistCertificate
