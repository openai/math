module

public import OAI.NumberTheory.Transcendence.Exponential.Transport.Core
import OAI.NumberTheory.Transcendence.Exponential.Transport.PadicRound
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Operations
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.Nullstellensatz

/-!
# Specializing a transport row

We can ignore the parameter variety and work directly with equations the p-adic row
satisfies. Use the coordinates of period entries in any ℚ̅-basis of ℂ to phrase everything
in terms of linear relations over one fixed number field. Approximate the p-adic row
preserving *and reflecting* such relations, with bounded height. There is no analysis or
separation argument on the parameter variety or the right complex embeddings here.
-/

public section

namespace OAI.NumberTheory.Transcendence.Exponential.Transport
open Arith Module Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable {ι J : Type} [Fintype ι] [Fintype J]

namespace Round

variable (ρ : qbar →+* ℂ_[p])

private lemma finite_height (F : IntermediateField ℚ qbar) [NumberField F] (h : ℝ) :
    ({x | height x ≤ h} ∩ (F : Set qbar)).Finite := by
  have : {x : F | Height.logHeight₁ x ≤ h * Module.finrank ℚ F}.Finite :=
    Northcott.finite_le _
  apply (this.image F.val).subset
  rintro x ⟨(hx : height x ≤ h), hx'⟩
  let y : F := ⟨x, hx'⟩
  refine ⟨y, ?_, rfl⟩
  change height (F.val y) ≤ h at hx
  rwa [height_map, height_eq, div_le_iff₀ (by exact_mod_cast Module.finrank_pos)] at hx

/-- Every open set around x contains ρ-images of infinitely many numbers of bounded height.
Thus we can always approximate outside any given number field. -/
private lemma scalar (x : ℂ_[p]) :
    ∃ h : ℝ, ∀ ε : ℝ, 0 < ε →
      ∀ F : IntermediateField ℚ qbar, [NumberField F] →
        ∃ y : qbar, dist (ρ y) x < ε ∧ height y ≤ h ∧ y ∉ F := by
  -- choose scaler d making d*x norm < 1
  obtain ⟨d, hd, hx⟩ : ∃ d : qbar, d ≠ 0 ∧ ‖ρ d * x‖ < 1 := by
    have ht : Tendsto (fun n : ℕ => ‖(p : ℂ_[p]) ^ n * x‖) atTop (𝓝 0) := by
      have hp : ‖(p : ℂ_[p])‖ < 1 := by
        rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
        exact Padic.norm_p_lt_one
      simpa using ((tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp).mul_const x).norm
    obtain ⟨n, hn⟩ := (ht.eventually (gt_mem_nhds zero_lt_one)).exists
    refine ⟨(p : qbar)^n, pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out (p:=p.Prime)).ne_zero), ?_⟩
    simpa using hn
  refine ⟨3 + height d, fun ε he F _ => ?_⟩
  let Bad := ρ '' ({x | height x ≤ 3 + height d} ∩ (F : Set qbar))
  have hbad : Bad.Finite := (finite_height F _).image ρ
  let T := {u : ℂ_[p] | ‖ρ d * u‖ < 1} ∩ Metric.ball x ε
  have ho : IsOpen T :=
    (isOpen_lt (by fun_prop) continuous_const).inter Metric.isOpen_ball
  have hi : T.Infinite := infinite_of_mem_nhds x (ho.mem_nhds ⟨hx, Metric.mem_ball_self he⟩)
  obtain ⟨u, hu, hn⟩ := hi.exists_notMem_finite hbad
  have hr : ρ d ≠ 0 := (map_ne_zero _).mpr hd
  obtain ⟨δ, hδ, hs⟩ := Metric.mem_nhds_iff.mp <|
    ((ho.sdiff hbad.isClosed).preimage (continuous_id.div_const (ρ d))).mem_nhds
      (show (ρ d * u) / (ρ d) ∈ T \ Bad by
        rw [mul_div_cancel_left₀ _ hr]; exact ⟨hu, hn⟩)
  obtain ⟨z, hz, hi, hb⟩ := SmallPoly.round_padic ρ (ρ d * u) hu.1.le (δ/2) (by positivity)
  have hz' : ρ (z / d) ∈ T \ Bad := by
    rw [map_div₀]
    exact hs (Metric.mem_ball.mpr (by rw [dist_eq_norm]; exact hz.trans_lt (half_lt_self hδ)))
  have hy : height (z/d) ≤ 3 + height d := by
    apply (height_div_le z d).trans
    gcongr
    exact affineHeight_le_of_integral (by positivity) (fun _ => hi) (fun σ _ =>
      (hb σ).trans (by linarith [Real.add_one_le_exp 3]))
  exact ⟨z/d, hz'.1.2, hy, fun h => hz'.2 ⟨z/d, ⟨hy, h⟩, rfl⟩⟩

/-- Simultaneous approximation with linear independence. -/
private lemma independent (F : IntermediateField ℚ qbar) [NumberField F] (n : ℕ)
    (x : Fin n → ℂ_[p]) :
    ∃ h : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ y : Fin n → qbar, LinearIndependent F y ∧
        ∀ i, height (y i) ≤ h ∧ dist (ρ (y i)) (x i) < ε := by
  induction n with
  | zero => exact ⟨0, fun _ _ => ⟨0, linearIndependent_empty_type, fun i => Fin.elim0 i⟩⟩
  | succ n ih =>
    obtain ⟨h₀, h⟩ := scalar ρ (x 0)
    obtain ⟨h₁, ih⟩ := ih (x ∘ Fin.succ)
    refine ⟨max h₀ h₁, fun ε he => ?_⟩
    obtain ⟨y, hy, hy'⟩ := ih ε he
    let E := IntermediateField.adjoin F (Set.range y)
    have : Module.Finite F E :=
      IntermediateField.finiteDimensional_adjoin (fun x _ =>
        (Algebra.IsIntegral.isIntegral (R := ℚ) x).tower_top)
    have : NumberField (E.restrictScalars ℚ) := NumberField.of_module_finite F E
    obtain ⟨z, hz, hz', hn⟩ := h ε he (E.restrictScalars ℚ)
    refine ⟨Fin.cons z y, linearIndependent_finCons.mpr ⟨hy, ?_⟩, ?_⟩
    · have : Submodule.span F (Set.range y) ≤ E.toSubalgebra.toSubmodule :=
        Submodule.span_le.mpr (IntermediateField.subset_adjoin _ _)
      exact fun hz => hn (this hz)
    · intro i
      cases i using Fin.cases with
      | zero => exact ⟨le_max_of_le_left hz', hz⟩
      | succ i =>
        rw [Fin.cons_succ]
        exact ⟨le_max_of_le_right (hy' i).1, (hy' i).2⟩

private lemma factor (k : Type*) [Field k] {M : Type*} [AddCommGroup M] [Module k M]
    (x : ι → M) :
    ∃ (n : ℕ) (t : Fin n → M), LinearIndependent k t ∧
      ∃ a : ι → Fin n → k, ∀ i, x i = ∑ j, a i j • t j := by
  let V := Submodule.span k (Set.range x)
  let x' (i : ι) : V := ⟨x i, Submodule.subset_span (Set.mem_range_self _)⟩
  have : Module.Finite k V := Module.Finite.span_of_finite _ (Set.finite_range x)
  let b := Module.finBasis k V
  refine ⟨_, V.subtype ∘ b, b.linearIndependent.map' _ (by simp), fun i => b.repr (x' i), fun i => ?_⟩
  simpa only [map_sum, map_smul] using! congrArg V.subtype (b.sum_repr (x' i)).symm

private lemma kernel {k : Type*} [Field k] {M : Type*} [AddCommGroup M] [Module k M]
    {x : ι → M} {t : J → M} {a : ι → J → k}
    (ht : LinearIndependent k t) (hx : ∀ i, x i = ∑ j, a i j • t j) (c : ι → k) :
    ∑ i, c i • x i = 0 ↔ ∀ j, ∑ i, c i * a i j = 0 := by
  simp_rw [hx, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul]
  exact ⟨Fintype.linearIndependent_iff.mp ht _, fun h => by simp [h]⟩

/-- Approximate preserving and reflecting linear relations over a fixed number field, with
bounded height. -/
lemma preserve (F : IntermediateField ℚ qbar) [NumberField F] (x : ι → ℂ_[p]) :
    ∃ h : ℝ, ∀ ε : ℝ, 0 < ε →
      ∃ y : ι → qbar, affineHeight y ≤ h ∧ dist (ρ ∘ y) x < ε ∧
        ∀ c : ι → qbar, (∀ i, c i ∈ F) →
          (y ⬝ᵥ c = 0 ↔ x ⬝ᵥ (ρ ∘ c) = 0) := by
  let := (ρ.comp F.val.toRingHom).toAlgebra
  obtain ⟨n, t, ht1, b, hb⟩ := factor F x
  obtain ⟨h, ht⟩ := independent ρ F n t
  let a (i : ι) (j : Fin n) : qbar := b i j
  refine ⟨∑ i, (Real.log n + ∑ j, (height (a i j) + h)), fun ε he => ?_⟩
  -- Choose the basis-value accuracy by continuity.
  let L (z : Fin n → ℂ_[p]) (i : ι) := ∑ j, ρ (a i j) * z j
  have hl : Continuous L := by unfold L; fun_prop
  have hlt : L t = x := funext fun i => (hb i).symm
  obtain ⟨δ, hd, hδ⟩ := Metric.continuous_iff.mp hl t ε he
  obtain ⟨z, hz, hz'⟩ := ht δ hd
  let y (i : ι) := ∑ j, a i j * z j
  refine ⟨y, ?_, ?_, ?_⟩
  · apply (affineHeight_le_sum _).trans
    refine Finset.sum_le_sum (fun i _ => ?_)
    apply (height_sum_le _ _).trans
    rw [Finset.card_univ, Fintype.card_fin]
    exact add_le_add le_rfl <| Finset.sum_le_sum (fun j _ =>
      (height_mul_le _ _).trans (add_le_add le_rfl (hz' j).1))
  · have : ρ ∘ y = L (ρ ∘ z) := by ext; simp [y, L]
    rw [this]
    have htz : dist (ρ ∘ z) t < δ := (dist_pi_lt_iff hd).mpr (fun j => (hz' j).2)
    simpa [hlt] using hδ _ htz
  · intro c hc
    rw [dotProduct_comm _ c, dotProduct_comm x]
    let c' (i : ι) : F := ⟨c i, hc i⟩
    have hy (i) : y i = ∑ j, b i j • z j := rfl
    exact (kernel hz hy c').trans (kernel ht1 hb c').symm

end Round

namespace Specialize

open Matrix Drive

open scoped RingTheory in
private theorem vanishing {k A : Type*} [Field k] [IsAlgClosed k] [CommRing A]
    [Algebra k A] [Algebra.FiniteType k A]
    (x : A) (h : ∀ z : A →ₐ[k] k, z x = 0) : IsNilpotent x := by
  have : IsJacobsonRing A := isJacobsonRing_of_finiteType (A := k)
  rw [← mem_nilradical]
  change x ∈ (⊥ : Ideal A).radical
  rw [Ideal.radical_eq_jacobson, Ideal.jacobson, Ideal.mem_sInf]
  rintro I ⟨_, hI⟩
  let := Ideal.Quotient.field I
  have : Module.Finite k (A ⧸ I) := finite_of_algHom_finiteType_of_isJacobsonRing (.id _ _)
  let f : (A ⧸ I) →ₐ[k] k := IsAlgClosed.lift
  exact Ideal.Quotient.eq_zero_iff_mem.mp <|
    (map_eq_zero f).mp (h (f.comp (Ideal.Quotient.mkₐ k I)))

/-- Transfer identities in regular functions to the p-adic specialization. -/
private theorem transport (ρ : qbar →+* ℂ_[p])
    {A : Type} [CommRing A] [Algebra qbar A] [Algebra.FiniteType qbar A]
    (z : A →+* ℂ_[p]) (hz : z.comp (algebraMap qbar A) = ρ)
    (β : ι → A) (c : ι → qbar)
    (h : ∀ w : A →ₐ[qbar] qbar, (w ∘ β) ⬝ᵥ c = 0) :
    (z ∘ β) ⬝ᵥ (ρ ∘ c) = 0 := by
  subst ρ
  have hn : IsNilpotent (β ⬝ᵥ (algebraMap qbar A ∘ c)) :=
    vanishing (k := qbar) _ (fun w => by simpa [dotProduct] using h w)
  simpa [dotProduct] using isNilpotent_iff_eq_zero.mp (hn.map z)

variable {K : IntermediateField ℚ ℂ} [DecidableEq ι]

-- Express row-vanishing as finitely many equations testing the input row against
-- coefficient columns c(v) defined over a fixed number field.

set_option backward.isDefEq.respectTransparency false in
private theorem equations [NumberField K] (V : Vertex K ι) (α : ι → qbar) :
    ∃ F : IntermediateField ℚ ℂ, NumberField F ∧ K ≤ F ∧
      (∀ i, α i ∈ qPart F) ∧
      ∃ (n : ℕ) (c : (ι → ℚ) → Fin n → ι → qbar),
        (∀ v j i, c v j i ∈ qPart F) ∧
        ∀ v y, row V (qbar.val ∘ y) v = 0 ↔ ∀ j, y ⬝ᵥ (c v j) = 0 := by
  obtain ⟨n, t, ht, a, ha⟩ := Round.factor qbar (Function.uncurry V.P.val)
  let S := Set.range α ∪ Set.range (Function.uncurry a)
  let E := IntermediateField.adjoin ℚ S
  let F := K ⊔ E.map qbar.val
  have hfin : S.Finite := (Set.finite_range _).union (Set.finite_range _)
  have : Module.Finite ℚ E :=
    IntermediateField.finiteDimensional_adjoin (fun _ _ => Algebra.IsIntegral.isIntegral _)
  have : NumberField E := NumberField.of_module_finite ℚ E
  have hs {x} (hx : x ∈ S) : x ∈ qPart F :=
    show (x : ℂ) ∈ F from (show E.map qbar.val ≤ F from le_sup_right)
      ⟨x, IntermediateField.subset_adjoin _ _ hx, rfl⟩
  refine ⟨F, inferInstance, le_sup_left, fun i => hs (.inl (Set.mem_range_self _)),
    n, fun v j i => ∑ k, (v k : qbar) * a (i,k) j, ?_, ?_⟩
  · intro v j i
    exact sum_mem (fun k _ => mul_mem (by simp) (hs (.inr ⟨((i,k),j),rfl⟩)))
  · intro v y
    have hv (i) :
        (V.P.val *ᵥ fun k => (v k : ℂ)) i =
        ∑ j, (∑ k, (v k : qbar) * a (i,k) j) • t j := by
      simp_rw [Finset.sum_smul]
      rw [Finset.sum_comm]
      simp_rw [mul_smul, ← Finset.smul_sum, ← ha]
      simp [mulVec, dotProduct, Algebra.smul_def, mul_comm]
    exact Round.kernel ht hv y

theorem rows [NumberField K]
    (X : Pair K p ι) (ρ : qbar →+* ℂ_[p]) (α : ι → qbar)
    {A : Type} [CommRing A] [Algebra qbar A] [Algebra.FiniteType qbar A]
    (z : A →+* ℂ_[p]) (hz : z.comp (algebraMap qbar A) = ρ)
    (β : ι → A) (hβ : z ∘ β = X.rowP ρ α) :
    ∃ W, familyKernel X.right β ≤ W ∧ ApproxRows X ρ α W := by
  obtain ⟨F, _, hK, hα, n, c, hc, heq⟩ := equations X.right α
  obtain ⟨h, hx⟩ := Round.preserve ρ (qPart F) (X.rowP ρ α)
  let test (v) := ∀ j, X.rowP ρ α ⬝ᵥ (ρ ∘ c v j) = 0
  have happ (ε : ℝ) (he : 0 < ε) :
      ∃ y : ι → qbar, affineHeight y ≤ h ∧ ‖ρ ∘ y - X.rowP ρ α‖ < ε ∧
        ∀ (σ : GK F) v, row X.right (rightEmb σ ∘ y) v = 0 ↔ test v := by
    obtain ⟨y, hy, hd, hv⟩ := hx ε he
    rw [dist_eq_norm] at hd
    refine ⟨y, hy, hd, fun σ v => (heq v ((σ : GQ) ∘ y)).trans (forall_congr' fun j => ?_)⟩
    rw [← hv _ (hc v j)]
    have hfix (i) : (σ : GQ) (c v j i) = c v j i :=
      (mem_GK F).mp σ.prop _ (hc v j i)
    simpa only [dotProduct, map_sum, map_mul, hfix, Function.comp_apply] using
      (map_eq_zero (σ : GQ) (a := y ⬝ᵥ c v j))
  obtain ⟨y₀, _, _, hy₀⟩ := happ 1 zero_lt_one
  let W := LinearMap.ker (row X.right (rightEmb (1 : GK F) ∘ y₀))
  have hw (v) : v ∈ W ↔ test v := hy₀ 1 v
  refine ⟨W, ?_, F, inferInstance, hK, ?_, h, ?_⟩
  · intro v hv
    refine (hw v).mpr (fun j => ?_)
    rw [← hβ]
    refine transport ρ z hz β _ (fun w => (heq v (w ∘ β)).mp ?_ j)
    exact mem_familyKernel.mp hv ((Algebra.ofId qbar ℂ).comp w)
  · intro δ
    exact funext fun i => (mem_GK F).mp δ.prop _ (hα i)
  · intro ε hε
    obtain ⟨y, hy, hd, htest⟩ := happ ε hε
    exact ⟨y, hy, hd, fun σ => Submodule.ext fun v =>
      (htest σ v).trans (hw v).symm⟩

end Specialize

variable {K : IntermediateField ℚ ℂ} [DecidableEq ι]
variable (X : Pair K p ι) (ρ : qbar →+* ℂ_[p])

omit [DecidableEq ι] [Fintype ι] in
theorem ellSpan_mono (ℓ) : Monotone (ellSpan (ι := ι) ℓ) :=
  fun _ _ h => Submodule.span_mono (Set.image_mono h)

theorem Pair.CanMove.mono_right {X : Pair K p ι} {C W W' : Submodule ℚ (ι → ℚ)}
    (hw : X.CanMove C W) (hle : W' ≤ W) : X.CanMove C W' := by
  intro F _
  filter_upwards [hw F] with ℓ hℓ
  obtain ⟨δ, σ, hd, hs, h⟩ := hℓ
  exact ⟨δ, σ, hd, hs, le_bot_iff.mp
    ((inf_le_inf_left _ (ellSpan_mono ℓ hle)).trans (le_bot_iff.mpr h))⟩

theorem transportable_of_transfer (core : Transfer) [NumberField K]
    (h : X.Ready ρ) (sep : ∀ α : ι → qbar, Sep (row X.left (qbar.val ∘ α))) :
    X.Transportable ρ := by
  intro α A _ _ _ z hz β hβ C hc
  cases isEmpty_or_nonempty ι with
  | inl h =>
    intro F _
    filter_upwards with ℓ
    exact ⟨1, 1, (GK F).one_mem, (GK F).one_mem, Subsingleton.elim _ _⟩
  | inr hι =>
    obtain ⟨W, hle, hw⟩ := Specialize.rows X ρ α z hz β hβ
    exact (core K p ρ ι X h α (sep α) C W hc hw).mono_right hle

end OAI.NumberTheory.Transcendence.Exponential.Transport
