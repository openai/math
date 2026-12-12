module

import Mathlib.Algebra.Algebra.Hom.Rat
public import OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient.Spec
public import OAI.NumberTheory.Transcendence.Curves.Integrals.Comparison

/-!
# Intrinsic loop comparison

Put together the developments in `Curves` to construct and identify the
comparison of the coefficient-field specification.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient

open Curves KaehlerDifferential TensorProduct

variable {k A : Type} [Field k] [CommRing A] [Algebra k A]
variable {σ : k →+* ℂ}
variable {α : Type}

section Betti

variable {X : Type} [TopologicalSpace X] [Finite α]
variable (b : PathBasis X α) (x : X) (n : ℕ)

include b in
theorem betti_exists :
    ∃ e : (ℂ ⊗[ℚ] LoopRing ℚ x n) ≃ₐ[ℂ] TWords ℂ α n,
      ∀ p : FundamentalGroup X x,
        e (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p) = b.betti ℂ n p := by
  let i := b.loopEquiv ℚ x n
  let φ : TWords ℚ α n →ₐ[ℚ] TWords ℂ α n :=
    (Series.map (algebraMap ℚ ℂ)).toRatAlgHom
  let f := Algebra.TensorProduct.lift (Algebra.ofId ℂ (TWords ℂ α n)) (φ.comp i.toAlgHom)
    (fun z _ => Algebra.commutes z _)
  have f_loop (p : FundamentalGroup X x) :
      f (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p) = b.betti ℂ n p := by
    calc
      f (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p) =
          (Algebra.ofId ℂ (TWords ℂ α n)) 1 * (φ.comp i.toAlgHom) (LoopRing.of ℚ x n p) :=
        Algebra.TensorProduct.lift_tmul _ _ _ _ _
      _ = φ (b.betti ℚ n p) := by
        simp only [map_one, one_mul, AlgHom.comp_apply]
        exact congrArg φ (b.loopEquiv_of p)
      _ = _ := b.map_betti (algebraMap ℚ ℂ) p
  have surge : Function.Surjective f.toLinearMap := by
    rw [← LinearMap.range_eq_top, eq_top_iff, ← b.span_betti x x, Submodule.span_le]
    rintro _ ⟨p,rfl⟩
    exact ⟨1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p, f_loop p⟩
  let _ := Fintype.ofFinite (Word α n)
  have : Module.Finite ℚ (LoopRing ℚ x n) := Module.Finite.equiv i.symm.toLinearEquiv
  have inj : Function.Injective f.toLinearMap := by
    rwa [LinearMap.injective_iff_surjective_of_finrank_eq_finrank]
    rw [Module.finrank_baseChange, i.toLinearEquiv.finrank_eq,
      Module.finrank_eq_card_basis (Series.basis ℚ α n),
      Module.finrank_eq_card_basis (Series.basis ℂ α n)]
  exact ⟨AlgEquiv.ofBijective f ⟨inj,surge⟩, f_loop⟩

end Betti

theorem Ready.iff {ω : α → Ω[A⁄k]} : Ready ω ↔ IsFormBasis ω :=
  ⟨fun ⟨b,h⟩ => .of_basis b h, fun h => ⟨h.basis,h.basis_apply⟩⟩

section Comparison

variable [SmoothCurve k A] {ω : α → Ω[A⁄k]} {x : Sol σ A} {n : ℕ}

theorem correct_iff [IteratedComparison] (C : Comparisons x α n) :
    Correct ω C ↔ ∀ (p : FundamentalGroup _ x) (w : Word α n),
      (C (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p)).coeff w = regularWord p (w.val.map ω) := by
  constructor
  · intro h p w
    choose W hW using fun i => exists_omegaExpr (ω i)
    change πpath x x at p
    obtain ⟨p,rfl,-,hp⟩ := IteratedComparison.smooth p
    rw [h W hW p _ hp (by simp), ← IteratedComparison.word p hp (by simp),
      List.map_map, show omegaExpr k ∘ W = ω from funext hW]
  · intro h W hW p _ hp hh w
    rw [h, ← IteratedComparison.word p hp hh, List.map_map,
      show omegaExpr k ∘ W = ω from funext hW]

theorem Correct.unique [IteratedComparison] {C D : Comparisons x α n}
    (hc : Correct ω C) (hd : Correct ω D) : C = D := by
  suffices h : C.toAlgHom = D.toAlgHom from by
    apply AlgEquiv.ext
    have := DFunLike.congr_fun h
    exact this
  refine Algebra.TensorProduct.ext (by ext) (LoopRing.alg_ext fun p => ?_)
  apply Series.coeff_injective
  exact funext fun w => ((correct_iff _).mp hc p w).trans
    ((correct_iff _).mp hd p w).symm

variable [FreeCurve] [Curves.Perfect] [CurveConn]

theorem finite_hdR (h : GeoConn k A) (σ : k →+* ℂ) : Module.Finite k (HdR k A) := by
  have := h.connected σ
  exact PathBasis.finite_hdR σ

theorem Ready.finite (h : GeoConn k A) (σ : k →+* ℂ) (hw : Ready ω) : Finite α := by
  have := finite_hdR h σ
  exact Module.Finite.finite_basis (Ready.iff.mp hw).basis

variable [CurveTopo] [IteratedComparison]

theorem comparison (h : GeoConn k A) (hw : Ready ω) (x : Sol σ A) (n : ℕ) :
    Finite α ∧ Module.Finite ℚ (LoopRing ℚ x n) ∧
    ∃! C : Comparisons x α n, Correct ω C := by
  have := h.connected σ
  have := hw.finite h σ
  rw [Ready.iff] at hw
  obtain ⟨b⟩ := hw.pathBasis σ
  refine ⟨this, Module.Finite.equiv (b.loopEquiv ℚ x n).symm.toLinearEquiv, ?_⟩
  obtain ⟨e, he⟩ := betti_exists b x n
  have : IsAnalyticCurve (Sol σ A) := analyticCurve
  let l := LinearEquiv.ofBijective _ (b.bijective_comparison hw n x x)
  let E := AlgEquiv.ofLinearEquiv l (by change b.lift _ _ _ 1 = 1; simp)
    (fun f g => b.lift_mul _ _ _ _ f g)
  refine existsUnique_of_exists_of_unique ⟨e.trans E,(correct_iff _).mpr ?_⟩
    (fun _ _ => Correct.unique)
  intro p w
  rw [AlgEquiv.trans_apply, he]
  change (b.comparison _ _ _ _ _).coeff _ = _
  rw [b.comparison_betti]
  exact regularHolonomy_coeff ω n p w

end Comparison

section Membership

variable {ι : Type} {n : ℕ} [Finite α] {d : Module.Basis ι ℂ (TWords ℂ α n)}

theorem OverQbar.mem_iff (hd : OverQbar d) (F : IntermediateField qbar ℂ)
    (u : TWords ℂ α n) :
    (∀ i, d.repr u i ∈ F) ↔ ∀ w, u.coeff w ∈ F := by
  have mem (z : ℂ) : z ∈ Set.range (algebraMap F ℂ) ↔ z ∈ F :=
    ⟨by rintro ⟨⟨_,h⟩,rfl⟩; exact h, fun h => ⟨⟨z,h⟩,rfl⟩⟩
  let s := Series.basis ℂ α n
  have := Module.Finite.finite_basis d
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite (Word α n)
  have hs (_u) : _u ∈ Submodule.span F (Set.range s) ↔ ∀ w, _u.coeff w ∈ F := by
    simp only [s, Module.Basis.mem_span_iff_repr_mem, Series.basis_repr, mem, Series.coeff_eq]
  have eq : Submodule.span F (Set.range d) = Submodule.span F (Set.range s) := by
    have := Module.Finite.of_basis (s.restrictScalars F)
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le]
      rintro _ ⟨i,rfl⟩
      exact (hs _).mpr fun w => F.algebraMap_mem ⟨_,hd i w⟩
    · rw [Module.finrank_eq_card_basis (d.restrictScalars F),
        Module.finrank_eq_card_basis (s.restrictScalars F)]
      exact Fintype.card_congr (d.indexEquiv s)
  rw [← hs, ← eq, d.mem_span_iff_repr_mem F]; simp only [mem]

lemma span_loops {X : Type} [TopologicalSpace X] (x : X) :
    Submodule.span ℚ (Set.range (LoopRing.of ℚ x n)) = ⊤ := by
  rw [eq_top_iff]
  rintro u -
  obtain ⟨g,rfl⟩ := LoopRing.project_surjective n u
  induction g using MonoidAlgebra.induction_on with
  | of m => exact Submodule.subset_span ⟨m,rfl⟩
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
  | smul _ _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha

lemma spanned_all {X : Type} [AddCommGroup X] [Module ℚ X] {I : Type} (v : I → X)
    (h : Submodule.span ℚ (Set.range v) = ⊤)
    (f : X →ₗ[ℚ] ℂ) (F : IntermediateField qbar ℂ) :
    (∀ i, f (v i) ∈ F) ↔ (∀ x, f x ∈ F) := by
  refine ⟨fun H x => ?_, fun H i => H _⟩
  have hx : x ∈ Submodule.span ℚ (Set.range v) := by simp [h]
  induction hx using Submodule.span_induction with
  | mem _ hx => obtain ⟨i,rfl⟩ := hx; exact H i
  | zero => simp
  | add _ _ _ _ hu hv => rw [map_add]; exact add_mem hu hv
  | smul _ _ _ hu => rw [map_smul, Rat.smul_def]; exact F.mul_mem ((F.restrictScalars ℚ).algebraMap_mem _) hu

variable [SmoothCurve k A] [IteratedComparison] {ω : α → Ω[A⁄k]} {x : Sol σ A}

/-- Entries in F iff the comparison takes values in F on loop inputs,
in standard word coordinates. -/
theorem Correct.mem_iff {C : Comparisons x α n} (hc : Correct ω C)
    {κ : Type} (b : Module.Basis κ ℚ (LoopRing ℚ x n)) (hd : OverQbar d)
    (F : IntermediateField qbar ℂ) :
    (∀ i j, coefficients C b d i j ∈ F) ↔
      ∀ (p : FundamentalGroup _ x) (w : Word α n),
        regularWord p (w.val.map ω) ∈ F := by
  let g (i) : LoopRing ℚ x n →ₗ[ℚ] ℂ :=
    (((d.coord i).comp C.toLinearMap).restrictScalars ℚ).comp (mk ℚ _ _ 1)
  have step (i) : (∀ j, coefficients C b d i j ∈ F) ↔
      ∀ p, g i (LoopRing.of ℚ x n p) ∈ F :=
    (spanned_all b b.span_eq (g i) F).trans (spanned_all _ (span_loops x) _ _).symm
  simp_rw [step, ← (correct_iff _).mp hc]
  rw [forall_comm]
  exact forall_congr' (fun p => hd.mem_iff F (C (1 ⊗ₜ[ℚ] LoopRing.of ℚ x n p)))

omit [IteratedComparison] in
theorem overQbar_basis : OverQbar (Series.basis ℂ α n) := by
  classical
  intro i w
  rw [Series.coeff_eq, ← Series.basis_repr, Module.Basis.repr_self, Finsupp.single_apply]
  split <;> simp

end Membership

theorem ready_exists (k A : Type) [Field k] [CommRing A] [Algebra k A] :
    ∃ (α : Type) (ω : α → Ω[A⁄k]), Ready ω := by
  obtain ⟨ω,h⟩ := IsFormBasis.exists_of_basis (Module.Free.chooseBasis k (HdR k A))
  exact ⟨_,ω,Ready.iff.mpr h⟩

variable [FreeCurve] [Curves.Perfect] [CurveConn] [IteratedComparison] [SmoothCurve k A]

theorem Captured.words {F : IntermediateField qbar ℂ} {x : Sol σ A} {n : ℕ}
    (h : GeoConn k A) (hc : Captured x n F) :
    ∃ (α : Type) (_ : Fintype α) (ω : α → Ω[A⁄k]),
        Submodule.span k (Set.range (fun i => classOf k A (ω i))) = ⊤ ∧
        ∀ (γ : πpath x x) (w : List α), w.length ≤ n →
          regularWord γ (w.map ω) ∈ F := by
  obtain ⟨α,ω,hω,C,hc,_,_,b,d,hd,hF⟩ := hc
  have := hω.finite h σ
  exact ⟨_, Fintype.ofFinite α, ω, (Ready.iff.mp hω).span,
    fun p w hw => (hc.mem_iff b hd F).mp hF p ⟨w,hw⟩⟩

variable [OrdinaryLoopField]

theorem Correct.upper {x : Sol σ A} (h : GeoConn k A) (hx : ∀ f, x f ∈ qbar)
    {ω : α → Ω[A⁄k]} (hw : Ready ω)
    {n : ℕ} {C : Comparisons x α n} (hc : Correct ω C)
    {ι κ : Type} (b : Module.Basis κ ℚ (LoopRing ℚ x n))
    (d : Module.Basis ι ℂ (TWords ℂ α n)) (hd : OverQbar d) :
    ∀ i j, coefficients C b d i j ∈ periodField := by
  have := hw.finite h σ
  rw [hc.mem_iff b hd]
  exact fun p _ => OrdinaryLoopField.upper p _ hx hx

/-- Number-field counterpart to the lower inclusion input in
`OrdinaryLoopField`. -/
def NFLoopField : Prop :=
  ∀ F : IntermediateField qbar ℂ,
    (∀ (k : Type) [Field k] [NumberField k] (σ : k →+* ℂ)
      (L : Line k), 2 ≤ (L.poles σ).card →
      ∀ (B : Cover L), GeoConn k B →
      ∀ x : Sol σ B, (∀ f, x f ∈ Set.range σ) →
      ∀ n : ℕ, ∃ (α : Type) (_ : Fintype α) (ω : α → Ω[B⁄k]),
        Submodule.span k (Set.range (fun i => classOf k B (ω i))) = ⊤ ∧
        ∀ (γ : πpath x x) (w : List α), w.length ≤ n →
          regularWord γ (w.map ω) ∈ F) →
    periodField ≤ F

theorem LoopField.assemblyStep [CurveTopo] (hNF : NFLoopField) :
    LoopField where
  ready k A _ _ _ _ h σ := ⟨finite_hdR h σ, ready_exists k A⟩
  comparison h _ _ hw := Coefficient.comparison h hw
  upper h _ _ hw _ _ hx _ _ hc := hc.upper h hx hw
  captured {k A} _ _ _ _ h {σ} x hx n := by
    obtain ⟨α,ω,hw⟩ := ready_exists k A
    obtain ⟨_,_,C,hc,-⟩ := Coefficient.comparison h hw x n
    exact ⟨α,ω,hw,C,hc,_,_,Module.Free.chooseBasis _ _,Series.basis ℂ α n,overQbar_basis,
      hc.upper h hx hw _ _ overQbar_basis⟩
  numbers {k A} _ _ _ _ {σ} x hx f := by
    obtain ⟨r,e⟩ := hx f
    rw [← e]
    exact (Algebra.IsIntegral.isIntegral r).map σ.toRatAlgHom
  strict_curves F h := by
    apply OrdinaryLoopField.lower
    intro L c B g x a n
    obtain ⟨α,ω,hw⟩ := ready_exists qbar B
    have := hw.finite g (algebraMap qbar ℂ)
    refine ⟨α,Fintype.ofFinite α,ω,(Ready.iff.mp hw).span, ?_⟩
    intro γ w _
    obtain ⟨p,rfl,hp,hc⟩ := IteratedComparison.smooth γ
    choose W hW using fun i => exists_omegaExpr (ω i)
    have e := IteratedComparison.word p hc (by simp) (w.map W)
    rw [List.map_map, show omegaExpr qbar ∘ W = ω from funext hW] at e
    rw [e]
    apply h B g _ _ hc (by simpa using a) (by simpa using a)
    intro f
    exact contDiff_iff_contDiffAt.mpr fun s =>
      ((Sol.regAt_apply _ f).comp (hp s)).contDiffAt
  lower F h := OrdinaryLoopField.lower F
    (fun L c B g x a n => (h L c B g x a n).words g)
  lower_numbers F h := hNF F
    (fun k _ _ σ L c B g x a n => (h k σ L c B g x a n).words g)

end OAI.NumberTheory.Transcendence.CurvePeriods.Coefficient
