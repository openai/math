module

public import OAI.Yamabe.Index.EllipticSymbol
public import OAI.Yamabe.Elliptic.AdjointDef
public import OAI.Yamabe.Elliptic.SmoothKernel
public import OAI.Yamabe.Sobolev.Domain
public import Mathlib.Analysis.Normed.Operator.Compact.Basic
import OAI.Yamabe.Elliptic.FredholmTheory
import OAI.Yamabe.Elliptic.SobolevOperator
import OAI.Yamabe.Elliptic.FirstOrderBasic
import OAI.Yamabe.Elliptic.Adjoint
import OAI.Yamabe.Manifolds.Bundle.SobolevSections
import OAI.Yamabe.Manifolds.Bundle.Tensors
import OAI.Analysis.Fredholm.CompactOperators
import OAI.Analysis.Fredholm.QuasiIsomorphism

namespace OAI

public section

set_option maxSynthPendingDepth 8
set_option autoImplicit false

namespace Yamabe.Index

open scoped NormedInstances

open Manifolds Elliptic
open Function

sobModels X E

variable [CompactSpace X]
  {V W V' W' : Type}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  [NormedAddCommGroup V'] [NormedSpace ℝ V'] [FiniteDimensional ℝ V']
  [NormedAddCommGroup W'] [NormedSpace ℝ W'] [FiniteDimensional ℝ W']

variable {P : VectorBundle X V} {Q : VectorBundle X W} {P' : VectorBundle X V'} {Q' : VectorBundle X W'}
  {D : (X → V) → X → W} {σ : X → (E →L[ℝ] ℝ) → V → W}
  {D' : (X → V') → X → W'} {σ' : X → (E →L[ℝ] ℝ) → V' → W'}
  {f : X → V →L[ℝ] V'} {g : X → W →L[ℝ] W'}

/-! ## Naturality modulo compact operators -/

private theorem sobOp_pre
    (hP : P.Regular ⊤) (hP' : P'.Regular ⊤) (hQ' : Q'.Regular ⊤)
    (hop' : FirstOrder P' Q' D' σ') (hf : (P.hom P').SmoothSection ⊤ f)
    (m : ℕ) [Sobolev.HighOrder m] :
    sobolevOperator m P Q' (fun u => D' (fun x => f x (u x))) =
      (sobolevOperator m P' Q' D').comp (P.mapSobolev P' (m+1) f) := by
  refine ContinuousLinearMap.ext fun u => Sobolev.HilbertSections.ext fun x => ?_
  have e : (P.mapSobolev P' (m+1) f u).val = fun y => f y (u y) :=
    funext <| Bundle.mapSobolev_apply hP hP' (hf.sob (hP.hom hP')) u
  rw [ContinuousLinearMap.comp_apply, (hop'.pre hf).sobolevOperator_apply hP hQ',
    hop'.sobolevOperator_apply hP' hQ', e]

private theorem sobOp_post
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) (hQ' : Q'.Regular ⊤)
    (hop : FirstOrder P Q D σ) (hg : (Q.hom Q').SmoothSection ⊤ g)
    (m : ℕ) [Sobolev.HighOrder m] :
    sobolevOperator m P Q' (fun u x => g x (D u x)) =
      (Q.mapSobolev Q' m g).comp (sobolevOperator m P Q D) := by
  refine ContinuousLinearMap.ext fun u => Sobolev.HilbertSections.ext fun x => ?_
  rw [ContinuousLinearMap.comp_apply, (hop.post hg).sobolevOperator_apply hP hQ',
    Bundle.mapSobolev_apply hQ hQ' (hg.sob (hQ.hom hQ')), hop.sobolevOperator_apply hP hQ]

/-- Symbol-level commutation lifts to the Sobolev realizations up to a compact error. -/
theorem compact_comm
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) (hP' : P'.Regular ⊤) (hQ' : Q'.Regular ⊤)
    (hop : FirstOrder P Q D σ) (hop' : FirstOrder P' Q' D' σ')
    (hf : (P.hom P').SmoothSection ⊤ f) (hg : (Q.hom Q').SmoothSection ⊤ g)
    (comm : ∀ x ξ v, σ' x ξ (f x v) = g x (σ x ξ v))
    (m : ℕ) [Sobolev.HighOrder m] :
    IsCompactOperator ⇑((sobolevOperator m P' Q' D').comp (P.mapSobolev P' (m+1) f) -
      (Q.mapSobolev Q' m g).comp (sobolevOperator m P Q D)) := by
  rw [← sobOp_pre hP hP' hQ' hop' hf, ← sobOp_post hP hQ hQ' hop hg]
  have he : (fun x ξ v => σ' x ξ (f x v)) = fun x ξ v => g x (σ x ξ v) :=
    funext fun x => funext fun ξ => funext (comm x ξ)
  have hl := hop'.pre hf
  rw [he] at hl
  exact hl.sobolevOperator_compact_sub (hop.post hg) hP hQ'

/-! ## Index and adjoints -/

variable [Boundaryless X]

private theorem fred (h : EllipticSymbol P Q σ) (hop : FirstOrder P Q D σ) (m : ℕ)
    [Sobolev.HighOrder m] :
    (sobolevOperator m P Q D).IsFredholm :=
  hop.isFredholm h.domainBundle_regular h.rangeBundle_regular h.bij m

theorem EllipticSymbol.symbolIndex_eq_index (h : EllipticSymbol P Q σ) (hop : FirstOrder P Q D σ)
    (m : ℕ) [Sobolev.HighOrder m] :
    symbolIndex P Q σ = (sobolevOperator m P Q D).index := by
  obtain ⟨D₀, hop₀, hd⟩ := h.exists_realizer_index
  obtain ⟨r, p, q, Da, σa, had⟩ := hop.exists_adjoint h.domainBundle_regular h.rangeBundle_regular
  calc
    _ = (sobolevOperator 16 P Q D₀).index := hd
    _ = (sobolevOperator 16 P Q D).index := (fred h hop 16).index_eq_of_compact_sub
      (hop₀.sobolevOperator_compact_sub hop h.domainBundle_regular h.rangeBundle_regular)
    _ = (sobolevOperator m P Q D).index :=
      (had.index h.bij 16).trans (had.index h.bij m).symm

section Adjoint

variable {r : Riemannian X} {p : X → Gram V} {q : X → Gram W}
  {Da : (X → W) → X → V} {σa : X → (E →L[ℝ] ℝ) → W → V}

theorem EllipticSymbol.symbolIndex_eq_finrank (h : EllipticSymbol P Q σ) (had : Adjoint r P Q p q D σ Da σa) :
    symbolIndex P Q σ =
      (Module.finrank ℝ (smoothKernel P D) : ℤ) - Module.finrank ℝ (smoothKernel Q Da) :=
  (EllipticSymbol.symbolIndex_eq_index h had.op 16).trans (had.index h.bij 16)

omit [Sobolev.DimensionLEFour E] [T2Space X] [SecondCountableTopology X] [LocallyCompactSpace X] [Unparameterized X]
    [CompactSpace X] [Boundaryless X] in
theorem EllipticSymbol.adjoint (h : EllipticSymbol P Q σ) (had : Adjoint r P Q p q D σ Da σa) :
    EllipticSymbol Q P σa where
  domainBundle_regular := h.rangeBundle_regular
  rangeBundle_regular := h.domainBundle_regular
  exists_op := ⟨Da, had.op'⟩
  bij x ξ hξ := (had.symbol_bijective_iff x ξ).mp (h.bij x ξ hξ)

theorem EllipticSymbol.symbolIndex_adjoint (h : EllipticSymbol P Q σ) (had : Adjoint r P Q p q D σ Da σa) :
    symbolIndex Q P σa = -symbolIndex P Q σ := by
  rw [EllipticSymbol.symbolIndex_eq_finrank (EllipticSymbol.adjoint h had) had.symm, EllipticSymbol.symbolIndex_eq_finrank h had, neg_sub]

end Adjoint

/-! ## Direct sums -/

omit [FiniteDimensional ℝ E] [Sobolev.DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] [FiniteDimensional ℝ V'] [FiniteDimensional ℝ W'] [Boundaryless X] in
theorem EllipticSymbol.prod (h : EllipticSymbol P Q σ) (h' : EllipticSymbol P' Q' σ') :
    EllipticSymbol (P.sum P') (Q.sum Q') (fun x ξ v => (σ x ξ v.1, σ' x ξ v.2)) where
  domainBundle_regular := h.domainBundle_regular.sum h'.domainBundle_regular
  rangeBundle_regular := h.rangeBundle_regular.sum h'.rangeBundle_regular
  exists_op := by
    obtain ⟨D, hop⟩ := h.exists_op
    obtain ⟨D', hop'⟩ := h'.exists_op
    exact ⟨_, hop.prod hop'⟩
  bij x ξ hξ := (h.bij x ξ hξ).prodMap (h'.bij x ξ hξ)

omit [Boundaryless X] in
/-- Compare the two direct sums via the canonical equivalences. -/
private theorem index_prod
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤) (hP' : P'.Regular ⊤) (hQ' : Q'.Regular ⊤)
    (hop : FirstOrder P Q D σ) (hop' : FirstOrder P' Q' D' σ') (m : ℕ) [Sobolev.HighOrder m] :
    ((sobolevOperator m P Q D).prodMap (sobolevOperator m P' Q' D')).index =
      (sobolevOperator m (P.sum P') (Q.sum Q')
        (fun u x => (D (fun y => (u y).1) x, D' (fun y => (u y).2) x))).index := by
  refine (ContinuousLinearMap.IsQuasiIso.of_equiv
    (Bundle.sobolevSumEquiv hP hP' (m+1)) (Bundle.sobolevSumEquiv hQ hQ' m) ?_).index_eq
  intro u
  refine Sobolev.HilbertSections.ext fun x => ?_
  rw [(hop.prod hop').sobolevOperator_apply (hP.sum hP') (hQ.sum hQ'), Bundle.sobolevSumEquiv_apply]
  exact Prod.ext (hop.sobolevOperator_apply hP hQ u.1 x).symm (hop'.sobolevOperator_apply hP' hQ' u.2 x).symm

theorem EllipticSymbol.symbolIndex_prod (h : EllipticSymbol P Q σ) (h' : EllipticSymbol P' Q' σ') :
    symbolIndex (P.sum P') (Q.sum Q') (fun x ξ v => (σ x ξ v.1, σ' x ξ v.2)) =
      symbolIndex P Q σ + symbolIndex P' Q' σ' := by
  obtain ⟨D, hop, e⟩ := h.exists_realizer_index
  obtain ⟨D', hop', e'⟩ := h'.exists_realizer_index
  rw [e, e', EllipticSymbol.symbolIndex_eq_index (EllipticSymbol.prod h h') (hop.prod hop') 16]
  exact (index_prod h.domainBundle_regular h.rangeBundle_regular h'.domainBundle_regular h'.rangeBundle_regular hop hop' 16).symm.trans
    ((fred h hop 16).index_prodMap (fred h' hop' 16))

/-! ## Isomorphic symbols -/

open ContinuousLinearMap in
/-- Index comparison in a square commuting modulo compact operators. -/
private theorem index_iso
    {A B A' B' : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup A'] [NormedSpace ℝ A']
    [NormedAddCommGroup B'] [NormedSpace ℝ B'] [CompleteSpace B']
    {L : A →L[ℝ] B} {L' : A' →L[ℝ] B'} {F : A →L[ℝ] A'} {G : B →L[ℝ] B'}
    (hL : L.IsFredholm) (hL' : L'.IsFredholm)
    (hc : IsCompactOperator ⇑(L'.comp F - G.comp L)) (hf : Bijective F) (hg : Bijective G) :
    L.index = L'.index := by
  have hF := isFredholm_of_bijective hf
  have hG := isFredholm_of_bijective hg
  have e := (hG.comp hL).index_eq_of_compact_sub hc
  rw [hL'.index_comp hF, hG.index_comp hL, index_of_bijective hf,
    index_of_bijective hg, add_zero, zero_add] at e
  exact e.symm

theorem EllipticSymbol.symbolIndex_iso (h : EllipticSymbol P Q σ) (h' : EllipticSymbol P' Q' σ')
    (hf : (P.hom P').SmoothSection ⊤ f) (hg : (Q.hom Q').SmoothSection ⊤ g)
    (bf : ∀ x, Bijective (f x)) (bg : ∀ x, Bijective (g x))
    (comm : ∀ x ξ v, σ' x ξ (f x v) = g x (σ x ξ v)) :
    symbolIndex P Q σ = symbolIndex P' Q' σ' := by
  obtain ⟨D, hop, e⟩ := h.exists_realizer_index
  obtain ⟨D', hop', e'⟩ := h'.exists_realizer_index
  rw [e, e']
  exact index_iso (fred h hop 16) (fred h' hop' 16)
    (compact_comm h.domainBundle_regular h.rangeBundle_regular h'.domainBundle_regular h'.rangeBundle_regular hop hop' hf hg comm 16)
    (Bundle.bijective_mapSobolev h.domainBundle_regular h'.domainBundle_regular (hf.sob (h.domainBundle_regular.hom h'.domainBundle_regular)) bf)
    (Bundle.bijective_mapSobolev h.rangeBundle_regular h'.rangeBundle_regular (hg.sob (h.rangeBundle_regular.hom h'.rangeBundle_regular)) bg)

/-! ## Elliptic line segments -/

omit [FiniteDimensional ℝ E] [Sobolev.DimensionLEFour E] [T2Space X] [SecondCountableTopology X]
    [LocallyCompactSpace X] [Unparameterized X] [RegularModel X ⊤] [CompactSpace X] [FiniteDimensional ℝ V]
    [FiniteDimensional ℝ W] [Boundaryless X] in
private theorem op_smul (hop : FirstOrder P Q D σ) (r : ℝ) : FirstOrder P Q (r • D) (r • σ) :=
  hop.post ((Bundle.smoothSection_clm_id (P := Q)).const_smul r)

/-- Fredholmness of a linear combination of Sobolev realizations, via its symbol. -/
private theorem fredholm_smul_add
    {D₂ : (X → V) → X → W} {σ₂ : X → (E →L[ℝ] ℝ) → V → W}
    (hP : P.Regular ⊤) (hQ : Q.Regular ⊤)
    (hop : FirstOrder P Q D σ) (hop₂ : FirstOrder P Q D₂ σ₂) (r s : ℝ)
    (hb : ∀ x ξ, ξ ≠ 0 → Bijective (fun v => r • σ x ξ v + s • σ₂ x ξ v))
    (m : ℕ) [Sobolev.HighOrder m] :
    (r • sobolevOperator m P Q D + s • sobolevOperator m P Q D₂).IsFredholm := by
  have hop₃ := (op_smul hop r).plus (op_smul hop₂ s)
  have e : r • sobolevOperator m P Q D + s • sobolevOperator m P Q D₂ =
      sobolevOperator m P Q (r • D + s • D₂) := by
    refine ContinuousLinearMap.ext fun u => Sobolev.HilbertSections.ext fun x => ?_
    change r • sobolevOperator m P Q D u x + s • sobolevOperator m P Q D₂ u x = _
    rw [hop₃.sobolevOperator_apply hP hQ, hop.sobolevOperator_apply hP hQ, hop₂.sobolevOperator_apply hP hQ]
    rfl
  rw [e]
  exact hop₃.isFredholm hP hQ hb m

private theorem index_line {A B : Type}
    [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    {L L' : A →L[ℝ] B}
    (h : ∀ t ∈ Set.Icc (0 : ℝ) 1, ((1-t) • L + t • L').IsFredholm) :
    L.index = L'.index := by
  have hc : Continuous (fun t : ℝ => (1-t) • L + t • L') :=
    ((continuous_const.sub continuous_id').smul continuous_const).add
      (continuous_id'.smul continuous_const)
  simpa only [sub_zero, sub_self, one_smul, zero_smul, add_zero, zero_add] using
    ContinuousLinearMap.index_constantOn isPreconnected_Icc hc.continuousOn h
      (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)

/-- Invariance along affine segments of elliptic symbols. -/
theorem EllipticSymbol.symbolIndex_line {τ : X → (E →L[ℝ] ℝ) → V → W}
    (h : EllipticSymbol P Q σ) (h' : EllipticSymbol P Q τ)
    (hb : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ξ, ξ ≠ 0 →
      Bijective (fun v => (1-t) • σ x ξ v + t • τ x ξ v)) :
    symbolIndex P Q σ = symbolIndex P Q τ := by
  obtain ⟨D, hop, e⟩ := h.exists_realizer_index
  obtain ⟨D', hop', e'⟩ := h'.exists_realizer_index
  rw [e, e']
  exact index_line fun t ht => fredholm_smul_add h.domainBundle_regular h.rangeBundle_regular hop hop' _ _ (hb t ht) 16

end Yamabe.Index

end

end OAI
