module

public import OAI.Yamabe.Manifolds.Gram.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

namespace OAI

/-! Gram frames and trace. -/

@[expose] public section
noncomputable section
namespace Yamabe.Manifolds

open ContinuousLinearMap
variable {E F H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup H] [NormedSpace ℝ H]
variable {g : Gram E} {h : Gram F}

private lemma euclidean_of_core {V : Type*} [AddCommGroup V] [Module ℝ V]
    [FiniteDimensional ℝ V] (c : InnerProductSpace.Core ℝ V) :
    ∃ e : V ≃ₗ[ℝ] EuclideanSpace ℝ (Fin (Module.finrank ℝ V)),
      ∀ x y, inner ℝ (e x) (e y) = c.inner x y := by
  let := c
  let : NormedAddCommGroup V := InnerProductSpace.Core.toNormedAddCommGroup (𝕜 := ℝ)
  let : InnerProductSpace ℝ V := .ofCore c.toCore
  let e := (stdOrthonormalBasis ℝ V).repr
  exact ⟨e.toLinearEquiv, fun x y ↦ e.inner_map_map x y⟩

lemma IsGram.exists_iso_euclidean [FiniteDimensional ℝ E] (hg : IsGram g)
    {n : ℕ} (hn : Module.finrank ℝ E = n) :
    ∃ A, IsGramIso g (Gram.std (EuclideanSpace ℝ (Fin n))) A := by
  subst n
  obtain ⟨e, he⟩ := euclidean_of_core hg.core
  exact ⟨e.toContinuousLinearEquiv.toContinuousLinearMap, isInvertible_equiv, he⟩

lemma IsGram.exists_iso [FiniteDimensional ℝ E] [FiniteDimensional ℝ F]
    (hg : IsGram g) (hh : IsGram h)
    (hd : Module.finrank ℝ E = Module.finrank ℝ F) :
    ∃ A, IsGramIso g h A := by
  obtain ⟨A, ha⟩ := hg.exists_iso_euclidean hd
  obtain ⟨B, hb⟩ := hh.exists_iso_euclidean rfl
  exact ⟨_, hb.inverse.comp ha⟩

lemma exists_isGram (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : ∃ g : Gram E, IsGram g := by
  let e := LinearEquiv.ofFinrankEq E _ (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm
  exact ⟨_, (IsGram.std _).pull
    (A := e.toContinuousLinearEquiv.toContinuousLinearMap) e.injective⟩

variable {ι : Type*} [Fintype ι]

/-- Parseval frame. -/
structure IsGramFrame (g : Gram E) (b : ι → E) : Prop where
  isGram : IsGram g
  sum_repr (x : E) : ∑ i, g (b i) x • b i = x

lemma IsGramFrame.std {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b : OrthonormalBasis ι ℝ E) : IsGramFrame (Gram.std E) b :=
  ⟨.std _, b.sum_repr'⟩

lemma IsGramFrame.map {b : ι → E} (hb : IsGramFrame g b) {A : E →L[ℝ] F}
    (ha : IsGramIso g h A) : IsGramFrame h (fun i ↦ A (b i)) := by
  refine ⟨ha.isGram_iff.mp hb.isGram, ?_⟩
  intro x
  simp_rw [ha.map_left, ← map_smul, ← map_sum, hb.sum_repr, ha.self_apply_inverse]

lemma IsGramIso.frame {E' : Type*} [NormedAddCommGroup E'] [InnerProductSpace ℝ E']
    {A : E →L[ℝ] E'} (ha : IsGramIso g (Gram.std E') A)
    (b : OrthonormalBasis ι ℝ E') : IsGramFrame g (fun i ↦ A.inverse (b i)) :=
  (IsGramFrame.std b).map ha.inverse

lemma IsGram.exists_frame [FiniteDimensional ℝ E] (hg : IsGram g) :
    ∃ b : Fin (Module.finrank ℝ E) → E, IsGramFrame g b := by
  obtain ⟨A, ha⟩ := hg.exists_iso_euclidean rfl
  exact ⟨_, ha.frame (EuclideanSpace.basisFun _ _)⟩

variable {b : ι → E}
namespace IsGramFrame
variable (hb : IsGramFrame g b)
include hb

lemma sum_repr' (x : E) : ∑ i, g x (b i) • b i = x := by
  simp_rw [hb.isGram.symm x, hb.sum_repr]

lemma sum_mul (x y : E) : ∑ i, g (b i) x * g (b i) y = g x y := by
  rw [hb.isGram.symm x]
  conv => lhs; arg 2; ext i; rw [hb.isGram.symm _ y]
  simp_rw [← smul_eq_mul, ← map_smul, ← map_sum, hb.sum_repr]

lemma sum_sq (x : E) : ∑ i, g (b i) x ^ 2 = g x x := by
  simp_rw [sq, hb.sum_mul]

lemma sum_apply (A : E →L[ℝ] F) (x : E) :
    ∑ i, g (b i) x • A (b i) = A x := by
  simp_rw [← map_smul, ← map_sum, hb.sum_repr]

lemma ext {A B : E →L[ℝ] F} (he : ∀ i, A (b i) = B (b i)) : A = B := by
  refine ContinuousLinearMap.ext fun x ↦ ?_
  rw [← hb.sum_apply A x]
  simp_rw [he, hb.sum_apply]

lemma sharp [FiniteDimensional ℝ E] (l : E →L[ℝ] ℝ) :
    g.inverse l = ∑ i, l (b i) • b i := by
  simpa only [hb.isGram.apply_inverse] using (hb.sum_repr' (g.inverse l)).symm

end IsGramFrame

lemma Gram.hom_apply (g : Gram E) (h : Gram F) (A B : E →L[ℝ] F) :
    g.hom h A B = g.trace (h.bilinearComp A B) := by
  unfold hom; rfl

variable [FiniteDimensional ℝ E]

lemma Gram.trace_of_sum (g : Gram E)
    {l : ι → E →L[ℝ] ℝ} (he : ∀ x, ∑ i, l i x • b i = x)
    (B : E →L[ℝ] E →L[ℝ] F) :
    g.trace B = ∑ i, B (b i) (g.inverse (l i)) := by
  let e := Module.finBasis ℝ E
  let c := fun j ↦ (e.coord j).toContinuousLinearMap
  have hc (i : ι) : ∑ j, l i (e j) • c j = l i := by
    ext x
    rw [sum_apply]
    calc
      _ = ∑ j, e.repr x j • l i (e j) :=
        Finset.sum_congr rfl fun j _ ↦ mul_comm (l i (e j)) _
      _ = _ := by simp_rw [← map_smul, ← map_sum, e.sum_repr]
  calc
    _ = ∑ j, B (e j) (g.inverse (c j)) := by
      rw [trace, dite_eq_left (inferInstance : FiniteDimensional ℝ E), sum_apply]; rfl
    _ = ∑ j, ∑ i, l i (e j) • B (b i) (g.inverse (c j)) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      conv => lhs; rw [← he (e j)]
      simp_rw [map_sum, sum_apply, map_smul, smul_apply]
    _ = _ := by
      rw [Finset.sum_comm]
      simp_rw [← map_smul, ← map_sum, hc]

lemma Gram.trace_basis (g : Gram E) (e : Module.Basis ι ℝ E)
    (B : E →L[ℝ] E →L[ℝ] F) :
    g.trace B = ∑ i, B (e i) (g.inverse (e.coord i).toContinuousLinearMap) :=
  trace_of_sum _ (l := fun i ↦ (e.coord i).toContinuousLinearMap) e.sum_repr _

lemma IsGramFrame.trace (hb : IsGramFrame g b) (B : E →L[ℝ] E →L[ℝ] F) :
    g.trace B = ∑ i, B (b i) (b i) := by
  rw [Gram.trace_of_sum g (l := fun i ↦ g (b i)) hb.sum_repr]
  simp only [hb.isGram.inverse_apply]

lemma IsGramFrame.hom (hb : IsGramFrame g b) (h : Gram F) (A B : E →L[ℝ] F) :
    g.hom h A B = ∑ i, h (A (b i)) (B (b i)) := by
  rw [Gram.hom_apply, hb.trace]; rfl

lemma IsGram.trace_flip (hg : IsGram g) (B : E →L[ℝ] E →L[ℝ] F) :
    g.trace B.flip = g.trace B := by
  obtain ⟨b, hb⟩ := hg.exists_frame
  rw [hb.trace, hb.trace]; rfl

lemma IsGram.trace_congr (hg : IsGram g) {B C : E →L[ℝ] E →L[ℝ] F}
    (he : ∀ x, B x x = C x x) : g.trace B = g.trace C := by
  obtain ⟨b, hb⟩ := hg.exists_frame
  simp_rw [hb.trace, he]

lemma IsGram.trace_map (hg : IsGram g) {B : E →L[ℝ] E →L[ℝ] F}
    {C : E →L[ℝ] E →L[ℝ] H} {A : F →L[ℝ] H} (he : ∀ x, C x x = A (B x x)) :
    g.trace C = A (g.trace B) := by
  obtain ⟨b, hb⟩ := hg.exists_frame
  simp_rw [hb.trace, he, map_sum]

lemma IsGram.trace_self (hg : IsGram g) :
    g.trace g = Module.finrank ℝ E := by
  rw [Gram.trace_basis g (Module.finBasis ℝ E)]
  conv => lhs; arg 2; ext; rw [hg.symm, hg.apply_inverse]
  simp

lemma IsGram.trace_nonneg (hg : IsGram g) {B : Gram E} (hB : ∀ x, 0 ≤ B x x) :
    0 ≤ g.trace B := by
  obtain ⟨b, hb⟩ := hg.exists_frame
  rw [hb.trace]
  exact Finset.sum_nonneg fun _ _ ↦ hB _

lemma IsGram.trace_le (hg : IsGram g) {B C : Gram E} (he : ∀ x, B x x ≤ C x x) :
    g.trace B ≤ g.trace C := by
  obtain ⟨b, hb⟩ := hg.exists_frame
  rw [hb.trace, hb.trace]
  exact Finset.sum_le_sum fun _ _ ↦ he _

variable {K : Type*} [NormedAddCommGroup K] [NormedSpace ℝ K]

lemma IsGramIso.trace_natural [FiniteDimensional ℝ F] {A : E →L[ℝ] F}
    (ha : IsGramIso g h A) (hg : IsGram g)
    {B : E →L[ℝ] E →L[ℝ] H} {C : F →L[ℝ] F →L[ℝ] K} {D : H →L[ℝ] K}
    (he : ∀ x, C (A x) (A x) = D (B x x)) :
    h.trace C = D (g.trace B) := by
  obtain ⟨b, hb⟩ := hg.exists_frame
  simp_rw [(hb.map ha).trace, he, hb.trace, map_sum]

lemma IsGramIso.trace_map [FiniteDimensional ℝ F] {A : E →L[ℝ] F}
    (ha : IsGramIso g h A) (hg : IsGram g)
    {B : E →L[ℝ] E →L[ℝ] H} {C : F →L[ℝ] F →L[ℝ] H}
    (he : ∀ x, C (A x) (A x) = B x x) :
    h.trace C = g.trace B :=
  ha.trace_natural hg (D := .id ℝ H) he

lemma IsGram.hom (hg : IsGram g) (hh : IsGram h) : IsGram (g.hom h) := by
  obtain ⟨b, hb⟩ := hg.exists_frame
  constructor
  · intro A B
    rw [hb.hom, hb.hom]
    exact Finset.sum_congr rfl fun _ _ ↦ hh.symm _ _
  · intro A ha
    rw [hb.hom]
    obtain ⟨i, hi⟩ : ∃ i, A (b i) ≠ 0 := not_forall.mp (ha <| hb.ext ·)
    exact Finset.sum_pos' (fun _ _ ↦ hh.nonneg _) ⟨i, Finset.mem_univ _, hh.pos hi⟩

lemma IsGramIso.hom_map [FiniteDimensional ℝ F] {A : E →L[ℝ] F}
    (ha : IsGramIso g h A) (hg : IsGram g) {g' : Gram H} {h' : Gram K}
    {C D : E →L[ℝ] H} {C' D' : F →L[ℝ] K}
    (he : ∀ x, h' (C' (A x)) (D' (A x)) = g' (C x) (D x)) :
    h.hom h' C' D' = g.hom g' C D := by
  rw [Gram.hom_apply, Gram.hom_apply]
  exact ha.trace_map hg he

lemma IsGramIso.arrowCongr [FiniteDimensional ℝ F] {e : E ≃L[ℝ] F}
    (he : IsGramIso g h e) {g' : Gram H} {h' : Gram K} {f : H ≃L[ℝ] K}
    (hf : IsGramIso g' h' f) (hg : IsGram g) :
    IsGramIso (g.hom g') (h.hom h') (e.arrowCongr f) := by
  refine ⟨isInvertible_equiv, fun C D ↦ he.hom_map hg ?_⟩
  intro x
  change h' (f (C (e.symm (e x)))) (f (D (e.symm (e x)))) = _
  rw [e.symm_apply_apply]
  exact hf.map _ _

namespace IsGram
variable (hg : IsGram g)
include hg

lemma hom_smulRight (h : Gram F) (x : E) (y : F) (A : E →L[ℝ] F) :
    g.hom h ((g x).smulRight y) A = h y (A x) := by
  obtain ⟨b, hb⟩ := hg.exists_frame
  rw [hb.hom]
  simp_rw [smulRight_apply, hg.symm x, map_smul, smul_apply]
  simp_rw [← map_smul, ← map_sum, hb.sum_repr]

lemma cauchy_apply (hh : IsGram h) (A : E →L[ℝ] F) (x : E) :
    h (A x) (A x) ≤ g.hom h A A * g x x := by
  rcases (hh.nonneg (A x)).eq_or_lt with he | he
  · rw [← he]; exact mul_nonneg ((hg.hom hh).nonneg _) (hg.nonneg x)
  have hi := (hg.hom hh).sq_le ((g x).smulRight (A x)) A
  rw [hg.hom_smulRight, hg.hom_smulRight, smulRight_apply, map_smul, smul_eq_mul,
    mul_comm _ (g.hom h A A), ← mul_assoc, sq] at hi
  exact (mul_le_mul_iff_left₀ he).mp hi

lemma length_apply_le (hh : IsGram h) (A : E →L[ℝ] F) (x : E) :
    h.length (A x) ≤ (g.hom h).length A * g.length x := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Gram.length_nonneg _ _) (g.length_nonneg x))
  rw [hh.length_sq, mul_pow, (hg.hom hh).length_sq, hg.length_sq]
  exact hg.cauchy_apply hh A x

lemma norm_sq_apply_le {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    (A : E →L[ℝ] F) (x : E) :
    ‖A x‖ ^ 2 ≤ g.hom (Gram.std F) A A * g x x := by
  simpa only [Gram.std_apply, real_inner_self_eq_norm_sq] using hg.cauchy_apply (.std F) A x

lemma dual : IsGram g.dual := hg.hom (.std ℝ)

lemma dual_apply_flat (x : E) (l : E →L[ℝ] ℝ) : g.dual (g x) l = l x := by
  have he : (g x).smulRight (1 : ℝ) = g x := by ext; simp
  rw [Gram.dual, ← he, hg.hom_smulRight]
  simp

lemma dual_apply (l m : E →L[ℝ] ℝ) : g.dual l m = m (g.inverse l) := by
  simpa only [hg.apply_inverse] using hg.dual_apply_flat (g.inverse l) m

lemma iso_flat : IsGramIso g g.dual g :=
  ⟨hg.isInvertible, fun _ _ ↦ (hg.dual_apply_flat _ _).trans (hg.symm _ _)⟩

end IsGram
end Yamabe.Manifolds

end

end

end OAI
