module

public import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho

/-!
# Bases of pure vectors

For a Hilbert space spanned by pure vectors factorized over a family
of separable Hilbert spaces (restricted with respect to a unit tuple),
and for a dense submodule in each factor, we give a Hilbert basis
of pure vectors from these submodules, provided they contain the unit
tuple almost everywhere.
-/

open Set Function Filter Submodule TopologicalSpace InnerProductSpace
open scoped InnerProductSpace

noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

public lemma countable_of_orthonormal [SeparableSpace H] {ι : Type*} {e : ι → H}
    (he : Orthonormal ℂ e) : Countable ι := by
  choose f hf using fun i => (denseRange_denseSeq H).exists_dist_lt (e i)
    (show (0 : ℝ) < 1/2 by norm_num)
  refine Injective.countable (f := f) fun i j h => ?_
  by_contra hne
  have hup : dist (e i) (e j) < 1 := by
    refine lt_of_le_of_lt (dist_triangle _ (denseSeq H (f i)) _) ?_
    rw [dist_comm _ (e j)]
    exact (add_lt_add (hf i) (show _ < 1/2 by rw [h]; exact hf j)).trans_le (by norm_num)
  apply hup.not_ge
  simpa [inner_sub_right, he.2 hne, inner_self_eq_norm_sq_to_K, he.1, dist_eq_norm]
    using norm_inner_le_norm (𝕜 := ℂ) (e i) (e i - e j)

public lemma basis_of_dense [CompleteSpace H] [SeparableSpace H] {S : Submodule ℂ H}
    (hd : Dense (S : Set H)) {b : H} (hb : ‖b‖ = 1) :
    ∃ (ι : Type) (e : HilbertBasis ι ℂ H), (∀ i, e i ∈ S) ∧ (b ∈ S → b ∈ range e) := by
  classical
  let x : ℕ → S
    | 0 => if h : b ∈ S then ⟨b, h⟩ else 0
    | n+1 => denseSeq S n
  let f : ℕ → H := Subtype.val ∘ x
  have hf : DenseRange f := hd.denseRange_val.comp
    (show DenseRange x from Dense.mono (by rintro _ ⟨n, rfl⟩; exact ⟨n+1, rfl⟩)
      (denseRange_denseSeq S))
    continuous_subtype_val
  let e := gramSchmidtNormed ℂ f
  have he : span ℂ (range e) = span ℂ (range f) :=
    (span_gramSchmidtNormed_range f).trans (span_gramSchmidt _ _)
  have hm : span ℂ (range e) ≤ S := by
    rw [he]
    exact span_le.mpr (by rintro _ ⟨n, rfl⟩; exact (x n).prop)
  let g : {n | e n ≠ 0} → H := fun n => e n
  have hg : span ℂ (range f) ≤ span ℂ (range g) := by
    rw [← he]
    refine span_le.mpr ?_
    rintro _ ⟨n, rfl⟩
    by_cases hn : e n = 0
    · rw [hn]
      exact zero_mem _
    · exact subset_span ⟨⟨n, hn⟩, rfl⟩
  have htop : ⊤ ≤ (span ℂ (range g)).topologicalClosure :=
    fun y _ => (show Dense (span ℂ (range g) : Set H) from
      Dense.mono (fun _ hz => hg (subset_span hz)) hf) y
  refine ⟨_, .mk (gramSchmidtNormed_orthonormal' f) htop, ?_⟩
  rw [HilbertBasis.coe_mk]
  refine ⟨fun i => hm (subset_span ⟨i.val, rfl⟩), fun h => ?_⟩
  have ha : f ⊥ = b := by simp [f, x, h]
  have hz : e ⊥ = b := by simp only [e, gramSchmidtNormed, gramSchmidt_bot, ha, hb,
    RCLike.ofReal_one, inv_one, one_smul]
  refine ⟨⟨⊥, ?_⟩, hz⟩
  change e ⊥ ≠ 0
  rw [hz]
  exact norm_ne_zero_iff.mp (hb ▸ one_ne_zero)

local notation:50 x:51 " ⇝ " y:51 => ∀ᶠ v in cofinite, x v = y v

universe u
variable {V : Type u} {E : V → Type*}
  [∀ v, NormedAddCommGroup (E v)] [∀ v, InnerProductSpace ℂ (E v)]
  {b : ∀ v, E v} (hb : ∀ v, ‖b v‖ = 1)
  {P : MultilinearMap ℂ E H}
  (hp : ∀ {x y : ∀ v, E v}, (∀ᶠ v in cofinite, x v = b v) →
    (∀ᶠ v in cofinite, y v = b v) →
    ⟪P x, P y⟫_ℂ = ∏ᶠ v, ⟪x v, y v⟫_ℂ)

omit [∀ v, NormedAddCommGroup (E v)] [∀ v, InnerProductSpace ℂ (E v)] in
private lemma update_tuple [DecidableEq V] {x : ∀ v, E v} (hx : x ⇝ b) (v : V) (z) :
    update x v z ⇝ b := by
  filter_upwards [hx, eventually_cofinite_ne v] with w hw ne
  rw [update_of_ne ne, hw]

include hb hp

/-- Pure map separately continuous (on valid tuples). -/
public lemma cont_of_pure [DecidableEq V] {x : ∀ v, E v} (hx : x ⇝ b) (v : V) :
    Continuous (P.toLinearMap x v) := by
  let L := P.toLinearMap x v
  let f (z : E v) : ℂ := ∏ᶠ w, ⟪update x v z w, update x v z w⟫_ℂ
  have h (z : E v) : ‖L z‖ ^ 2 = (f z).re := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ)]
    exact congrArg Complex.re (hp (update_tuple hx v z) (update_tuple hx v z))
  have hunit (z : E v) (hz : ‖z‖ = 1) : ‖L z‖ = ‖L (b v)‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h, h]
    refine congrArg Complex.re (finprod_congr ?_)
    intro w
    by_cases hw : w = v
    · subst w; simp [inner_self_eq_norm_sq_to_K, hz, hb]
    · rw [update_of_ne hw, update_of_ne hw]
  have hbd (z : E v) : ‖L z‖ ≤ ‖L (b v)‖ * ‖z‖ := by
    by_cases hz : z = 0
    · simp [hz]
    have a := hunit ((‖z‖ : ℂ)⁻¹ • z) (by simp [norm_smul, hz])
    rw [← a, map_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg
      (norm_nonneg _), mul_right_comm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz), one_mul]
  exact (L.mkContinuous _ hbd).continuous

/-- Extend a membership condition from tuples in a total set to
arbitrary admissible tuples. -/
public lemma pure_total {U : ∀ v, Set (E v)}
    (hu : ∀ v, (span ℂ (U v)).topologicalClosure = ⊤)
    (he : ∀ᶠ v in cofinite, b v ∈ U v)
    {S : Submodule ℂ H} (hs : IsClosed (S : Set H))
    (h : ∀ x, (x ⇝ b) → (∀ v, x v ∈ U v) → P x ∈ S)
    {x} (hx : x ⇝ b) : P x ∈ S := by
  classical
  have hf : Set.Finite {v | x v ∉ U v} := by
    change ∀ᶠ v in cofinite, x v ∈ U v
    filter_upwards [he, hx] with v hv heq using heq.symm ▸ hv
  suffices ∀ s : Finset V, (∀ v ∉ s, x v ∈ U v) → P x ∈ S by
    apply this hf.toFinset
    simp
  clear hf
  intro s
  induction s using Finset.induction_on generalizing x with
  | empty => exact fun hh => h _ hx (by simpa using hh)
  | @insert v s _ ih =>
    intro hh
    have ht : ⊤ ≤ S.comap (P.toLinearMap x v) := by
      rw [← hu v]
      refine topologicalClosure_minimal _ (span_le.mpr ?_) (hs.preimage (cont_of_pure hb hp hx v))
      intro z hz
      refine ih (update_tuple hx v z) ?_
      intro w hw
      by_cases heq : w = v
      · subst w; rwa [update_self]
      · rw [update_of_ne heq]
        exact hh w (by simp [heq, hw])
    simpa using (show P (update x v (x v)) ∈ S from ht trivial)

/-- Hilbert basis consisting of pure vectors from prescribed local submodules. -/
public lemma pure_basis [∀ v, SeparableSpace (E v)] [∀ v, CompleteSpace (E v)]
    [CompleteSpace H]
    (hp_top : (span ℂ (P '' {x | x ⇝ b})).topologicalClosure = ⊤)
    {S : ∀ v, Submodule ℂ (E v)} (hs : ∀ v, Dense (S v : Set (E v)))
    (he : ∀ᶠ v in cofinite, b v ∈ S v) :
    ∃ (ι : Type u) (e : HilbertBasis ι ℂ H), ∀ i, ∃ x, (x ⇝ b) ∧
      (∀ v, x v ∈ S v) ∧ P x = e i := by
  classical
  choose I g hg he' using fun v => basis_of_dense (hs v) (hb v)
  let x (i : ∀ v, I v) (v) := g v (i v)
  let ι := {i : ∀ v, I v // x i ⇝ b}
  let e (i : ι) := P (x i.val)
  have hort : Orthonormal ℂ e := by
    refine orthonormal_iff_ite.mpr fun i j => ?_
    unfold e
    rw [hp i.prop j.prop]
    split_ifs with heq
    · subst j
      exact finprod_eq_one_of_forall_eq_one fun v =>
        (orthonormal_iff_ite.mp (g v).orthonormal (i.val v) _).trans (ite_eq_left rfl)
    obtain ⟨v, hv⟩ : ∃ v, i.val v ≠ j.val v := by
      by_contra! h
      exact heq (Subtype.ext (funext h))
    refine finprod_eq_zero _ v ((g v).orthonormal.2 hv) ?_
    change ∀ᶠ w in cofinite, ⟪x i.val w, x j.val w⟫_ℂ = 1
    filter_upwards [i.prop, j.prop] with w h₁ h₂
    simp [h₁, h₂, inner_self_eq_norm_sq_to_K, hb]
  have htop : ⊤ ≤ (span ℂ (range e)).topologicalClosure := by
    rw [← hp_top]
    refine topologicalClosure_minimal _ (span_le.mpr ?_) (isClosed_topologicalClosure _)
    rintro _ ⟨y, hy, rfl⟩
    refine pure_total hb hp (fun v => (g v).dense_span) (he.mono fun v => he' v)
      (isClosed_topologicalClosure _) ?_ hy
    intro z hz hz'
    choose i hi using hz'
    have heq : x i = z := funext hi
    subst z
    exact le_topologicalClosure _ (subset_span ⟨⟨i, hz⟩, rfl⟩)
  refine ⟨ι, .mk hort htop, fun i => ⟨_, i.prop, fun v => hg v _, ?_⟩⟩
  rw [HilbertBasis.coe_mk]

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
