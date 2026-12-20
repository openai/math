module
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Asymptotics.Theta
public import Mathlib.Topology.Algebra.OpenSubgroup
public import Mathlib.Topology.Irreducible

/-!
# Auxiliary results for complex uniformization
-/

public section

open Filter Topology Asymptotics

namespace SAV.Torus

section Compact

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

private theorem global_bigO (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, f =O[𝓝 x] g) : ∃ c, ∀ x, f x ≤ c * g x := by
  let U (c : ℝ) := interior {x | f x ≤ c * g x}
  have hU : Monotone U := fun _ _ hc => interior_mono fun x hx =>
    le_trans hx (mul_le_mul_of_nonneg_right hc (hg x))
  have cover : Set.univ ⊆ ⋃ c, U c := by
    intro x _
    obtain ⟨c,hc⟩ := isBigO_iff.mp (h x)
    refine Set.mem_iUnion.mpr ⟨c, mem_interior_iff_mem_nhds.mpr ?_⟩
    filter_upwards [hc] with y hy
    rw [Real.norm_of_nonneg (hf _), Real.norm_of_nonneg (hg _)] at hy
    exact hy
  obtain ⟨c,hc⟩ := isCompact_univ.elim_directed_cover U
    (fun _ => isOpen_interior) cover hU.directed_le
  exact ⟨c, fun x => show x ∈ {y | f y ≤ c * g y} from interior_subset (hc (Set.mem_univ x))⟩

theorem global_theta (f g : X → ℝ) (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x)
    (h : ∀ x, f =Θ[𝓝 x] g) :
    ∃ c > (0 : ℝ), ∀ x, f x ≤ c * g x ∧ g x ≤ c * f x := by
  obtain ⟨c,hc⟩ := global_bigO f g hf hg fun x => (h x).1
  obtain ⟨d,hd⟩ := global_bigO g f hg hf fun x => (h x).2
  exact ⟨max 1 (max c d), by positivity, fun x =>
    ⟨(hc x).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_left ..)) (hg x)),
     (hd x).trans (mul_le_mul_of_nonneg_right (le_max_of_le_right (le_max_right ..)) (hf x))⟩⟩

theorem tendsto_of_test {d : X → ℝ} (hd : Continuous d) {x : X}
    (h : ∀ y, d y = 0 → y = x)
    {α : Type*} {l : Filter α} {f : α → X} (hf : Tendsto (d ∘ f) l (𝓝 0)) :
    Tendsto f l (𝓝 x) := by
  rw [tendsto_nhds]
  intro s hs hx
  have hn : 0 ∉ d '' sᶜ := by rintro ⟨y,hy,he⟩; exact hy (h y he ▸ hx)
  filter_upwards [hf.eventually ((hd.isClosedMap _ hs.isClosed_compl).isOpen_compl.mem_nhds hn)]
    with i hi
  exact not_not.mp fun h' => hi (Set.mem_image_of_mem _ h')

end Compact

section Rectangle

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedAddCommGroup F] [NormedSpace 𝕜 F]

theorem rectangle {f : E × E → F} {f' : E × E →L[𝕜] F} {z : E}
    (hf : HasStrictFDerivAt f f' (z,z))
    {α : Type*} {l : Filter α} {x y : α → E}
    (hx : Tendsto x l (𝓝 z)) (hy : Tendsto y l (𝓝 z)) :
    (fun i => f (x i, y i) - f (x i, z) - (f (z, y i) - f (z,z))) =o[l] (fun i => y i - z) := by
  have h (w : α → E) (hw : Tendsto w l (𝓝 z)) :
      (fun i => f (w i, y i) - f (w i, z) - f' (0, y i - z)) =o[l] (fun i => y i - z) := by
    have hh := hf.isLittleO.comp_tendsto ((hw.prodMk_nhds hy).prodMk_nhds
      (hw.prodMk_nhds tendsto_const_nhds))
    have e i : (w i, y i) - (w i, z) = (0, y i - z) := Prod.ext (sub_self _) rfl
    rw [isLittleO_iff]
    intro c hc
    filter_upwards [isLittleO_iff.mp hh hc] with i hi
    change ‖f (w i, y i) - f (w i, z) - f' ((w i, y i) - (w i, z))‖ ≤
      c * ‖(w i, y i) - (w i, z)‖ at hi
    rw [e, Prod.norm_def] at hi
    simpa using hi
  simpa using (h x hx).sub (h _ tendsto_const_nhds)

end Rectangle

section Surjectivity

variable {G E : Type*} [AddCommGroup G] [AddCommGroup E] [Module ℝ E]

/-- Algebraic irreducibility implies analytic connectedness, given compactness,
a local exponential and properness of translated multiplication. -/
theorem surj_of_irred [TopologicalSpace G] [IrreducibleSpace G]
    (h : ∀ (n : ℕ) (z : G), IsClosed (Set.range (fun x : G => z + n • x)))
    (e : E →+ G) (he : Finite (G ⧸ e.range)) : Function.Surjective e := by
  classical
  let n := Nat.card (G ⧸ e.range)
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  let C (q : G ⧸ e.range) := Set.range (fun x : G => q.out + n • x)
  let s := Set.finite_range C
  have cover : Set.univ ⊆ ⋃₀ (s.toFinset : Set (Set G)) := by
    intro x _
    let q : G ⧸ e.range := x
    obtain ⟨v,hv⟩ := QuotientAddGroup.eq.mp (show (↑q.out : G ⧸ e.range) = ↑x from q.out_eq)
    refine ⟨C q, s.mem_toFinset.mpr ⟨q,rfl⟩, e ((n : ℝ)⁻¹ • v), ?_⟩
    dsimp only
    rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ hn, hv, add_neg_cancel_left]
  have hc (t : Set G) (ht : t ∈ s.toFinset) : IsClosed t := by
    obtain ⟨_,rfl⟩ := s.mem_toFinset.mp ht
    exact h _ _
  obtain ⟨t,ht,ht'⟩ := isIrreducible_iff_sUnion_isClosed.mp
    (IrreducibleSpace.isIrreducible_univ G) _ hc cover
  obtain ⟨q,rfl⟩ := s.mem_toFinset.mp ht
  intro x
  obtain ⟨y,hy⟩ := ht' (Set.mem_univ (q.out + x))
  have : n • y = x := add_left_cancel hy
  rw [← this]
  change n • y ∈ e.range
  rw [← QuotientAddGroup.eq_zero_iff, QuotientAddGroup.mk_nsmul]
  exact card_nsmul_eq_zero'

end Surjectivity
end SAV.Torus
