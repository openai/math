module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Tracer

/-!
# Trace by finite summation

Integration of locally constant functions against finitely additive
weights on the clopen algebra.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Set

public structure Tally (X : Type) [TopologicalSpace X] where
  mass : Set X → ℝ
  add {s t} : IsClopen s → IsClopen t → Disjoint s t →
    mass (s ∪ t) = mass s + mass t

namespace Tally

variable {X : Type} [TopologicalSpace X] (m : Tally X)

public lemma empty : m.mass ∅ = 0 := by
  have := m.add isClopen_empty isClopen_empty (disjoint_empty _)
  rwa [union_empty, left_eq_add] at this

variable {α : Type}

lemma biUnion (s : Finset α) (u : α → Set X)
    (hu : ∀ i ∈ s, IsClopen (u i))
    (d : (s : Set α).PairwiseDisjoint u) :
    m.mass (⋃ i ∈ s, u i) = ∑ i ∈ s, m.mass (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [m.empty]
  | @insert a s ha ih =>
    have hu' : ∀ i ∈ s, IsClopen (u i) := fun i hi => hu _ (by simp [hi])
    rw [Finset.sum_insert ha, ← ih hu' (d.subset (by simp)),
      Finset.set_biUnion_insert]
    apply m.add (hu _ (by simp)) (s.finite_toSet.isClopen_biUnion hu')
    exact disjoint_iUnion_right.mpr fun i => disjoint_iUnion_right.mpr fun hi =>
      d (by simp) (by simp [hi]) (by aesop)
public lemma clopen (f : LocallyConstant X α) (s : Set α) : IsClopen (f ⁻¹' s) :=
  ⟨isOpen_compl_iff.mp (f.isLocallyConstant sᶜ), f.isLocallyConstant s⟩

variable [CompactSpace X]

def value (f : LocallyConstant X ℝ) :=
  ∑ a ∈ f.range_finite.toFinset, a * m.mass (f ⁻¹' {a})

lemma value_factor (f : LocallyConstant X ℝ) (g : LocallyConstant X α)
    (h : α → ℝ) (e : ∀ x, f x = h (g x)) :
    m.value f = ∑ a ∈ g.range_finite.toFinset, h a * m.mass (g ⁻¹' {a}) := by
  classical
  have maps : ∀ a ∈ g.range_finite.toFinset, h a ∈ f.range_finite.toFinset := by
    simp only [Finite.mem_toFinset]
    rintro _ ⟨x,rfl⟩
    exact ⟨_, e x⟩
  rw [← Finset.sum_fiberwise_of_maps_to maps]
  apply Finset.sum_congr rfl
  intro b _
  have heq : f ⁻¹' {b} =
      ⋃ a ∈ g.range_finite.toFinset.filter (fun a => h a = b), g ⁻¹' {a} := by
    ext x
    simp [e]
  rw [heq,m.biUnion,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro a ha
    rw [(Finset.mem_filter.mp ha).2]
  · exact fun _ _ => clopen g _
  · exact fun _ _ _ _ ne => (disjoint_singleton.mpr ne).preimage _


public def integrate : LocallyConstant X ℝ →ₗ[ℝ] ℝ where
  toFun := m.value
  map_add' f g := by
    let k : LocallyConstant X (ℝ × ℝ) := ⟨_, f.isLocallyConstant.prodMk g.isLocallyConstant⟩
    rw [m.value_factor (f+g) k (fun x => x.1+x.2) (fun _ => rfl),
        m.value_factor f k Prod.fst (fun _ => rfl),
        m.value_factor g k Prod.snd (fun _ => rfl)]
    simp [add_mul, Finset.sum_add_distrib]
  map_smul' c f := by
    rw [m.value_factor (c • f) f (c * ·) (fun _ => rfl)]
    simp [value,mul_assoc,Finset.mul_sum]

public lemma integrate_apply (f) :
    m.integrate f = ∑ a ∈ f.range_finite.toFinset, a * m.mass (f ⁻¹' {a}) := by rfl

public lemma nonneg (h : ∀ s, IsClopen s → 0 ≤ m.mass s) (f)
    (hf : ∀ x, 0 ≤ f x) : 0 ≤ m.integrate f := by
  rw [integrate_apply]
  apply Finset.sum_nonneg
  simp only [Finite.mem_toFinset]
  rintro _ ⟨x,rfl⟩
  exact mul_nonneg (hf x) (h _ (clopen f _))

public lemma indicator (f : LocallyConstant X ℝ) (s : Set X)
    (e : ∀ x, f x = s.indicator (fun _ => 1) x) :
    m.integrate f = m.mass s := by
  classical
  have he : f ⁻¹' {1} = s := by ext; simp [e]
  rw [integrate_apply, Finset.sum_eq_single 1]
  · rw [he,one_mul]
  · simp only [Finite.mem_toFinset]
    rintro _ ⟨x,rfl⟩ h
    rw [e] at h
    have : f x = 0 := by
      rw [e]
      by_cases hx : x ∈ s <;> simp [hx] at h ⊢
    rw [this,zero_mul]
  · intro h
    have : f ⁻¹' {1} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => h (f.range_finite.mem_toFinset.mpr ⟨x,hx⟩)
    rw [this,m.empty,mul_zero]

public lemma invariant (g : X → X) (hg : Function.Surjective g)
    (agree : ∀ s, IsClopen s → m.mass (g ⁻¹' s) = m.mass s)
    (f f' : LocallyConstant X ℝ) (e : ∀ x, f x = f' (g x)) :
    m.integrate f = m.integrate f' := by
  have eq : range f = range f' := by
    rw [show ⇑f = f' ∘ g from funext e, hg.range_comp]
  rw [integrate_apply,integrate_apply]
  apply Finset.sum_congr
  · ext; simp [eq]
  intro a _
  rw [show f ⁻¹' {a} = g ⁻¹' (f' ⁻¹' {a}) by ext; simp [e],
    agree _ (clopen f' _)]

end OAI.NumberTheory.Langlands.LatticeModifications.Tally
