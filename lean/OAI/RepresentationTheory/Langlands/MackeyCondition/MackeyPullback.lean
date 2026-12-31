module

public import OAI.RepresentationTheory.Langlands.MackeyCondition.Mackey
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Base change of Mackey condition
-/

public section

namespace OAI.RepresentationTheory.Langlands.MackeyCondition

variable {G H B B' : Type*} [Group G] [Group H] [Group B] [Group B']
  {ι : Type*} {A A' : ι → Type*} [∀ i, Group (A i)] [∀ i, Group (A' i)]
  {f : H →* G} {g : B →* G}
  {a : ∀ i, A i →* H} {b : ∀ i, A i →* B} {r : ι → G}
  {u : B' →* B} {v : ∀ i, A' i →* A i} {b' : ∀ i, A' i →* B'}

/-- Pull back the restricting group along a hom transitive on each coset space. -/
lemma pullback (h : MackeyCondition f g a b r)
    (comm : ∀ i x, u (b' i x) = b i (v i x))
    (lift : ∀ i t x, u t = b i x → ∃ y, b' i y = t ∧ v i y = x)
    (surj : ∀ i t, ∃ t' x, u t' = t * b i x) :
    MackeyCondition f (g.comp u) (fun i ↦ (a i).comp (v i)) b' r where
  comm i x := by simp only [MonoidHom.comp_apply, comm, h.comm]
  surj z := by
    obtain ⟨i, t, y, e⟩ := h.surj z
    obtain ⟨t', x, he⟩ := surj i t
    refine ⟨i, t', y * a i x, ?_⟩
    rw [MonoidHom.comp_apply, he, map_mul, mul_assoc, h.comm, ← mul_assoc, e,
      mul_assoc, map_mul]
  distinct e := h.distinct e
  stabilizer {i t y} e := by
    obtain ⟨x, he, hx⟩ := h.stabilizer (t := u t) e
    obtain ⟨z, hz, hz'⟩ := lift i t x he.symm
    exact ⟨z, hz, by rw [MonoidHom.comp_apply, hz', hx]⟩

lemma pullback_dense [TopologicalSpace B] [IsTopologicalGroup B]
    (h : MackeyCondition f g a b r)
    (comm : ∀ i x, u (b' i x) = b i (v i x))
    (lift : ∀ i t x, u t = b i x → ∃ y, b' i y = t ∧ v i y = x)
    (dense : DenseRange u) (ho : ∀ i, IsOpen (Set.range (b i))) :
    MackeyCondition f (g.comp u) (fun i ↦ (a i).comp (v i)) b' r := by
  apply h.pullback comm lift
  intro i t
  have hs : IsOpen {z | t⁻¹ * z ∈ Set.range (b i)} :=
    (ho i).preimage (continuous_const.mul continuous_id')
  obtain ⟨t', x, he⟩ := dense.exists_mem_open hs ⟨t, 1, by simp⟩
  exact ⟨t', x, by rw [he, mul_inv_cancel_left]⟩

lemma prod (h : MackeyCondition f g a b r) (S : Type*) [Group S] :
    MackeyCondition f (g.comp (MonoidHom.fst B S))
      (fun i ↦ (a i).comp (MonoidHom.fst _ S))
      (fun i ↦ (b i).prodMap (.id S)) r := by
  apply h.pullback (fun _ _ ↦ rfl)
  · rintro i ⟨t,s⟩ x (h : t = b i x)
    subst t
    exact ⟨(x,s), rfl, rfl⟩
  · exact fun i t ↦ ⟨(t,1), 1, by simp⟩

end OAI.RepresentationTheory.Langlands.MackeyCondition
