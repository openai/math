module

public import OAI.NumberTheory.Langlands.SmRep.Schur
public import OAI.NumberTheory.Langlands.SmRep.Semisimple
public import OAI.NumberTheory.Langlands.SmRep.Family

/-!
# Jacobson density for smooth representations
-/

@[expose] public section

open Filter
open scoped Topology

noncomputable section

namespace OAI.NumberTheory.Langlands.SmRep

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H]

variable {ι : Type} [Finite ι] (A : ι → SmRep G)

lemma semisimple_pi (h : ∀ i, (A i).Semisimple) : (pi A).Semisimple := by
  intro S hs
  apply S.eq_top_iff.mpr
  intro x
  let := Fintype.ofFinite ι
  rw [← sum_single A x]
  apply S.sum_mem
  intro i _
  have le := (h i).range_le (single A i) S (fun σ hσ _ => hs σ hσ _)
  exact le ⟨_,rfl⟩

/-- One test vector per representation (repetitions allowed). -/
lemma density_pi (h : ∀ i, (A i).Semisimple)
    (T : ∀ i, A i →ₗ[ℂ] A i)
    (comm : ∀ i j (f : (A i).Hom (A j)) x, T j (f x) = f (T i x))
    (x : ∀ i, A i) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (g : J → G),
      ∀ i, ∑ j, c j • (A i).ρ (g j) (x i) = T i (x i) := by
  let v : pi A := x
  let w : pi A := fun i => T i (x i)
  suffices hw : w ∈ (pi A).span {v} by
    obtain ⟨_,_,c,g,e⟩ := exists_sum_of_mem_span_singleton hw
    refine ⟨_,inferInstance,c,g,fun i => ?_⟩
    have he := congrArg (proj A i) e
    simp only [map_sum, map_smul] at he
    exact he
  let := Fintype.ofFinite ι
  obtain ⟨p,hp,peq⟩ := (semisimple_pi A h).projection ((pi A).span {v})
  suffices he : w = p w by rw [he]; exact hp w
  apply proj_ext
  intro i
  calc
    _ = T i (proj A i v) := rfl
    _ = T i (proj A i (p v)) := by rw [peq v ((pi A).mem_span_singleton _)]
    _ = proj A i (p w) := by
      rw [← sum_single A v, ← sum_single A w]
      simp only [map_sum]
      exact Finset.sum_congr rfl fun j _ => comm j i ((proj A i).comp (p.comp (single A j))) _

variable {π : SmRep G}

lemma Irred.density (h : π.Irred) (hs : π.ScalarEnd)
    (T : π →ₗ[ℂ] π) {s : Set π} (hf : s.Finite) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (g : J → G),
      ∀ x ∈ s, ∑ j, c j • π.ρ (g j) x = T x := by
  have := hf.to_subtype
  obtain ⟨_,_,c,g,e⟩ := density_pi (fun _ : s => π) (fun _ => h.semisimple)
    (fun _ => T) (fun _ _ f x => by obtain ⟨_,rfl⟩ := hs f; simp) (fun a => a.val)
  exact ⟨_,inferInstance,c,g,fun x hx => e ⟨x,hx⟩⟩

lemma density_irred (h : ∀ i, (A i).Irred) (hs : ∀ i, (A i).ScalarEnd)
    (hne : ∀ i j, (A i).IsIso (A j) → i = j)
    (T : ∀ i, A i →ₗ[ℂ] A i)
    (s : ∀ i, Set (A i)) (hf : ∀ i, (s i).Finite) :
    ∃ (J : Type) (_ : Fintype J) (c : J → ℂ) (g : J → G),
      ∀ i, ∀ x ∈ s i, ∑ j, c j • (A i).ρ (g j) x = T i x := by
  have comm (i j) (f : (A i).Hom (A j)) (x) : T j (f x) = f (T i x) := by
    by_cases hn : f = 0
    · simp [hn]
    have he := hne i j ((h i).isIso (h j) hn)
    subst j
    obtain ⟨_,rfl⟩ := hs i f
    simp
  have := fun i => (hf i).to_subtype
  obtain ⟨_,_,c,g,e⟩ := density_pi (fun a : Σ i, s i => A a.1) (fun _ => (h _).semisimple)
    (fun a => T a.1) (fun a b => comm a.1 b.1) (fun a => a.2.val)
  exact ⟨_,inferInstance,c,g,fun i x hx => e ⟨i,x,hx⟩⟩

end OAI.NumberTheory.Langlands.SmRep
