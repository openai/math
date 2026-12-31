module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel.SubRule
public import OAI.NumberTheory.Langlands.HeckeLFunctions.CProfiles

/-!
# Compatibility of Profiles with permitted profiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel

open CompactlySupported

variable {Z Y : Type} [TopologicalSpace Z] [TopologicalSpace Y]
    {P : Permission Z}
    {A : Submodule ℂ C_c(Z, ℂ)}
    {D : Type} [AddCommGroup D] [Module ℂ D]

variable (j : C_c(Y, ℂ) →ₗ[ℂ] D)

/-- Ordinary profile within the rule's domains. -/
structure Lift (h : P.DvsC Y) (f : Profiles D A P.n) : Prop where
  vertex (i) : j (P.vertexC Y i h) = f.1 i
  edge (p) : P.edgeC Y p h = (f.2 p).val

lemma lift_vertex (i : Fin P.n) (x) : Lift j (P.unaryC Y i x)
    (Profiles.vertex (A := A) i (j x)) := by
  constructor
  · intro l
    by_cases e : l = i <;> simp [Profiles.vertex, e]
  · intro p; simp [Profiles.vertex]

lemma lift_edge (p : PairIdx P.n) (b : A) (hb : b.val ∈ CcOnC (P.perm p)) :
    Lift j (P.graphC Y p ⟨b.val, hb⟩) (Profiles.edge p b) := by
  constructor
  · intro i; simp [Profiles.edge]
  · intro q
    by_cases e : q = p <;> simp [Profiles.edge, e]

lemma lift_zero : Lift j (0 : P.DvsC Y) (0 : Profiles D A P.n) := by
  constructor
  · intro; simp
  · intro; simp

variable {j}
    {h k : P.DvsC Y} {f g : Profiles D A P.n}

lemma Lift.add (l : Lift j h f) (m : Lift j k g) : Lift j (h+k) (f+g) where
  vertex i := by rw [map_add, map_add, l.vertex, m.vertex]; rfl
  edge p := by rw [map_add, l.edge, m.edge]; rfl

lemma Lift.unique (l : Lift j h f) (m : Lift j h g) : f = g :=
  Prod.ext (funext fun i => (l.vertex i).symm.trans (m.vertex i))
    (funext fun p => Subtype.ext ((l.edge p).symm.trans (m.edge p)))

lemma Lift.injective (hj : Function.Injective j) (l : Lift j h f) (m : Lift j k f) : h = k := by
  apply Permission.extC
  · exact fun i => hj ((l.vertex i).trans (m.vertex i).symm)
  · exact fun p => (l.edge p).trans (m.edge p).symm

lemma exists_lift_iff : (∃ f : Profiles D A P.n, Lift j h f) ↔
    ∀ p, P.edgeC Y p h ∈ A := by
  constructor
  · rintro ⟨f,l⟩ p
    rw [l.edge p]; exact (f.2 p).prop
  · intro hm
    exact ⟨⟨fun i => j (P.vertexC Y i h), fun p => ⟨_, hm p⟩⟩,
      fun _ => rfl, fun _ => rfl⟩

/-- Build explicit ordinary profile from any permitted components. -/
def assemble (P : Permission Z) (u : Fin P.n → C_c(Y, ℂ)) (e : ∀ p, CcOnC (P.perm p)) :
    P.DvsC Y :=
  ∑ i, P.unaryC Y i (u i) + ∑ p, P.graphC Y p (e p)

lemma vertex_assemble (u e i) :
    P.vertexC Y i (assemble P u e) = u i := by simp [assemble]

lemma edge_assemble (u e p) :
    P.edgeC Y p (assemble P u e) = (e p).val := by simp [assemble]

lemma lift_exists_iff : (∃ h : P.DvsC Y, Lift j h f) ↔
    (∀ i, f.1 i ∈ Set.range j) ∧ ∀ p, (f.2 p).val ∈ CcOnC (P.perm p) := by
  constructor
  · rintro ⟨h,l⟩
    exact ⟨fun i => ⟨_,l.vertex i⟩, fun p => by rw [← l.edge p]; exact P.edgeC_mem ..⟩
  · rintro ⟨hv,he⟩
    choose u hu using hv
    refine ⟨assemble P u (fun p => ⟨_, he p⟩), fun i => ?_, fun p => ?_⟩
    · rw [vertex_assemble, hu]
    · exact edge_assemble ..

lemma Lift.induction (l : Lift j h f) (M : P.DvsC Y → Profiles D A P.n → Prop)
    (v : ∀ i x, M (P.unaryC Y i x) (Profiles.vertex i (j x)))
    (e : ∀ p (b : A) hb, M (P.graphC Y p ⟨b.val,hb⟩) (Profiles.edge p b))
    (z : M 0 0)
    (a : ∀ ⦃h k f g⦄, M h f → M k g → M (h+k) (f+g)) : M h f := by
  have sum {ι : Type} (s : Finset ι) (x : ι → _) (y : ι → _) (h : ∀ i, M (x i) (y i)) :
      M (∑ i ∈ s, x i) (∑ i ∈ s, y i) := by
    classical
    induction s using Finset.induction with
    | empty => simpa using z
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact a (h i) ih
  have hp (p) : (f.2 p).val ∈ CcOnC (P.perm p) := by
    rw [← l.edge p]
    exact P.edgeC_mem ..
  have eq : assemble P (fun i => P.vertexC Y i h) (fun p => ⟨_, hp p⟩) = h := by
    apply Permission.extC
    · intro i; exact vertex_assemble ..
    · intro p; exact (edge_assemble ..).trans (l.edge p).symm
  suffices M (assemble P (fun i => P.vertexC Y i h) (fun p => ⟨_, hp p⟩))
      ((∑ i, Profiles.vertex i (f.1 i)) + ∑ p, Profiles.edge p (f.2 p)) by
    rwa [eq, Profiles.decomp] at this
  exact a (sum _ _ _ fun i => by rw [← l.vertex i]; exact v ..)
    (sum _ _ _ fun p => e ..)

end OAI.NumberTheory.Langlands.HeckeLFunctions.Kernel
