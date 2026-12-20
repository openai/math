module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.Sub

/-! Finite sums. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.HeckeWeil.AR
namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {X Y Z : C.Obj}
variable {ι : Type} [Finite ι] {A : ι → C.Obj}

def eval (A : ι → C.Obj) (i : ι) : C.pi A ⟶ₒ A i :=
  ⟨_, IsHom.wire (C.weval _ i)⟩

@[simp] theorem eval_apply (i : ι) (x : C.pi A) : eval A i x = x i := rfl

theorem IsHom.pi {f : X → C.pi A} (h : ∀ i, IsHom X (A i) (fun x => f x i)) :
    IsHom X (C.pi A) f := by
  have q : (X ×ₒ C.pi A).IsCut (fun p => ∀ i, f p.1 i = p.2 i) :=
    IsCut.all fun i => ((h i).comp (fst ..)).eq ((eval A i).isHom.comp (snd ..))
  exact q.congr fun _ => funext_iff.symm

def Hom.pi (f : ∀ i, X ⟶ₒ A i) : X ⟶ₒ C.pi A :=
  ⟨fun x i => f i x, IsHom.pi (fun i => (f i).isHom)⟩

@[simp] theorem Hom.pi_apply (f : ∀ i, X ⟶ₒ A i) (x : X) (i : ι) :
    Hom.pi f x i = f i x := rfl

def Hom.piMap {B : ι → C.Obj} (f : ∀ i, A i ⟶ₒ B i) :
    C.pi A ⟶ₒ C.pi B :=
  Hom.pi fun i => (f i).comp (eval A i)


@[simp] theorem Hom.piMap_apply {B : ι → C.Obj} (f : ∀ i, A i ⟶ₒ B i)
    (x : C.pi A) (i : ι) : Hom.piMap f x i = f i (x i) := rfl

section
variable [DecidableEq ι]

def single (A : ι → C.Obj) (i : ι) : A i ⟶ₒ C.pi A :=
  ⟨Pi.single (M := fun i => A i) i, IsHom.pi (by
    intro j
    by_cases h : j = i
    · subst j; simpa using IsHom.id (A i)
    · simpa [Pi.single_eq_of_ne h] using IsHom.zero (X := A i) (Y := A j))⟩

@[simp] theorem single_apply_same (i : ι) (x : A i) :
    single A i x i = x := Pi.single_eq_same (M := fun i => A i) i x

@[simp] theorem single_apply_of_ne {i j : ι} (h : j ≠ i) (x : A i) :
    single A i x j = 0 := Pi.single_eq_of_ne (M := fun i => A i) h x

end

namespace Cut

def pi (U : ∀ i, (A i).Cut) : (C.pi A).Cut :=
  (IsCut.all fun i => (U i).isCut.comp (eval A i).isHom).cut

@[simp] theorem mem_pi {U : ∀ i, (A i).Cut} {x : C.pi A} :
    x ∈ pi U ↔ ∀ i, x i ∈ U i := .rfl

@[simp] theorem pi_top : pi (fun i => (⊤ : (A i).Cut)) = ⊤ := by ext; simp
@[simp] theorem pi_bot : pi (fun i => (⊥ : (A i).Cut)) = ⊥ := by
  ext; simp; exact funext_iff.symm


@[simp] theorem eval_map_pi (U : ∀ i, (A i).Cut) (i : ι) :
    (eval A i).map (pi U) = U i := by
  classical
  apply le_antisymm (Hom.map_le.mpr fun _ h => mem_pi.mp h i)
  intro x hx
  refine Hom.mem_map.mpr ⟨single A i x, mem_pi.mpr ?_, single_apply_same i x⟩
  intro j
  rcases eq_or_ne j i with rfl | h
  · rwa [single_apply_same]
  · simp [h]

end Cut

-- Avoid redundant Finite in length theorem.
end OAI.NumberTheory.ShaFiniteness.Stage.Obj

namespace OAI.NumberTheory.ShaFiniteness.Stage.Obj

variable {C : Stage} {ι : Type} [Fintype ι] {A : ι → C.Obj}

theorem Cut.len_pi (U : ∀ i, (A i).Cut) :
    len (pi U) = ∑ i, len (U i) := by
  classical
  suffices ∀ s : Finset ι, len (pi fun i => if i ∈ s then U i else ⊥) = ∑ i ∈ s, len (U i) by
    simpa using this .univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [← (eval A i).rank, eval_map_pi, ite_eq_left (Finset.mem_insert_self ..),
        Finset.sum_insert hi, ← ih]
    congr 2
    ext x
    simp only [mem_inf, mem_pi, Hom.mem_ker, eval_apply]
    constructor
    · rintro ⟨h,e⟩ j
      rcases eq_or_ne j i with rfl | hj
      · simp [e]
      · simpa [hj] using h j

    · intro h
      have e : x i = 0 := by simpa [hi] using h i
      refine ⟨fun j => ?_, e⟩
      rcases eq_or_ne j i with rfl | hj
      · simp [e]
      · simpa [hj] using h j

theorem vol_pi (A : ι → C.Obj) : (C.pi A).vol = ∑ i, (A i).vol := by
  simpa using Cut.len_pi (fun i => (⊤ : (A i).Cut))

theorem sum_single [DecidableEq ι] (x : C.pi A) :
    ∑ i, single A i (x i) = x := by
  funext i
  change eval A i (∑ j, single A j (x j)) = x i
  rw [map_sum, Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Ne.symm h]
  · simp

end OAI.NumberTheory.ShaFiniteness.Stage.Obj
