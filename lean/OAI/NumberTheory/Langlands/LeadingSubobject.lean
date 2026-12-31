module

public import OAI.NumberTheory.Langlands.Length.LengthBipro
import Mathlib.Data.Finset.Max

/-!
# Leading subobject along ordered coordinates

We call it "head": the leading (last possible) coefficient in
the order. Thus at i this uses the subobject lying inside the closed
prefix ending at i. The order is explicit; the same indexing type
can be used with multiple orders.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] {I : Type*}

namespace Sb

variable [Finite I] (X : I → C)

open Classical in
def face (s : Set I) : Sb (bipro X) :=
  prodPi fun i => if i ∈ s then ⊤ else ⊥

@[simp] theorem face_empty : face X ∅ = ⊥ := by simp [face]
@[simp] theorem face_univ : face X Set.univ = ⊤ := by simp [face]

variable {X}

@[simp] theorem mem_face {s : Set I} {x : El (bipro X)} :
    x ∈ face X s ↔ ∀ i ∉ s, bipro.proj X i x = 0 := by
  simp only [face, mem_prodPi]
  apply forall_congr'
  intro i
  by_cases h : i ∈ s <;> simp [h]

theorem face_mono {s t : Set I} (h : s ⊆ t) : face X s ≤ face X t :=
  fun _ hx => mem_face.mpr fun i hi => mem_face.mp hx i (fun his => hi (h his))

theorem face_inter (s t : Set I) : face X (s ∩ t) = face X s ⊓ face X t := by
  classical
  unfold face
  rw [← prodPi_inf]
  congr 1
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

theorem face_union (s t : Set I) : face X (s ∪ t) = face X s ⊔ face X t := by
  classical
  unfold face
  rw [← prodPi_sup]
  congr 1
  funext i
  by_cases hs : i ∈ s <;> by_cases ht : i ∈ t <;> simp [hs, ht]

theorem face_compl_singleton (i : I) : face X {i}ᶜ = (bipro.proj X i).ker := by
  apply Sb.ext
  simp

variable (U : Sb (bipro X)) (o : LinearOrder I)

def head (i : I) : Sb (X i) :=
  (bipro.proj X i).push (U ⊓ face X (Set.Iic i))

theorem mem_head {i : I} {x : El (X i)} :
    x ∈ U.head o i ↔ ∃ y ∈ U, (∀ j, i < j → bipro.proj X j y = 0) ∧ bipro.proj X i y = x := by
  simp [head, Mor.mem_push, and_assoc]

theorem mem_head_iff_tuple {i : I} {x : El (X i)} :
    x ∈ U.head o i ↔ ∃ y : ∀ j, El (X j), bipro.tuple y ∈ U ∧
      (∀ j, i < j → y j = 0) ∧ y i = x := by
  constructor
  · intro h
    obtain ⟨y, h, hy⟩ := (U.mem_head o).mp h
    exact ⟨_, by simpa, hy⟩
  · rintro ⟨y, h, hy⟩
    exact (U.mem_head o).mpr ⟨_, h, by simpa⟩

theorem head_mono {U V : Sb (bipro X)} (h : U ≤ V) (i : I) :
    U.head o i ≤ V.head o i :=
  Mor.push_mono _ (inf_le_inf_right _ h)

@[simp] theorem head_prodPi (S : ∀ i, Sb (X i)) (i : I) :
    (prodPi S).head o i = S i := by
  simp [head, face, ← prodPi_inf]

@[simp] theorem head_top (i : I) : (⊤ : Sb (bipro X)).head o i = ⊤ := by
  rw [← prodPi_top X, head_prodPi]

@[simp] theorem head_bot (i : I) : (⊥ : Sb (bipro X)).head o i = ⊥ := by
  rw [← prodPi_bot X, head_prodPi]

theorem head_inf_face {s : Set I} (h : IsLowerSet s) (i : I) :
    (U ⊓ face X s).head o i = U.head o i ⊓ (face X s).head o i := by
  refine le_antisymm (le_inf (head_mono _ inf_le_left i) (head_mono _ inf_le_right i)) ?_
  by_cases hi : i ∈ s
  · apply le_trans inf_le_left (Mor.push_mono _ ?_)
    refine le_inf (le_inf inf_le_left ?_) inf_le_right
    exact inf_le_right.trans (face_mono (fun _ hj => h hj hi))
  · simp [face, hi]

end Sb

namespace Length

variable {G : Type*} [AddCommMonoid G] [PartialOrder G] (ℓ : Length C G)

section
variable [Finite I] {X : I → C} (U : Sb (bipro X)) (o : LinearOrder I)

theorem sb_head_add (i : I) :
    ℓ.sb (U.head o i) + ℓ.sb (U ⊓ Sb.face X (Set.Iio i)) =
      ℓ.sb (U ⊓ Sb.face X (Set.Iic i)) := by
  convert ℓ.sb_push_add (bipro.proj X i) _ using 1
  rw [← Sb.face_compl_singleton, inf_assoc, ← Sb.face_inter]
  rw [show Set.Iic i ∩ {i}ᶜ = Set.Iio i from Set.ext (by simp [lt_iff_le_and_ne])]
  rfl

end

variable [Fintype I] {X : I → C} (U : Sb (bipro X)) (o : LinearOrder I)

theorem sum_sb_head : ∑ i, ℓ.sb (U.head o i) = ℓ.sb U := by
  suffices ∀ s : Finset I, IsLowerSet (s : Set I) →
      ∑ i ∈ s, ℓ.sb (U.head o i) = ℓ.sb (U ⊓ Sb.face X s) by
    simpa using this Finset.univ (fun _ _ _ _ => Finset.mem_univ _)
  intro s
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert i s hi ih =>
    intro h
    have e : (s : Set I) = Set.Iio i := by
      ext j
      refine ⟨hi j, fun (hj : j < i) => ?_⟩
      have := h hj.le (Finset.mem_insert_self ..)
      simpa [hj.ne] using this
    rw [Finset.sum_insert (fun h => (hi i h).false),
      ih (by rw [e]; exact fun _ _ => lt_of_le_of_lt), e, sb_head_add,
      Finset.coe_insert, e, show insert i (Set.Iio i) = Set.Iic i from
        Set.ext (by simp [le_iff_eq_or_lt])]

end Length
end OAI.NumberTheory.Langlands
