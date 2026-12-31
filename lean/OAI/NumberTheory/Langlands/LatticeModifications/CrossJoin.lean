module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrossTrack

/-!
# Substituting into a cross product
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


open scoped Ac
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LocalCore (C i)]
  {v : Viewport U} {X Y Z : Aerial C}

variable {H : ℝ}

private lemma train {ι : Type*} (A : Finset ι) (v : Viewport U) (f : ι → X.Pic v) {a a₀}
    (h : a ≤ a₀ ⊔ A.sup f)
    (P : X.Pic v → Prop)
    (first : X.Film v H a₀ ∧ P a₀)
    (all : ∀ i ∈ A, X.Film v H (f i) ∧ P (f i))
    (sup : ∀ b c, X.Film v H b → P b → X.Film v H c → P c → P (b ⊔ c))
    (sub : ∀ b, X.Film v H b → P b → a ≤ b → P a) :
    P a := by
  suffices X.Film v H (a₀ ⊔ A.sup f) ∧ P (a₀ ⊔ A.sup f) from sub _ this.1 this.2 h
  clear h
  classical
  induction A using Finset.induction_on with
  | empty => simpa using first
  | insert i A _ ih =>
    obtain ⟨u, s⟩ := all i (Finset.mem_insert_self ..)
    obtain ⟨w, t⟩ := ih (fun j hj => all j (Finset.mem_insert_of_mem hj))
    rw [Finset.sup_insert, sup_left_comm]
    exact ⟨u.sup w, sup _ _ u s w t⟩

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  (e : Aerial.Pairing X Y Z)

variable {ι : Type*} {A : Finset ι} {a : X.Pic v} {b : Y.Pic v} {z : Z.Pic v}

lemma Aerial.Pairing.carry_left (fb : Y.Film v H b) {a₀} {f : ι → X.Pic v}
    (h : a ≤ a₀ ⊔ A.sup f)
    (first : X.Film v H a₀) (lead : e.cross v H a₀ b ≤ z)
    (all : ∀ i ∈ A, X.Film v H (f i) ∧ e.cross v H (f i) b ≤ z) :
    e.cross v H a b ≤ z := by
  refine train A v f h (fun c => e.cross v H c b ≤ z) ⟨first, lead⟩ all ?_ ?_
  · intro c d fc hc fd hd
    rw [e.sup_left fc fd fb]
    exact sup_le hc hd
  · exact fun _ fc hc le => (e.mono fc fb le le_rfl).trans hc

lemma Aerial.Pairing.carry_right (fa : X.Film v H a) {b₀} {f : ι → Y.Pic v}
    (h : b ≤ b₀ ⊔ A.sup f)
    (first : Y.Film v H b₀) (lead : e.cross v H a b₀ ≤ z)
    (all : ∀ i ∈ A, Y.Film v H (f i) ∧ e.cross v H a (f i) ≤ z) :
    e.cross v H a b ≤ z := by
  refine train A v f h (fun c => e.cross v H a c ≤ z) ⟨first, lead⟩ all ?_ ?_
  · intro c d fc hc fd hd
    rw [e.sup_right fa fc fd]
    exact sup_le hc hd
  · exact fun _ fc hc le => (e.mono fa fc le_rfl le).trans hc

end OAI.NumberTheory.Langlands.LatticeModifications
