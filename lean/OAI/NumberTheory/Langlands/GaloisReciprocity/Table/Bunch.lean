module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Zoom

/-!
# Finite lattice terms
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table
variable {I L W : Type} [Finite I]

section
variable [Lattice L] [BoundedOrder L] {x y : I → L}

def pile (x : I → L) : L :=
  letI := Fintype.ofFinite I
  Finset.univ.sup x

def knot (x : I → L) : L :=
  letI := Fintype.ofFinite I
  Finset.univ.inf x

lemma pile_le {a} : pile x ≤ a ↔ ∀ i, x i ≤ a := by simp [pile, Finset.sup_le_iff]

lemma le_knot {a} : a ≤ knot x ↔ ∀ i, a ≤ x i := by simp [knot, Finset.le_inf_iff]

lemma le_pile (x : I → L) (i) : x i ≤ pile x := pile_le.mp le_rfl i

lemma knot_le (x : I → L) (i) : knot x ≤ x i := le_knot.mp le_rfl i

lemma pile_mono (h : ∀ i, x i ≤ y i) : pile x ≤ pile y :=
  pile_le.mpr fun i => (h i).trans (le_pile ..)

lemma knot_mono (h : ∀ i, x i ≤ y i) : knot x ≤ knot y :=
  le_knot.mpr fun i => (knot_le _ i).trans (h i)

lemma pile_ind {P : L → Prop} (b : P ⊥) (s : ∀ a c, P a → P c → P (a ⊔ c)) (h : ∀ i, P (x i)) :
    P (pile x) :=
  Finset.sup_induction b (fun _ a _ => s _ _ a) (fun i _ => h i)

lemma knot_ind {P : L → Prop} (b : P ⊤) (s : ∀ a c, P a → P c → P (a ⊓ c)) (h : ∀ i, P (x i)) :
    P (knot x) :=
  Finset.inf_induction b (fun _ a _ => s _ _ a) (fun i _ => h i)

lemma pile_one (x : I → L) (i) :
    pile x = x i ⊔ pile (fun j : {j // j ≠ i} => x j) := by
  refine le_antisymm (pile_le.mpr fun j => ?_) (sup_le (le_pile ..)
    (pile_le.mpr fun _ => le_pile ..))
  by_cases e : j = i
  · rw [e]; exact le_sup_left
  · exact le_sup_of_le_right (le_pile (fun j : {j // j ≠ i} => x j) ⟨_,e⟩)

variable [Lattice W] [BoundedOrder W]

lemma map_pile (f : BoundedLatticeHom L W) (x : I → L) :
    f (pile x) = pile (fun i => f (x i)) := map_finset_sup ..

lemma map_knot (f : BoundedLatticeHom L W) (x : I → L) :
    f (knot x) = knot (fun i => f (x i)) := map_finset_inf ..

end

lemma pile_eq [CompleteLattice L] (x : I → L) : pile x = ⨆ i, x i :=
  eq_of_forall_ge_iff fun _ => pile_le.trans iSup_le_iff.symm

lemma knot_eq [CompleteLattice L] (x : I → L) : knot x = ⨅ i, x i :=
  eq_of_forall_le_iff fun _ => le_knot.trans le_iInf_iff.symm

namespace Zoom

variable (z : Zoom) {L : ℕ → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]

lemma see_join (x : ∀ i, I → L i) :
    z.see (fun i => ⨆ j, x i j) = pile (fun j => z.see (fun i => x i j)) := by
  refine Eq.trans ?_ (map_pile z.seeHom (fun j i => x i j))
  rw [seeHom_apply,pile_eq]
  exact congrArg z.see (funext fun _ => by rw [iSup_apply])

lemma see_meet (x : ∀ i, I → L i) :
    z.see (fun i => ⨅ j, x i j) = knot (fun j => z.see (fun i => x i j)) := by
  refine Eq.trans ?_ (map_knot z.seeHom (fun j i => x i j))
  rw [seeHom_apply,knot_eq]
  exact congrArg z.see (funext fun _ => by rw [iInf_apply])

end Zoom

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
