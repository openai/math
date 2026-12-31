module

public import OAI.NumberTheory.Langlands.AFBasic
public import OAI.NumberTheory.Langlands.Length.LengthBipro
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Finite intersections in deals and registers
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac

variable {C : Ac} [Abel C] {V V' : C} {I : Type} [Finite I]

/-- Intersection of a finite family. -/
def meet (f : I → Sb V) : Sb V :=
  letI := Fintype.ofFinite I
  Finset.univ.inf f

theorem le_meet {s : Sb V} {f : I → Sb V} : s ≤ meet f ↔ ∀ i, s ≤ f i := by
  let := Fintype.ofFinite I
  simp [meet]

theorem meet_le (f : I → Sb V) (i : I) : meet f ≤ f i := le_meet.mp le_rfl _

theorem meet_mono {f g : I → Sb V} (h : ∀ i, f i ≤ g i) : meet f ≤ meet g :=
  le_meet.mpr fun i => (meet_le f i).trans (h i)

theorem meet_inf (f g : I → Sb V) : meet (fun i => f i ⊓ g i) = meet f ⊓ meet g := by
  exact eq_of_forall_le_iff (fun _ => by simp [le_meet, forall_and])

theorem meet_top : meet (fun _ : I => (⊤ : Sb V)) = ⊤ :=
  top_unique (le_meet.mpr fun _ => le_rfl)

theorem pull_meet (f : I → Sb V) (p : Mor V' V) :
    p.pull (meet f) = meet (fun i => p.pull (f i)) := by
  exact eq_of_forall_le_iff (fun _ => by simp [le_meet, ← Mor.push_le_iff])

/-- Prove a property stable under intersections. -/
theorem meet_induction (f : I → Sb V) (p : Sb V → Prop) (ht : p ⊤)
    (hi : ∀ u v, p u → p v → p (u ⊓ v)) (hf : ∀ i, p (f i)) : p (meet f) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, p (s.inf f) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => exact ht
  | @insert i s _ ih =>
    rw [Finset.inf_insert]
    exact hi _ _ (hf i) ih

theorem mem_meet (f : I → Sb V) (x : El V) :
    x ∈ meet f ↔ ∀ i, x ∈ f i :=
  ⟨fun h i => meet_le f i h, fun h => meet_induction f
    (x ∈ ·) (by simp) (fun _ _ => And.intro) h⟩

theorem sub_meet {D : Ac} [Abel D] {F : AF C D} (h : F.Exact) (f : I → Sb V) :
    F.sub (meet f) = meet (fun i => F.sub (f i)) := by
  classical
  let := Fintype.ofFinite I
  suffices ∀ s : Finset I, F.sub (s.inf f) = s.inf (fun i => F.sub (f i)) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s _ ih => rw [Finset.inf_insert, Finset.inf_insert, h.sub_inf, ih]

variable {X : I → C}

/-- Kernel of an arrow to a custom sum. -/
theorem biproKer (x : BiproData X) (f : Mor V x.obj) :
    f.ker = meet (fun i => (f ≫ₐ x.proj i).ker) := by
  apply eq_of_forall_le_iff
  intro U
  rw [le_meet, ← U.range_incl, Mor.range_le_ker_iff]
  simp only [Mor.range_le_ker_iff, ← Mor.seq_assoc]
  constructor
  · intro h i; rw [h, Mor.zero_seq]
  · intro h; exact x.ext_in fun i => by rw [h, Mor.zero_seq]

variable [Measured C]

theorem biproLen (x : BiproData X) :
    len C x.obj = ∑ᶠ i, len C (X i) := by
  let := Fintype.ofFinite I
  rw [(len C).iso x.iso, (len C).apply_bipro, finsum_eq_sum_of_fintype]

theorem biproCodim (x : BiproData X) (U : ∀ i, Sb (X i)) :
    len C (meet fun i => (x.proj i).pull (U i)).quot = ∑ᶠ i, len C (U i).quot := by
  let := Fintype.ofFinite I
  let V := meet fun i => (x.proj i).pull (U i)
  have e : V = x.iso.hom.pull (Sb.prodPi U) := by
    ext t
    simp only [V, mem_meet, Mor.mem_pull, Sb.mem_prodPi, ← Mor.seq_apply, x.iso_hom_proj]
  have s : (len C).sb V = ∑ i, (len C).sb (U i) := by
    rw [e, (len C).sb_pull]
    simp [x.iso.hom_epic.range, x.iso.hom_monic.ker, (len C).sb_prodPi]
  change len C V.quot = _
  apply add_left_cancel (a := (len C).sb V)
  rw [(len C).sb_add_quot, biproLen, s]
  simp_rw [finsum_eq_sum_of_fintype, ← Finset.sum_add_distrib, (len C).sb_add_quot]

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
