module

public import OAI.NumberTheory.Langlands.LatticeModifications.Weaver
public import OAI.NumberTheory.Langlands.Rate
public import OAI.NumberTheory.Langlands.EN.TensPi
public import OAI.NumberTheory.Langlands.EN.GeoBasic

/-!
# Stamp: families of states up to a common gate
-/

@[expose] public section
noncomputable section

set_option linter.unusedSectionVars false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open Lab EN

variable {K : LabelKit} {α : Type*}

abbrev Film (g : α → Geo K) (L : Lab K) := ∀ a, State (g a) L

def filmLoom (g : α → Geo K) : Weaver (Film g) where
  act e x a := push e (x a)
  unit _ := 0
  mul x y a := x a ⊗ₑ y a
  act_refl _ := funext fun _ => push_refl _
  act_trans _ _ _ := funext fun _ => push_trans ..
  act_prod _ _ _ _ := funext fun _ => push_prod ..
  act_assoc _ _ _ := funext fun _ => push_assoc ..
  act_swap _ _ := funext fun _ => push_swap ..
  act_unit _ := funext fun _ => push_prodUnit ..

abbrev Stamp (g : α → Geo K) := (filmLoom g).Tiles Empty

variable {L M : Lab K} {g : α → Geo K}

def mark (g : α → Geo K) (L : Lab K) (x : Film g L) : Stamp g :=
  (filmLoom g).tile Empty.elim x

lemma mark_eq {x : Film g L} {y : Film g M} :
    mark g L x = mark g M y ↔ ∃ e : Gate L M, ∀ a, push e (x a) = y a := by
  rw [mark,mark, Weaver.tile_eq_tile]
  exact ⟨fun ⟨e,_,he⟩ => ⟨e,congrFun he⟩, fun ⟨e,h⟩ => ⟨e,fun i => i.elim,funext h⟩⟩


lemma exists_mark (t : Stamp g) : ∃ L x, mark g L x = t := by
  cases t using Weaver.Tiles.ind with
  | tile L f x =>
    exact ⟨L,x,by rw [mark,Subsingleton.elim f Empty.elim]⟩

lemma mark_unit (g : α → Geo K) : mark g K.unit (fun _ => 0) = 1 := by
  apply Weaver.tile_eq_tile.mpr
  exact ⟨.refl _,fun i => i.elim,(filmLoom g).act_refl _⟩

lemma mark_tens (x : Film g L) (y : Film g M) :
    mark g (L.prod M) (fun a => x a ⊗ₑ y a) = mark g L x * mark g M y := by
  apply Weaver.tile_eq_tile.mpr
  exact ⟨.refl _,fun i => i.elim,(filmLoom g).act_refl _⟩

lemma mark_push (e : Gate L M) (x : Film g L) :
    mark g M (fun a => push e (x a)) = mark g L x :=
  (mark_eq.mpr ⟨e,fun _ => rfl⟩).symm

lemma mark_tensPi {ι : Type*} [Fintype ι] {A : ι → Lab K}
    (p : Parts L A) (x : ∀ i, Film g (A i)) :
    mark g L (fun a => tensPi p fun i => x i a) = ∏ i, mark g _ (x i) := by
  classical
  refine tensPi_induct p (fun s L f =>
    mark g L (fun a => f _ (fun i => x i a)) = ∏ i ∈ s, mark g _ (x i)) ?_ ?_ ?_
  · rw [mark_unit,Finset.prod_empty]
  · intro i s hi _ _ ih
    rw [Finset.prod_insert hi,mark_tens,ih]
  · intro _ _ _ ih
    rw [mark_push,ih]


lemma mark_repeatedPi {K' : LabelKit} (F : KitFun K' K) {ι : Type*} [Fintype ι]
    {L : Lab K'} {A : ι → Lab K'} (p : Parts L A) (x : ∀ i a, State ((g a).pull F) (A i)) :
    mark g (F L) (fun a => repeated (tensPi p fun i => x i a)) =
      ∏ i, mark g _ (fun a => repeated (x i a)) := by
  classical
  refine tensPi_induct p (fun s L f =>
    mark g (F L) (fun a => repeated (f _ (fun i => x i a))) =
      ∏ i ∈ s, mark g _ (fun a => repeated (x i a))) ?_ ?_ ?_
  · rw [Finset.prod_empty, ← mark_unit]
    exact (mark_eq.mpr ⟨F.unit,fun _ => by rw [repeated_zero,push_zero]⟩).symm
  · intro i s hi _ _ ih
    simp only [repeated_tens]
    rw [Finset.prod_insert hi,mark_push,mark_tens,ih]
  · intro _ _ _ ih
    simp only [repeated_push]
    rw [mark_push,ih]

section
variable {A : RateAtlas K} {J : Lab finiteKit} (x : ∀ a, A.Family (g a) J)

def stamp (r : PosReal) := mark g _ (fun a => repeated (x a r))

lemma stamp_add (r s : PosReal) : stamp x (r+s) = stamp x r * stamp x s := by
  unfold stamp
  rw [← mark_tens]
  symm
  refine mark_eq.mpr ⟨A.join rfl J,?_⟩
  intro a
  rw [← A.repeated_joinState,(x a).coherence]

end

variable {I J M : Type*} [CommMonoid M]

private lemma spend_fin (c : I → PosReal) (t : PosReal → M)
    (add : ∀ x y, t (x+y) = t x * t y) (s : Finset I) (b : PosReal)
    (hb : ∑ i ∈ s, (c i : ℝ) ≤ b) : (∏ i ∈ s, t (c i)) ∣ t b := by
  classical
  induction s using Finset.induction_on generalizing b with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi]
    rw [Finset.sum_insert hi] at hb
    by_cases h : (c i : ℝ) < b
    · let d : PosReal := ⟨(b:ℝ) - c i, sub_pos.mpr h⟩
      have : c i + d = b := Subtype.ext (add_sub_cancel ..)
      rw [← this, add]
      exact mul_dvd_mul_left _ (ih d (le_sub_iff_add_le'.mpr hb))
    have hs : s = ∅ := by
      by_contra hs
      have : 0 < ∑ i ∈ s, (c i : ℝ) :=
        Finset.sum_pos (fun i _ => (c i).property) (Finset.nonempty_iff_ne_empty.mpr hs)
      exact h (by linarith)
    subst s
    rw [Finset.sum_empty,add_zero] at hb
    simp [show c i = b from Subtype.ext (hb.antisymm (not_lt.mp h))]

lemma spend_across [Fintype I] [Fintype J] [DecidableEq J] (f : I → J)
    (c : I → PosReal) (b : J → PosReal)
    (t : J → PosReal → M) (add : ∀ j x y, t j (x+y) = t j x * t j y)
    (hb : ∀ j, (∑ i, if f i = j then (c i : ℝ) else 0) ≤ b j) :
    (∏ i, t (f i) (c i)) ∣ (∏ j, t j (b j)) := by
  rw [← Finset.prod_fiberwise Finset.univ f]
  apply Finset.prod_dvd_prod_of_dvd
  intro j _
  have h := spend_fin c (t j) (add j) (Finset.univ.filter fun i => f i = j) (b j)
    (by rw [Finset.sum_filter]; exact hb _)
  rw [Finset.prod_congr rfl (g:=fun i => t j (c i)) (by
    intro i hi; rw [(Finset.mem_filter.mp hi).2])]
  exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
