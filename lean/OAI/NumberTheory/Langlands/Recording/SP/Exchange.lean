module

public import OAI.NumberTheory.Langlands.Recording.SP.Edge
import OAI.NumberTheory.Langlands.Recording.WireCost
import OAI.NumberTheory.Langlands.BiproConcrete

/-!
# Swap a selected subset of edges
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

namespace Recording

open Equiv bipro
open scoped Ac

namespace SP
open scoped BigOperators
universe u

open Finset

variable {I : Type} [Fintype I] [DecidableEq I] {S : Type} [Fintype S] (p : S → Perm I) (U : Finset I)

def switchFn : I ⊕ I → I ⊕ I
  | x@(.inl i) => if i ∈ U then .inr i else x
  | x@(.inr i) => if i ∈ U then .inl i else x

def switch : Perm (I ⊕ I) :=
  Function.Involutive.toPerm _ (show Function.Involutive (switchFn U) by
    rintro (i|i) <;> by_cases h : i ∈ U <;> simp [switchFn,h])

def pad (s : S) : Perm (I ⊕ I) := Equiv.sumCongr (Equiv.refl _) (p s)

def exchange (s : S) : Perm (I ⊕ I) := pad p s * switch U * (pad p s)⁻¹

section

omit [Fintype I] [Fintype S]

theorem ex_left (s : S) (i : I) :
    exchange p U s (.inl i) = if i ∈ U then .inr (p s i) else .inl i := by
  change pad p s (switchFn U (.inl i)) = _
  rw [switchFn]
  split <;> rfl

theorem ex_right (s : S) (i : I) :
    exchange p U s (.inr (p s i)) = if i ∈ U then .inl i else .inr (p s i) := by
  change pad p s (switchFn U (.inr ((p s).symm (p s i)))) = _
  rw [Equiv.symm_apply_apply,switchFn]
  split <;> rfl

theorem invol_exchange (s : S) : Function.Involutive (exchange p U s) := by
  rintro (i|j)
  · by_cases h : i ∈ U <;> simp [ex_left, h,ex_right]
  · obtain ⟨i,rfl⟩ := (p s).surjective j
    by_cases h : i ∈ U <;> simp [ex_right,h,ex_left]

end

variable {C : Ac.{u}} [Abel C] [Measured C] [LengthComplete C]
  {X : S → C} {F : Score (Sb (bipro X))}

theorem cost_exchange (hf : F.L2) :
    bitCost F (exchange p U) ≤ 2 * bitCost F p := by
  have e := bitCost_sub F p (pad p) (Equiv.refl _) (fun _ _ => rfl)
  apply (bitCost_mul F hf (fun s => pad p s * switch U) (fun s => (pad p s)⁻¹)).trans
  apply (add_le_add_left (bitCost_mul F hf _ _) _).trans
  rw [bitCost_const,bitCost_inv,e]
  linarith

variable {L : ℝ} (hl : 0 ≤ L)
    (he : ∀ i ∈ U, ∀ j t, (event X p i j).Sends (F.ge (t+L)) (F.ge t))

section

include he

omit [Fintype I] in
private theorem offdiag (t : ℝ) {x} (hx : x ∈ F.ge (t+L)) (a d : I ⊕ I) (n : d ≠ a) :
    event X (exchange p U) a d x ∈ F.ge t := by
  have zero a d (h : ∀ s, exchange p U s a ≠ d) : event X (exchange p U) a d x ∈ F.ge t := by
    have : event X (exchange p U) a d x = 0 :=
      el_ext fun s => by rw [proj_event,ite_eq_right (h s),Mor.map_zero]
    rw [this]
    exact Sb.zero_mem _
  have key i j : event X (exchange p U) (.inl i) (.inr j) x ∈ F.ge t := by
    by_cases h : i ∈ U
    · have : event X (exchange p U) (.inl i) (.inr j) x = event X p i j x :=
        el_ext fun _ => by simp [proj_event, ex_left,h]
      rw [this]
      exact he i h j t hx
    · exact zero _ _ (fun _ => by simp [ex_left,h])
  rcases a with i|j <;> rcases d with r|k
  · apply zero; intro; rw [ex_left]; split
    · simp
    · exact Ne.symm n
  · apply key
  · have : event X (exchange p U) (.inr j) (.inl r) x =
        event X (exchange p U) (.inl r) (.inr j) x :=
      el_ext fun s => by
        rw [proj_event,proj_event]
        exact if_congr ((invol_exchange p U s).eq_iff.trans eq_comm) rfl rfl
    rw [this]; apply key
  · apply zero; intro s
    obtain ⟨i,rfl⟩ := (p s).surjective j
    rw [ex_right]
    split
    · simp
    · exact Ne.symm n

include hl

theorem loss_exchange : EventLoss F (exchange p U) L := by
  intro a d t x hx
  by_cases hd : d=a
  swap
  · exact offdiag p U he t hx a d hd
  subst d
  let f d := event X (exchange p U) a d x
  have e : (∑ d, f d) = x :=
    el_ext fun _ => by rw [Mor.map_sum]; simp [f,proj_event]
  have e' : f a = x - ∑ d ∈ univ.erase a, f d :=
    eq_sub_of_add_eq ((add_sum_erase _ _ (mem_univ _)).trans e)
  change f a ∈ _
  rw [e']
  exact (F.ge t).sub_mem (F.ge_antitone (le_add_of_nonneg_right hl) hx)
    ((F.ge t).sum_mem fun d hd => offdiag p U he t hx a d (mem_erase.mp hd).1)

end

omit [Fintype S] in
private theorem count_exchange (s t : S) :
    count p U s t ≤ count (exchange p U) univ s t := by
  rw [count,count,Nat.cast_le]
  refine card_le_card_of_injOn Sum.inl (fun i hi => ?_) Sum.inl_injective.injOn
  obtain ⟨hu,n⟩ := mem_filter.mp hi
  exact mem_filter.mpr ⟨mem_univ _,by simp [ex_left,hu,n]⟩

theorem width_exchange [Nonempty I] {ε δ} (T : Transfer.{u} ε δ)
    (hf : F.InRange (-1) 1) (h : ε ≤ F.raWidth (edge p U)) :
    δ ≤ F.raWidth (edge (exchange p U) univ) := by
  refine T hf _ _ (fun _ => (edge_row ..).le) (fun s t => ?_) h
  rw [edge_vario,edge_vario,Fintype.card_sum,Nat.cast_add]
  have : 0 < (Fintype.card I : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [← two_mul]
  field_simp
  have nn : 0 ≤ count p U s t := by unfold count; positivity
  linarith only [nn,count_exchange p U s t]

end OAI.NumberTheory.Langlands.Recording.SP
