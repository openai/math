module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Ledger
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Size

/-!
# Ledger source: a finite menu
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open ArithmeticGeometry.Langlands

open Gale _root_.OAI.NumberTheory.Langlands.Witt
open Classical

variable {p : Nat.Primes}

lemma ball_sep {I : Type} [Field I] (f : I →+* Ball p) {x y : I} (ne : x ≠ y) :
    dist (f x) (f y) = 1 := by
  rw [dist_eq_norm,← map_sub]
  refine le_antisymm (f (x-y)).2 ?_
  have h := norm_mul_le (f (x-y)) (f ((x-y)⁻¹))
  rw [← map_mul,mul_inv_cancel₀ (sub_ne_zero.mpr ne),map_one,norm_one] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) (f _).2)


lemma Offers.palette (p : Nat.Primes) (m : ℝ) :
    ∃ s : Set (WI p), s.Finite ∧ Offers m (· ∈ s) := by
  obtain ⟨n,hn⟩ := exists_nat_gt (m+1)
  obtain ⟨u,hu⟩ := Infinite.exists_subset_card_eq (KR p) n
  let f := fun i => keycap p (CpUnram.resLift p i)
  refine ⟨f '' u,u.finite_toSet.image _, Offers.mk f u ?_ ?_ ?_⟩
  · rw [hu]; exact hn.le
  · exact fun i hi => ⟨i,hi,rfl⟩
  · intro i _ j _ ne
    change dist (pitch p (keycap ..)) (pitch p (keycap ..)) = 1
    rw [pitch_keycap,pitch_keycap]
    exact ball_sep _ ne

lemma Offers.mono {m} {P Q : WI p → Prop} (h : Offers m P) (f : ∀ x, P x → Q x) :
    Offers m Q := by
  obtain ⟨s,hc,g,e⟩ := h
  refine ⟨s,hc,fun i hi => ?_,e⟩
  obtain ⟨x,hx,he⟩ := g i hi
  exact ⟨x,f x hx,he⟩

lemma finite_book (p : Nat.Primes) (κ : Type) [Finite κ] {m : ℝ} (hm : 0 < m) (B : ℕ) :
    ∃ book : ℕ → Set (κ → WI p), Ledger m B book ∧ ∀ n, (book n).Finite := by
  obtain ⟨s,hs,h⟩ := Offers.palette p m
  let next (d : Set (κ → WI p)) :=
    (fun (a,k,r,v) => bump a k r v) '' (d ×ˢ Set.univ ×ˢ Set.Iio B ×ˢ s)
  let book := Nat.rec (motive:=fun _ => Set (κ → WI p)) {0} (fun _ => next)
  refine ⟨book, ⟨hm,⟨0,rfl⟩,?_⟩,?_⟩
  · intro n a ha k r hr
    exact h.mono (fun v hv => ⟨(a,k,r,v),⟨ha,Set.mem_univ _,hr,hv⟩,rfl⟩)
  · intro n
    induction n with
    | zero => exact Set.finite_singleton _
    | succ _ ih =>
      exact (ih.prod (Set.finite_univ.prod ((Set.finite_Iio _).prod hs))).image _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
