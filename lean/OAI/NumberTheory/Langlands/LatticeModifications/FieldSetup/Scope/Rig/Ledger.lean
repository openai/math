module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Tap
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig.Haze

/-!
# Generic digit fitting
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig

open Gale _root_.OAI.NumberTheory.Langlands.Witt
open Classical

variable {p : Nat.Primes} {κ : Type}

abbrev pitch (p : Nat.Primes) : WI p →+* Ball p := WittVector.constantCoeff

lemma pitch_keycap (p : Nat.Primes) (x) : pitch p (keycap p x) = x := by
  change (WittVector.teichmuller p.val x).coeff 0 = _
  simp

lemma keycap_depth (x : Ball p) (d : ℝ) :
    keycap p x ∈ iDep p d ↔ ‖x‖ ≤ Real.exp (-d) := by
  rw [iDep,Tags.mem_integralDepth_iff_mer,keycap,WB.of_teichmuller,WB.norm_teich]; rfl

abbrev hue (x : WI p) : K p := pitch p x

def Offers (m : ℝ) (P : WI p → Prop) : Prop :=
  ∃ q : Finset (K p), m + 1 ≤ q.card ∧ (∀ a ∈ q, ∃ x, P x ∧ hue x = a) ∧
    ∀ a ∈ q, ∀ b ∈ q, a ≠ b → dist a b = 1

lemma Offers.mk {I : Type} {m : ℝ} {P : WI p → Prop} (f : I → WI p) (s : Finset I)
    (hc : m + 1 ≤ s.card)
    (hp : ∀ i ∈ s, P (f i))
    (hs : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → dist (hue (f i)) (hue (f j)) = 1) :
    Offers m P := by
  refine ⟨s.image (hue ∘ f),?_,?_,?_⟩
  · rw [Finset.card_image_of_injOn]
    · exact hc
    intro i hi j hj e
    by_contra h
    have := hs i hi j hj h
    rw [show hue (f i) = _ from e,Function.comp_apply,dist_self] at this
    norm_num at this
  · intro _ ha
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    exact ⟨_,hp i hi,rfl⟩
  · intro _ ha _ hb h
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hb
    exact hs i hi j hj (fun e => h (by rw [e]))

lemma Offers.prune {m : ℝ} {P : WI p → Prop} (h : Offers m P) (hm : 0 < m)
    (t : Ball p) :
    ∃ q : Finset (K p), Separated q t ∧ m ≤ q.card ∧
      ∀ a ∈ q, ∃ x, P x ∧ hue x = a := by
  obtain ⟨s,hc,hx,hs⟩ := h
  have ht : ‖(t : K p)‖ ≤ 1 := t.2
  have hb (a) (ha : a ∈ s) : ‖a‖ ≤ 1 := by
    obtain ⟨x,_,rfl⟩ := hx a ha
    exact (pitch p x).2
  have hd (a) (ha : a ∈ s) : dist (t : K p) a ≤ 1 := by
    rw [dist_eq_norm,sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le ht (by rw [norm_neg]; exact hb a ha))
  obtain ⟨q,hq,hc',he⟩ : ∃ q ⊆ s, s.card ≤ q.card + 1 ∧ ∀ a ∈ q, dist (t : K p) a = 1 := by
    by_cases e : ∀ a ∈ s, dist (t : K p) a = 1
    · exact ⟨s,subset_rfl,Nat.le_succ _,e⟩
    · push Not at e
      obtain ⟨a,ha,ne⟩ := e
      refine ⟨s.erase a,Finset.erase_subset ..,by rw [Finset.card_erase_of_mem ha]; omega,?_⟩
      intro b h
      obtain ⟨hne,hb⟩ := Finset.mem_erase.mp h
      refine (hd b hb).antisymm ?_
      have tri := IsUltrametricDist.dist_triangle_max a (t : K p) b
      rw [hs a ha b hb hne.symm,dist_comm a] at tri
      exact (le_max_iff.mp tri).resolve_left (not_le.mpr ((hd a ha).lt_of_ne ne))
  have hq' : m ≤ q.card := by
    have : (s.card : ℝ) ≤ q.card+1 := by exact_mod_cast hc'
    linarith
  refine ⟨q,⟨?_,fun a ha => hb a (hq ha),?_,ht,?_⟩,hq', fun a ha => hx a (hq ha)⟩
  · exact Finset.card_pos.mp (by exact_mod_cast hm.trans_le hq')
  · exact fun ha hb => hs _ (hq ha) _ (hq hb)
  · intro a ha; rw [← dist_eq_norm]; exact he a ha

private lemma peel (x : WI p) :
    ∃ y, x - keycap p (pitch p x) = (p.val : WI p) * y := by
  change (p.val : WI p) ∣ x - WittVector.teichmuller p.val (x.coeff 0)
  simpa [WittVector.digit_zero_eq] using WittVector.dvd_sub_sum x 1

private lemma sharpen {x a y v : WI p} {r : ℕ} {d : ℝ}
    (h : x - a - (p.val : WI p)^r * y ∈ iDep p d)
    {b : Ball p} (hb : ‖(b : K p) - hue v‖ ≤ Real.exp (-d)) :
    x + (p.val : WI p)^r * (keycap p b - keycap p (pitch p y)) -
      (a + (p.val : WI p)^r * v) ∈ dust p d (r+1) := by
  let z := y + (keycap p b - keycap p (pitch p y)) - v
  have c : keycap p (pitch p z) ∈ iDep p d := by
    rw [keycap_depth]
    dsimp [z]
    rw [map_sub,map_add,map_sub,pitch_keycap,pitch_keycap,add_sub_cancel]
    exact hb
  obtain ⟨w,e⟩ := peel z
  rw [mem_dust]
  refine ⟨w,?_⟩
  rw [pow_succ,mul_assoc,← e]
  convert add_mem h ((iDep p d).mul_mem_left ((p.val : WI p)^r) c) using 1
  dsimp [z]
  ring

def bump (a : κ → WI p) (k : κ) (r : ℕ) (v : WI p) (j : κ) :=
  a j + if j = k then (p.val : WI p)^r * v else 0

structure Ledger (m : ℝ) (B : ℕ) (book : ℕ → Set (κ → WI p)) : Prop where
  pos : 0 < m
  begin : (book 0).Nonempty
  ink (n) (a) (ha : a ∈ book n) (k) (r) (hr : r < B) :
    Offers m (fun v => bump a k r v ∈ book (n+1))

def Writable (m d : ℝ) (B : ℕ) (P : ℕ → (κ → WI p) → Prop) : Prop :=
  ∀ n < B * Nat.card κ, ∀ x, P n x →
    ∀ (t : Tap p κ) (q : Finset (K p)), Separated q t.base → m ≤ q.card →
      ∃ b : Ball p, (∃ a ∈ q, ‖(b : K p) - a‖ ≤ Real.exp (-d)) ∧
        P (n+1) (t.play x b)

namespace Ledger

variable {m d : ℝ} {B : ℕ} {book : ℕ → Set (κ → WI p)}
    {P : ℕ → (κ → WI p) → Prop}

private lemma progress [Fintype κ]
    (l : Ledger m B book) (w : Writable m d B P) (init : ∃ x, P 0 x)
    {n} (le : n ≤ B * Nat.card κ) :
    ∃ a ∈ book n, ∃ x, P n x ∧ ∃ r : κ → ℕ,
      (∀ k, r k ≤ B) ∧ (∑ k, r k) = n ∧ ∀ k, x k - a k ∈ dust p d (r k) := by
  induction n with
  | zero =>
    obtain ⟨a,ha⟩ := l.begin
    obtain ⟨x,hx⟩ := init
    refine ⟨a,ha,x,hx,fun _ => 0,by simp,by simp, fun k => mem_dust.mpr ?_⟩
    exact ⟨x k - a k,by rw [pow_zero,one_mul,sub_self]; exact zero_mem _⟩
  | succ n ih =>
    obtain ⟨a,ha,x,hx,r,hr,e,h⟩ := ih (by omega)
    obtain ⟨k,hk⟩ : ∃ k, r k < B := by
      by_contra! f
      have := Finset.sum_le_sum (s := Finset.univ) (fun k _ => f k)
      rw [e, Finset.sum_const, Finset.card_univ,smul_eq_mul,
        ← Nat.card_eq_fintype_card,mul_comm] at this
      omega
    obtain ⟨y,hy⟩ := mem_dust.mp (h k)
    let t : Tap p κ := ⟨k,r k,pitch p y⟩
    obtain ⟨q,hq,hc,get⟩ := (l.ink n a ha k (r k) hk).prune l.pos t.base
    obtain ⟨b,⟨s,hs,hb⟩,hx'⟩ := w n le x hx t q hq hc
    obtain ⟨v,hv,rfl⟩ := get s hs
    refine ⟨_,hv,_,hx',fun j => r j + if j = k then 1 else 0,?_,?_,?_⟩
    · intro j; dsimp only; split
      · next h => subst j; exact hk
      · simpa using hr j
    · simp [Finset.sum_add_distrib,e]
    · intro j; dsimp only
      rw [bump]
      split
      · next h =>
        subst j
        rw [show t.play x b k = _ from t.play_key x b]
        exact sharpen hy hb
      · next hne =>
        rw [t.play_away x b hne,add_zero,add_zero]
        exact h j

theorem fit [Finite κ]
    (l : Ledger m B book) (w : Writable m d B P) (init : ∃ x, P 0 x) :
    ∃ a ∈ book (B * Nat.card κ), ∃ x, P (B * Nat.card κ) x ∧
      ∀ k, x k - a k ∈ dust p d B := by
  let := Fintype.ofFinite κ
  obtain ⟨a,ha,x,hx,r,hr,e,h⟩ := l.progress w init le_rfl
  refine ⟨a,ha,x,hx,fun k => ?_⟩
  suffices r k = B from this ▸ h k
  by_contra ne
  have := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => hr i)
    ⟨k,Finset.mem_univ _,(hr k).lt_of_ne ne⟩
  rw [e,Finset.sum_const, Finset.card_univ,smul_eq_mul,Nat.card_eq_fintype_card,mul_comm] at this
  exact (lt_irrefl _ this)

end Ledger

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Rig
