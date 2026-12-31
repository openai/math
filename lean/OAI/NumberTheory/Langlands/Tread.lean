module

public import OAI.NumberTheory.Langlands.Probe.StepsAPI
import OAI.NumberTheory.Langlands.PriceCuts
public import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.MassSplit

/-!
# Staircase interpolator
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe.Root

open Finset

variable {d : ℕ}

lemma climb (x : ℤ) (P : ℕ → ℤ → (Fin d → ℤ) → Prop)
    (base : ∀ t : ℤ, 0 ≤ t → t ≤ d → ∀ y, Stair (x+t) y → P 0 t y)
    (step : ∀ n k y i (a m t δ : ℤ), 0 ≤ t → t < m → 0 ≤ δ → δ ≤ 1 →
      P n k (reseat y i a) → P n (k+1) (reseat y i (a+m)) →
        P (n+1) (k+δ) (reseat y i (a-t+δ)))
    (e : Fin d → ℤ) (bits : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    P d (∑ i, e i) (stair d x + e) := by
  let goal := stair d x + e
  let cost (n : ℕ) := ∑ i : Fin d with i.val < n, e i
  suffices aux : ∀ n : ℕ, n ≤ d → ∀ t : ℤ, 0 ≤ t → t+n ≤ d →
      ∀ y : Fin d → ℤ, (∀ i, i.val < n → y i = goal i) →
        (∀ i, n ≤ i.val → x+t+n ≤ y i ∧ y i < x+t+d) →
        (∀ i j, n ≤ i.val → n ≤ j.val → y i = y j → i = j) →
        P n (cost n+t) y by
    simpa [cost] using aux d le_rfl 0 le_rfl (by omega) goal (fun _ _ => rfl)
      (fun i h => by omega) (fun i j h => by omega)
  intro n
  induction n with
  | zero =>
    intro h t ht hd y _ b inj

    have st : Stair (x+t) y :=
      ⟨fun _ _ => inj _ _ (Nat.zero_le _) (Nat.zero_le _), fun i => by simpa using b i (Nat.zero_le _)⟩
    simpa [cost] using base t ht (by omega) y st
  | succ n ih =>
    intro h t ht hd y g b inj
    let i : Fin d := ⟨n,h⟩
    have ni : i.val = n := rfl
    let a : ℤ := x+t+n
    let m : ℤ := (d : ℤ)-n
    have call (t' z : ℤ) (cases : t' = t ∧ z = a ∨ t' = t+1 ∧ z = a+m) :
        P n (cost n + t') (reseat y i z) := by
      have up (j : Fin d) (hj : n ≤ j.val) (ji : j ≠ i) : n+1 ≤ j.val := by omega
      have diff (j) (hj : n ≤ j.val) (ji : j ≠ i) : y j ≠ z := by
        have := b j (up j hj ji)
        omega
      refine ih (by omega) t' (by omega) (by omega) _ ?_ ?_ ?_
      · intro j hj
        rw [reseat_away _ _ _ (by omega),g _ (by omega)]
      · intro j hj
        by_cases e : j = i
        · rw [e,reseat_here]
          omega
        have := b j (up j hj e)
        rw [reseat_away _ _ _ e]
        omega
      · intro j k hj hk
        by_cases ej : j = i <;> by_cases ek : k = i
        · exact fun _ => ej.trans ek.symm
        · rw [ej,reseat_here,reseat_away _ _ _ ek]
          exact fun eq => (diff k hk ek eq.symm).elim

        · rw [ek,reseat_here,reseat_away _ _ _ ej]
          exact fun eq => (diff j hj ej eq).elim
        · rw [reseat_away _ _ _ ej,reseat_away _ _ _ ek]
          exact inj j k (up j hj ej) (up k hk ek)
    have cost_succ : cost (n+1) + t = cost n + t + e i := by
      have eq : ({j : Fin d | j.val < n+1} : Finset _) = insert i ({j : Fin d | j.val < n} : Finset _) := by
        ext j; simp; omega
      unfold cost; rw [eq, sum_insert (by simp [ni])]
      omega
    have spot : a-t+e i = y i := by
      rw [g i (by omega)]
      simp only [goal,Pi.add_apply,stair,ni]
      omega
    have out := step n (cost n+t) y i a m t (e i) ht (by omega) (bits i).1 (bits i).2
      (call _ _ (.inl ⟨rfl,rfl⟩)) (by rw [add_assoc]; exact call _ _ (.inr ⟨rfl,rfl⟩))
    rwa [spot,reseat_here_eq, ← cost_succ] at out

lemma descend (x : ℤ) (P : ℕ → ℤ → (Fin d → ℤ) → Prop)
    (base : ∀ t : ℤ, 0 ≤ t → t ≤ d → ∀ y, Stair (x-t) y → P 0 t y)
    (step : ∀ n k y i (a m t δ : ℤ), 0 ≤ t → t < m → 0 ≤ δ → δ ≤ 1 →
      P n k (reseat y i a) → P n (k+1) (reseat y i (a-m)) →
        P (n+1) (k+δ) (reseat y i (a+t-δ)))
    (e : Fin d → ℤ) (bits : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    P d (∑ i, e i) (stair d x - e) := by
  let top := x+d-1
  let mirror (y : Fin d → ℤ) := fun i : Fin d => top - y i.rev
  have spot (y : Fin d → ℤ) i a :
      mirror (reseat y i a) = reseat (mirror y) i.rev (top - a) := by
    funext j
    obtain rfl|n := eq_or_ne j i.rev
    · simp [mirror]
    have k : j.rev ≠ i := fun v => n (by rw [← v,Fin.rev_rev])
    simp [n,mirror,k]
  let f := e ∘ Fin.rev
  have eq : mirror (stair d 0 + f) = stair d x - e := by
    funext i
    simp [mirror,stair,f,Fin.val_rev]
    omega
  rw [← eq, ← show ∑ i, f i = ∑ i, e i from Equiv.sum_comp Fin.revPerm e]
  refine climb 0 (fun n k y => P n k (mirror y)) ?_ ?_ f (fun _ => bits _)

  · intro t ht hd y st
    refine base t ht hd _ ⟨fun _ _ h => Fin.rev_injective (st.inj (by simpa [mirror] using h)),
      fun i => ?_⟩
    have := st.bounds i.rev
    unfold mirror
    omega
  · intro n k y i a m t δ h k' b c
    rw [spot,spot,spot,← sub_sub,
      show top - (a-t+δ) = top-a+t-δ by omega]
    exact step _ _ _ _ _ _ _ _ h k' b c


end OAI.NumberTheory.Langlands.Probe.Root

open CategoryTheory Limits

namespace OAI.NumberTheory.Langlands

variable {C : TriCat.{0}} {X Y : C} {p : ℝ}

namespace Cuts

lemma high_retract (P : Cuts C) (r : Retract X Y) (h : P.High p Y) : P.High p X :=
  P.high_of_orth fun _ l f => by rw [← Category.id_comp f, ← r.retract, Category.assoc,
    P.orth h l (r.r ≫ f), comp_zero]

lemma low_retract (P : Cuts C) (r : Retract X Y) (l : P.Low p Y) : P.Low p X :=
  P.low_of_orth fun _ h f => by rw [← Category.comp_id f, ← r.retract, ← Category.assoc,
    P.orth h l (f ≫ r.i), zero_comp]

lemma ge_retract (P : Cuts C) (r : Retract X Y) (h : P.Ge p Y) : P.Ge p X :=
  fun _ a => P.high_retract r (h a)

end Cuts

namespace Probe.Copies

variable {I : Type*} [Finite I]

lemma low (h : Copies I X Y) (P : Cuts C) (l : P.Low p X) : P.Low p Y :=
  h.build_of_ext (P := P.Low p) (P.low_zero _ (isZero_zero _)) (fun t => P.low_ext t) l

lemma high (h : Copies I X Y) (P : Cuts C) (l : P.High p X) : P.High p Y :=
  h.build_of_ext (P := P.High p) (P.high_zero _ (isZero_zero _)) (fun t => P.high_ext t) l

lemma ge (h : Copies I X Y) (P : Cuts C) (l : P.Ge p X) : P.Ge p Y :=
  fun _ a => h.high P (l a)


lemma mass (h : Copies I X Y) (P : Price C) :
    P.mass Y = Nat.card I * P.mass X := by
  simpa using h.sum _ P.mass_zero P.mass_biprod P.mass_iso

lemma charge (h : Copies I X Y) (P : Price C) :
    P.Z Y = Nat.card I * P.Z X := by
  simpa using h.sum _ P.isCharge.zero (fun _ _ => P.add (C.biprod_tri ..).ext) P.Z_iso

end Probe.Copies
end OAI.NumberTheory.Langlands


namespace OAI.NumberTheory.Langlands.Probe

private def partOne {C : TriCat} {X Y : C} : Retract X (X ⊞ Y) :=
  ⟨biprod.inl,biprod.fst,by simp⟩

namespace SquareLaw

variable {a m t δ : ℤ}

section
variable {C : TriCat.{0}} {Y : ℤ → C} {p : ℝ}


lemma low (h : SquareLaw Y) (P : Cuts C)
    (ht : 0 ≤ t) (k : t < m) (b : 0 ≤ δ) (c : δ ≤ 1)
    (l : P.Low p (Y a)) (u : P.Low (p+1) (Y (a+m))) :
    P.Low (p+δ) (Y (a-t+δ)) := by
  have inner (s) (hs : 0 ≤ s) (le : s ≤ m) : P.Low (p+1) (Y (a+s)) :=
    P.low_retract partOne (P.low_ext
      (h a (a+s) (a+m-s) (a+m) (by omega) (by omega) (by omega))
      (P.low_mono l (by linarith)) u)
  by_cases le : δ ≤ t
  · exact P.low_mono (P.low_left
      (h (a-t+δ) a a (a+(t-δ)) (by omega) (by omega) (by omega))
      (P.low_ext (C.biprod_tri ..).ext l l)
      (inner (t-δ) (by omega) (by omega)) (by linarith))
      (by have : (0:ℝ) ≤ δ := by exact_mod_cast b
          linarith)
  obtain rfl : t = 0 := by omega
  obtain rfl : δ = 1 := by omega
  simpa using inner 1 (by omega) (by omega)

lemma high (h : SquareLaw Y) (P : Cuts C)
    (ht : 0 ≤ t) (k : t < m) (b : 0 ≤ δ) (c : δ ≤ 1)
    (l : P.High p (Y a)) (u : P.High (p-1) (Y (a-m))) :
    P.High (p-δ) (Y (a+t-δ)) := by
  have inner (s) (hs : 0 ≤ s) (le : s ≤ m) : P.High (p-1) (Y (a-s)) :=
    P.high_retract partOne (P.high_ext
      (h (a-m) (a-s) (a-m+s) a (by omega) (by omega) (by omega))
      u (P.high_mono l (by linarith)))
  by_cases le : δ ≤ t
  · exact P.high_mono (P.high_right
      (h (a-(t-δ)) a a (a+t-δ) (by omega) (by omega) (by omega))
      (P.high_ext (C.biprod_tri ..).ext l l)
      (inner (t-δ) (by omega) (by omega)) (by linarith))
      (by have : (0:ℝ) ≤ δ := by exact_mod_cast b
          linarith)
  obtain rfl : t = 0 := by omega
  obtain rfl : δ = 1 := by omega
  simpa using inner 1 (by omega) (by omega)

lemma mass (h : SquareLaw Y) (P : Price C)
    (ht : 0 ≤ t) (k : t < m) (b : 0 ≤ δ) (c : δ ≤ 1)
    (l : P.mass (Y a) ≤ p) (u : P.mass (Y (a+m)) ≤ p) :
    P.mass (Y (a-t+δ)) ≤ 4*p := by
  have inner (s) (hs : 0 ≤ s) (le : s ≤ m) : P.mass (Y (a+s)) ≤ p+p :=
    (P.mass_le_of_retract partOne).trans
      ((P.mass_triangle (h a (a+s) (a+m-s) (a+m) (by omega) (by omega) (by omega))).trans
        (add_le_add l u))

  by_cases le : δ ≤ t
  · refine (P.mass_triangle_left (h (a-t+δ) a a (a+(t-δ))
      (by omega) (by omega) (by omega))).trans ?_
    rw [P.mass_biprod]
    linarith [inner (t-δ) (by omega) (by omega)]
  obtain rfl : t = 0 := by omega
  obtain rfl : δ = 1 := by omega
  rw [sub_zero]
  linarith [inner 1 (by omega) (by omega), P.mass_nonneg (Y a)]

end

variable {C : TriCat} {Y : ℤ → C}

lemma zero (h : SquareLaw Y)
    (ht : 0 ≤ t) (k : t < m) (b : 0 ≤ δ) (c : δ ≤ 1)
    (l : IsZero (Y a)) (u : IsZero (Y (a+m))) :
    IsZero (Y (a-t+δ)) := by
  have inner (s) (hs : 0 ≤ s) (le : s ≤ m) : IsZero (Y (a+s)) := by
    obtain ⟨e⟩ := (h a (a+s) (a+m-s) (a+m) (by omega) (by omega) (by omega)).iso₂ l
    have z := u.of_iso e
    exact (IsZero.iff_id_eq_zero _).mpr (by
      rw [← (partOne (Y := Y (a+m-s))).retract,z.eq_of_src partOne.r 0,comp_zero])
  by_cases le : δ ≤ t
  · exact ((l.of_iso ((C.biprod_tri ..).ext.iso₂ l).some)).of_iso
      ((h (a-t+δ) a a (a+(t-δ)) (by omega) (by omega) (by omega)).iso₁
        (inner (t-δ) (by omega) (by omega))).some
  obtain rfl : t = 0 := by omega
  obtain rfl : δ = 1 := by omega
  simpa using inner 1 (by omega) (by omega)

end SquareLaw

namespace StepsLaw

open Root

variable {d : ℕ}

section

variable {C : TriCat.{0}} {Y : (Fin d → ℤ) → C} {p : ℝ}

lemma low (h : StepsLaw Y) (P : Cuts C) (x)
    (base : ∀ t : ℤ, 0 ≤ t → t ≤ d → ∀ y, Stair (x+t) y → P.Low (p+t) (Y y))
    (e : Fin d → ℤ) (bits : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    P.Low (p+∑ i, (e i : ℝ)) (Y (stair d x + e)) := by
  rw [← Int.cast_sum]
  refine climb x (fun _ k y => P.Low (p+k) (Y y)) base ?_ e bits
  intro n k y i a m t δ ht le b c l u
  rw [Int.cast_add, ← add_assoc]
  exact (h y i).low P ht le b c l
    (by simpa [add_assoc] using u)


lemma high (h : StepsLaw Y) (P : Cuts C) (x)
    (base : ∀ t : ℤ, 0 ≤ t → t ≤ d → ∀ y, Stair (x-t) y → P.High (p-t) (Y y))
    (e : Fin d → ℤ) (bits : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    P.High (p-∑ i, (e i : ℝ)) (Y (stair d x - e)) := by
  rw [← Int.cast_sum]
  refine descend x (fun _ k y => P.High (p-k) (Y y)) base ?_ e bits
  intro n k y i a m t δ ht le b c l u
  rw [Int.cast_add, ← sub_sub]
  exact (h y i).high P ht le b c l
    (by simpa [sub_sub] using u)


lemma ge (h : StepsLaw Y) (P : Cuts C) (x)
    (base : ∀ t : ℤ, 0 ≤ t → t ≤ d → ∀ y, Stair (x-t) y → P.Ge (p-t) (Y y))
    (e : Fin d → ℤ) (bits : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    P.Ge (p-∑ i, (e i : ℝ)) (Y (stair d x - e)) := by
  intro q lt
  rw [← add_sub_cancel_right q (∑ i, (e i : ℝ))]
  exact h.high P x (fun t ht k y s => base t ht k y s (by linarith)) e bits

lemma mass (h : StepsLaw Y) (P : Price C) (x)
    (base : ∀ t : ℤ, 0 ≤ t → t ≤ d → ∀ y, Stair (x+t) y → P.mass (Y y) ≤ p)
    (e : Fin d → ℤ) (bits : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    P.mass (Y (stair d x + e)) ≤ 4^d * p := by
  refine climb x (fun n _ y => P.mass (Y y) ≤ 4^n * p) (by simpa) ?_ e bits
  intro n k y i a m t δ ht le b c l u
  rw [pow_succ',mul_assoc]
  exact (h y i).mass P ht le b c l u

end

lemma zero {C : TriCat} {Y : (Fin d → ℤ) → C} (h : StepsLaw Y) (x)
    (base : ∀ t : ℤ, 0 ≤ t → t ≤ d → ∀ y, Stair (x+t) y → IsZero (Y y))
    (e : Fin d → ℤ) (bits : ∀ i, 0 ≤ e i ∧ e i ≤ 1) :
    IsZero (Y (stair d x + e)) :=
  climb x (fun _ _ y => IsZero (Y y)) base (fun _ _ y i _ _ _ _ => (h y i).zero) e bits

end StepsLaw

namespace Root

open DG

variable {d : ℕ} {j k : ℤ} {y : Fin d → ℤ}

lemma Stair.hit (v : Stair j y) (a : j ≤ k) (b : k < j+d) : ∃ i, y i = k := by
  let z (u : ℤ) (h : j ≤ u ∧ u < j+d) : Fin d := ⟨(u-j).toNat,by omega⟩
  have inj (u w hu hw) : z u hu = z w hw → u = w := by
    intro e
    have c : (u-j).toNat = (w-j).toNat := congrArg Fin.val e
    omega
  obtain ⟨i,e⟩ := Finite.surjective_of_injective (f := fun i => z (y i) (v.bounds i))
    (fun i l h => v.inj (inj _ _ (v.bounds _) (v.bounds _) h)) (z k ⟨a,b⟩)
  exact ⟨i,inj _ _ (v.bounds _) ⟨a,b⟩ e⟩

universe u

variable {T : DGCat.{u}} [Stable T] [OrchidAPI.{u}] [RectangleAPI.{u}]

lemma Stair.detect (X : (cat ℤ (dims d) T).Obj)
    (z : ∀ j y, Stair j y → IsZero (cell X y)) : IsZero X := by
  apply box_detects (stair d 0)
  intro x hx
  obtain ⟨e,rfl⟩ : ∃ e, x = stair d 0 + e := ⟨_,(add_sub_cancel (stair d 0) x).symm⟩
  exact (RectangleAPI.law X).zero 0 (fun _ _ _ => z _) e
    (fun i => by simpa [dims] using hx i)


lemma petal_gap {X : (cat ℤ (dims d) T).Obj} {x A} {η : A ⟶ cell X x}
    (o : Orchid η) (i : Fin d) (gap : y i = x i - 1) : IsZero (cell X y) := by
  suffices aux : ∀ s : Finset (Fin d), i ∉ s → ∀ w, w i = x i - 1 →
      (∀ k ∉ s, x k ≤ w k + 1) → IsZero (cell X w) from
    aux (Finset.univ.erase i) (by simp) y gap (by simp [gap])
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro _ w g b
    exact o.zero (fun k => by simpa [dims] using b k (by simp))
      (fun h => by have : x i ≤ w i := h i; omega)
  | @insert j s _ ih =>
    intro n w g b
    simp only [Finset.mem_insert,not_or] at n
    have z (t : ℤ) (le : x j ≤ t) : IsZero (cell X (reseat w j t)) := by
      refine ih n.2 _ (by rwa [reseat_away _ _ _ n.1]) ?_
      intro k hk
      obtain rfl | kj := eq_or_ne k j
      · rw [reseat_here]; omega
      · rw [reseat_away _ _ _ kj]
        exact b k (by simp [kj,hk])
    let t := max (w j) (x j)
    have h := RectangleAPI.law X w j (w j) t t (t+t-w j)
      (by omega) (by omega) (by omega)

    obtain ⟨e⟩ := h.iso₁ (z _ (by omega))
    rw [← reseat_here_eq w j]
    have s := z t (by omega)
    exact (s.of_iso ((T.triCat.biprod_tri _ _).ext.iso₂ s).some).of_iso e

lemma stair_gap {X : (cat ℤ (dims d) T).Obj} {A} {η : A ⟶ cell X (diagonal d k)}
    (o : Orchid η) (v : Stair j y) (a : j < k) (b : k ≤ j+d) : IsZero (cell X y) :=
  (v.hit (k := k-1) (by omega) (by omega)).elim (fun i => petal_gap o i)

end Root
end OAI.NumberTheory.Langlands.Probe
