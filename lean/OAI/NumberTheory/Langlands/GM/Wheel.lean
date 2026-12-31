module

public import OAI.NumberTheory.Langlands.GM.Steady

/-!
# Representatives of orbits and torus adjustment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


private lemma transversal {K : Type} (T : K → K) : ∃ r : K → K,
    (∀ x, r (T x) = r x) ∧
    ∀ P : K → Prop, (∀ x, P (T x) ↔ P x) → ∀ x, (P (r x) ↔ P x) := by
  let f (x : K) : Set (K → Prop) := {P | (∀ y, P (T y) ↔ P y) ∧ P x}
  have e (x) : f (T x) = f x := by
    ext P
    exact and_congr_right fun h => h x
  choose g hg using fun y : Set.range f => y.prop
  let q := Set.rangeFactorization f
  refine ⟨fun x => g (q x), fun x => congrArg g (Subtype.ext (e x)), fun P h x => ?_⟩
  have : P ∈ f (g (q x)) ↔ P ∈ f x := by rw [hg]; rfl
  simpa [f,h] using this

structure Wheel (θ : Whirl G) (l : List (Key G)) : Prop where
  nodup : l.Nodup
  dom : ∀ w, θ w = w → (∀ i ∈ l, 0 ≤ hook i.val w) → Dominant w
  adjust : ∀ z : Ht G, ∃ y : Ht G, (∀ w, y (θ w) = y w) ∧ ∀ i ∈ l, y i.val = z i.val

def spins (θ : Whirl G) : ℕ → Whirl G
  | 0 => AddEquiv.refl _
  | n+1 => θ.trans (spins θ n)

lemma Steady.pow (h : Steady a θ) (n : ℕ) : Steady (a^n) (spins θ n) := by
  induction n with
  | zero => simp only [pow_zero]; exact ⟨Twirl.one G, fun _ => rfl⟩
  | succ n ih => rw [pow_succ]; exact ih.mul h

lemma wheel_exists (hd : Diadem G) (h : Steady a θ) (ha : IsOfFinOrder a) :
    ∃ l, Wheel θ l := by
  let T (i : Key G) : Key G := ⟨θ i.val, h.simple i.prop⟩
  obtain ⟨r,hr,he⟩ := transversal T
  have rr (i) : r (r i) = r i :=
    (he (fun j => r j = r i) (fun j => by rw [hr]) i).mpr rfl
  let S := (Set.finite_range r).toFinset
  have mem (i) : r i ∈ S.toList := by simp [S]
  refine ⟨S.toList,S.nodup_toList,fun w hw hh α hα => ?_,fun z => ?_⟩
  · rw [← hα.toRoot.hook_nonneg hd]
    have hp (i : Key G) : 0 ≤ hook (T i).val w ↔ 0 ≤ hook i.val w := by
      have e := h.hook_map hd i.prop.toRoot w
      rw [hw] at e
      exact iff_of_eq (congrArg (fun x => 0 ≤ x) e)
    exact (he (fun i => 0 ≤ hook i.val w) hp ⟨α,hα⟩).mp (hh _ (mem _))
  · obtain ⟨n,hn,ea⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
    have period : spins θ n = AddEquiv.refl _ := by
      have H := h.pow n
      rw [ea] at H
      exact H.unique (Twirl.one G)
    obtain ⟨b,hb⟩ := key_free hd (fun i => z (r i).val)
    have vb (k : ℕ) (i : Key G) : b ((spins θ k) i.val) = z (r i).val := by
      induction k generalizing i with
      | zero => exact hb i
      | succ k ih =>

        change b ((spins θ k) (T i).val) = _
        rw [ih,hr]
    refine ⟨(n : ℂ)⁻¹ • ∑ k ∈ Finset.range n, hPre (spins θ k) b, fun w => ?_, fun i hi => ?_⟩
    · simp only [AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,hPre_apply]
      congr 1
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
      have e (k : ℕ) : (spins θ k) (θ w) = (spins θ (k+1)) w := rfl
      simp_rw [e]
      rw [Finset.sum_range_sub (fun k => b ((spins θ k) w)),period,spins,sub_self]
    · obtain ⟨j,rfl⟩ : i ∈ Set.range r := by simpa [S] using hi
      simp only [AddMonoidHom.smul_apply, AddMonoidHom.finsetSum_apply,hPre_apply,
        vb,rr,Finset.sum_const,Finset.card_range,nsmul_eq_mul,smul_eq_mul]
      exact inv_mul_cancel_left₀ (by exact_mod_cast hn.ne') _
