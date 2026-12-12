module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.GrammarSocket
public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.SoupFast
import OAI.NumberTheory.Transcendence.Tensor.Diagonal.DSLLogic

/-!
# Socket balance by soup charges

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal

open Classical

variable {K X : Type}

def pulse (k : Socket K) : Socket K → ℤ :=
  postAt k 1 + postAt k.swap (-1)

/-- Charges contributed by a row of sockets. -/
def socketCharge (sock : X → Port → Socket K) (x : X) : Socket K → ℤ :=
  ∑ p, pulse (sock x p)

theorem pulse_swap (k : Socket K) : pulse k.swap = - pulse k := by
  ext a; simp only [pulse, Prod.swap_swap, Pi.add_apply, Pi.neg_apply, postAt_apply]
  split_ifs <;> decide

theorem sum_pulse [DecidableEq K] (s : Multiset (Socket K)) (k : Socket K) :
    (s.map pulse).sum k = (s.count k : ℤ) - s.count k.swap := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons j s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Pi.add_apply, ih,
      Multiset.count_cons, Multiset.count_cons]
    have h : k = j.swap ↔ k.swap = j := by
      rw [← Prod.swap_injective.eq_iff, Prod.swap_swap]
    simp only [pulse, Pi.add_apply, postAt_apply, h]
    split_ifs <;> omega

theorem sum_socketCharge (sock : X → Port → Socket K) (m : Multiset X) :
    (m.map (socketCharge sock)).sum = ((sockets sock m).map pulse).sum := by
  simp only [socketCharge, sockets, Multiset.map_bind, Multiset.map_tab, Multiset.sum_bind,
    Multiset.sum_tab]
  rfl

theorem socketCharge_le_iff (sock : X → Port → Socket K) (m : Multiset X) :
    (∀ k, (m.map (socketCharge sock)).sum k ≤ 0) ↔ Bal sock m := by
  simp_rw [sum_socketCharge, sum_pulse, sub_nonpos, Int.ofNat_le]
  rw [Bal, inBal_count]
  exact ⟨fun h k => le_antisymm (by simpa using h k.swap) (h k), fun h k => (h k).ge⟩

variable {c : Codec K} {w : ℕ} {S : Signals X} {k : ℕ}

theorem emits_pulse {f : X → Socket K}
    (hf : (c.prod c).Easy w S k f) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (k+k) (fun x => pulse (f x)) :=
  Codec.Emits.add
    (.single hf (.const 1) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)
    (.single (hf.snd.prod hf.fst) (.const (-1)) (fun _ => Nat.one_le_pow _ _ (by decide)) hk)

theorem emits_socketCharge {sock : X → Port → Socket K}
    (hs : ∀ p, (c.prod c).Easy w S k (fun x => sock x p)) (hk : 1 ≤ k) :
    (c.prod c).Emits w S (4*(k+k)) (socketCharge sock) := by
  simpa only [Fintype.card_fin] using! Codec.Emits.sum (fun p => emits_pulse (hs p) hk)

/-! ## Sparsity across groups -/

theorem sum_filter_post {Y M : Type*} [AddCommMonoid M] (m : Multiset Y)
    (p : Y → Prop) [DecidablePred p] (f : Y → M) :
    ((m.filter p).map f).sum = (m.map (fun y => if p y then f y else 0)).sum := by
  induction m using Multiset.induction_on with
  | empty => simp
  | cons y m ih =>
    by_cases h : p y <;> simp [h, ih]

private theorem sum_zero_of_flip {D A : Type} [Fintype D]
    (f : D → A → ℤ) {g : D → D} (hg : Function.Involutive g)
    (h : ∀ d, f (g d) = - f d) :
    ∑ d, f d = 0 := by
  have he : -(∑ d, f d) = ∑ d, f d := by
    simp_rw [← Finset.sum_neg_distrib, ← h]
    exact Equiv.sum_comp (Function.Involutive.toPerm g hg) f
  ext a
  have := congrFun he a
  rw [Pi.neg_apply] at this
  rw [Pi.zero_apply]
  omega

variable {V Y : Type} [Finite K] [Finite V] {G : Map V}

theorem load_pulse (a : Socket K) : load (pulse a) ≤ 2 :=
  (load_add_le ..).trans (Nat.add_le_add (load_postAt_le ..) (load_postAt_le ..))

theorem socketCharge_sparse [Fintype Y] {sock : X → Port → Socket K}
    {f : V → X} (key : X → Y) (h : G.Match (onPorts sock f)) :
    (∑ y, load ((((Multiset.tab f).filter (fun x => key x = y)).map
      (socketCharge sock)).sum)) ≤
      Nat.card {d : Dart V // key (f d.1) ≠ key (f (G.flip d).1)} * 2 := by
  let := Fintype.ofFinite V
  let q (d : Dart V) := key (f d.1)
  let m (d : Dart V) := pulse (onPorts sock f d)
  have hm (d : Dart V) : m (G.flip d) = -m d := by
    unfold m; rw [h d, pulse_swap]
  let tail (d : Dart V) := if q d ≠ q (G.flip d) then m d else 0
  have cyc (y : Y) :
      ((((Multiset.tab f).filter (fun x => key x = y)).map
        (socketCharge sock)).sum) = ∑ d, if q d = y then tail d else 0 := by
    calc
      _ = ∑ d, if q d = y then m d else 0 := by
        rw [sum_filter_post, Multiset.map_tab, Multiset.sum_tab, Fintype.sum_prod_type]
        apply Finset.sum_congr rfl; intro v _
        by_cases hv : key (f v) = y <;> simp [q, hv]
        rfl
      _ = _ := by
        rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
        apply sum_zero_of_flip _ G.involutive
        intro d
        by_cases e : q d = q (G.flip d)
        · by_cases a : q (G.flip d) = y <;> simp [tail, e, a, hm]
        · simp [tail, e, Ne.symm e]
  simp_rw [cyc]
  refine (Finset.sum_le_sum (fun _ _ => load_finset_sum_le ..)).trans ?_
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ d, if q d ≠ q (G.flip d) then 2 else 0 := by
      apply Finset.sum_le_sum
      intro d _
      rw [Finset.sum_eq_single_of_mem (q d) (Finset.mem_univ _)]
      · rw [ite_eq_left rfl]
        unfold tail
        split
        · exact load_pulse _
        · exact load_zero.le
      · intro y _ hy
        rw [ite_eq_right (Ne.symm hy), load_zero]
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
        Nat.card_eq_fintype_card, Fintype.card_subtype]

end OAI.NumberTheory.Transcendence.Tensor.Diagonal
