module

public import OAI.NumberTheory.Langlands.Tensor.Branching.Broadcast
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Histogram compression for broadcast powers
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Branching

open Classical Finset

variable {X K I A δ : Type} [Field K]
  [Fintype I] [Fintype A] [Fintype δ] (o : X) (x : I → X)
  (v : I → A → δ → K)

/-- Taking a block of independent packets as one broadcast. -/
theorem broadcast_pow (M : Type) [Fintype M] :
    broadcast o x v ^ (Fintype.card M) =
    broadcast o (fun i : M × I => x i.2)
      (fun i (a : M → A) => v i.2 (a i.1)) := by
  rw [broadcast,broadcast,←card_univ,←prod_const,←Test.mk_pi]
  let e : (M → A × (I → δ)) ≃ ((M → A) × (M × I → δ)) :=
    ⟨fun b => (fun i => (b i).1, fun i => (b i.1).2 i.2),
     fun b i => (b.1 i, fun k => b.2 (i,k)), fun _ => rfl,fun _ => rfl⟩
  refine Test.mk_equiv e ?_ ?_
  · intro y s t
    simp only [star, Format.prod_eqAt, Format.pi_eqAt, Format.single_eqAt, Prod.forall]
    constructor
    · rintro ⟨h,k⟩ i
      exact ⟨fun r => congrFun (h r) i,k i⟩
    · exact fun h => ⟨fun r => funext fun i => (h i).1 r, fun i => (h i).2⟩
  · simp [tpi,finprod_eq_prod_of_fintype,Fintype.prod_prod_type,e]

/-- A histogram records multiplicities of the symbols in a selector word. -/
def histogram {n : ℕ} (a : Fin n → A) : A → Fin (n+1) :=
  fun i => ⟨Fintype.card {j // a j = i}, Nat.lt_succ_of_le
    (by simpa using Fintype.card_subtype_le (fun j => a j = i))⟩

abbrev Word {n : ℕ} (c : A → Fin (n+1)) :=
  {a : Fin n → A // histogram a = c}

def packet {n : ℕ} (c : A → Fin (n+1)) : Test X K :=
  broadcast o (fun i : Fin n × I => x i.2)
    (fun i (a : Word c) => v i.2 (a.1 i.1))

def Word.reorder {n} {c : A → Fin (n+1)} (a b : Word c) : Equiv.Perm (Fin n) :=
  Equiv.ofFiberEquiv (f:=a.val) (g:=b.val) (fun i => Fintype.equivOfCardEq <|
    congrArg Fin.val (congrFun (a.property.trans b.property.symm) i))

omit [Fintype A] in
theorem Word.reorder_apply {n} {c : A → Fin (n+1)} (a b : Word c) (i : Fin n) :
    b.val (a.reorder b i) = a.val i :=
  Equiv.ofFiberEquiv_map _ _

private def subpkt {n} (c : A → Fin (n+1)) (b : (Fin n → A) × (Fin n × I → δ)) : K :=
  if histogram b.1 = c then ∏ i, v i.2 (b.1 i.1) (b.2 i) else 0

private theorem packet_eq {n} (c : A → Fin (n+1)) :
    packet o x v c =
    Test.mk (star o (fun i => x i.2) _ _) (subpkt v c) := by
  refine Test.pad (fun a => (a.1.1,a.2)) ⟨?_,?_,?_⟩
  · simp only [star,Format.prod_eqAt,Format.single_eqAt,Subtype.val_inj,implies_true]
  · intro a; simp [subpkt,a.1.2]
  · intro b h
    rw [subpkt, ite_eq_right]
    intro e
    exact h ⟨(⟨b.1,e⟩, b.2),rfl⟩

open Filter

theorem smallLog (C ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, C * Real.log (n+1) < ε * n := by
  have k := (Real.isLittleO_log_id_atTop.const_mul_left C).bound (show 0 < ε/2 by positivity)
  have t : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (f:=fun n : ℕ => (n:ℝ)) (by simp) tendsto_natCast_atTop_atTop
  filter_upwards [t.eventually k,eventually_gt_atTop 1] with n kn hn
  have : 1 < (n:ℝ) := by exact_mod_cast hn
  apply (le_trans (le_abs_self _) kn).trans_lt
  rw [id_eq, Real.norm_of_nonneg (by positivity : 0 ≤ (n:ℝ)+1)]
  nlinarith

theorem exists_packet {p : Price X K} (hp : p.Law .trivial) {r : ℝ}
    (hr : ↑r < p (broadcast o x v)) :
    ∃ n, 0 < n ∧ ∃ c : A → Fin (n+1), Nonempty (Word c) ∧
      ↑(n*r) < p (packet o x v c) := by
  let s := insert o (univ.image x)
  obtain ⟨z,hz⟩ : ∃ z : ℝ, p (broadcast o x v) = ↑z :=
    ⟨_,(WithBot.coe_unbot _ (ne_bot_of_gt hr)).symm⟩
  rw [hz,WithBot.coe_lt_coe] at hr
  obtain ⟨n, hn, he⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (smallLog (p.width .trivial s * (Fintype.card A:ℝ)) (z-r) (by linarith))).exists
  have hc : ∃ c : A → Fin (n+1), ↑(n*r) < p (packet o x v c) := by
    by_contra! h
    have hs : (star o (fun i : Fin n × I => x i.2) (Fin n → A) δ).On s := by
      intro y hy a b
      simp only [star,Format.prod_eqAt,Format.pi_eqAt,Format.single_eqAt]
      exact ⟨fun e => (hy (by subst y; simp [s])).elim,
        fun i e => (hy (by subst y; simp [s])).elim⟩
    have hsum := hp.sum_le s (insert_nonempty _ _) hs (subpkt v)
    simp only [Tariff.side_trivial,mul_zero,add_zero,Price.eval, ←packet_eq] at hsum
    have lhs :
        (fun a => ∑ᶠ c : A → Fin (n+1), subpkt v c a) =
        (fun a => ∏ i, v i.2 (a.1 i.1) (a.2 i)) := by
      ext; simp [subpkt,finsum_eq_sum_of_fintype]
    rw [lhs] at hsum
    change p (broadcast o (fun i : Fin n × I => x i.2)
      (fun i (a : Fin n → A) => v i.2 (a i.1))) ≤ _ at hsum
    rw [←broadcast_pow o x v, Fintype.card_fin,hp.pow,hz] at hsum
    have j := hsum.trans (soft_le (hp.width_nonneg _) h)
    rw [Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      Real.log_pow,Nat.cast_add,Nat.cast_one,nat_mul_price,←WithBot.coe_nsmul,
      ←WithBot.coe_add,WithBot.coe_le_coe,nsmul_eq_mul] at j
    linarith
  obtain ⟨c,hc⟩ := hc
  refine ⟨n,hn,c,?_,hc⟩
  by_contra! hempty
  apply (ne_bot_of_gt hc)
  apply hp.bot_iff.mpr
  funext a
  exact isEmptyElim a.1

end OAI.NumberTheory.Langlands.Tensor.Branching
