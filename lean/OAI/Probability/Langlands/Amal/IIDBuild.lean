module

public import OAI.Probability.Langlands.Amal.IID
public import OAI.NumberTheory.Langlands.CouplingAttainment
import OAI.NumberTheory.Langlands.AcBasic

/-!
# IID packed by tail factorizations
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

namespace Env
namespace Chain

def skip : ℕ ↪ ℕ := ⟨Nat.succ,Nat.succ_injective⟩

variable [Tensor A] (R : Env (Rotor Λ) A) (X : ℕ → A)
    (i : ∀ n, IsoA (X n) (R.obj ⊗ₒ X (n+1)))

def act : ℕ → ∀ n, S → Mor (X n) (X n)
  | 0, n, _ => aid (X n)
  | k+1, n, x =>
    (i n).hom ≫ₐ R.act (x.row 0) ⊗ₐ act k (n+1) (read skip x) ≫ₐ (i n).inv

@[simp] theorem act_one (k n : ℕ) : act R X i k n 1 = aid _ := by
  induction k generalizing n <;> simp [act, *]

theorem act_mul (k n : ℕ) (x y : S) :
    act R X i k n (x*y) = act R X i k n x ≫ₐ act R X i k n y := by
  induction k generalizing n x y with
  | zero => simp [act]
  | succ k ih =>
    simp only [act,row_mul,mul,map_mul,ih,Mor.seq_assoc]
    rw [← Mor.seq_assoc (i n).inv,(i n).inv_hom,Mor.aid_seq,← tMap_seq_tMap,Mor.seq_assoc]

open Filter

theorem stab (x : S) : ∃ f : ∀ n, Mor (X n) (X n),
    ∀ᶠ k in atTop, ∀ n, act R X i k n x = f n := by
  obtain ⟨m,b⟩ : ∃ m, ∀ j ≥ m, x.row j = 1 := by
    obtain ⟨m,b⟩ := x.finite.bddAbove
    exact ⟨m+1,fun _ h => row_out (fun hm => Nat.not_lt_of_ge (b hm) h)⟩
  induction m generalizing x with
  | zero =>
    have he : x = 1 := Slots.ext fun _ => b _ (Nat.zero_le _)
    rw [he]
    exact ⟨_,Eventually.of_forall (act_one R X i)⟩
  | succ m ih =>
    obtain ⟨f,h⟩ := ih (read skip x) (fun _ h => b _ (Nat.succ_le_succ h))
    refine ⟨fun n => (i n).hom ≫ₐ R.act (x.row 0) ⊗ₐ f (n+1) ≫ₐ (i n).inv, ?_⟩
    obtain ⟨N,hN⟩ := eventually_atTop.mp h
    filter_upwards [eventually_ge_atTop (N+1)] with k hk n
    cases k with
    | zero => cases hk
    | succ k => rw [act,hN k (Nat.le_of_succ_le_succ hk)]

include i
theorem chain : ∃ T : ℕ → Env S A,
    (∀ n, (T n).obj = X n) ∧
    ∀ n, (T n).Like ((R.pull (Slots.project 0)).tensor ((T (n+1)).pull (read skip))) := by
  choose f hf using stab R X i
  refine ⟨fun n => ⟨X n,fun x => f x n, ?_, ?_⟩,fun _ => rfl,fun n => ⟨i n,?_⟩⟩
  · obtain ⟨k,h⟩ := (hf 1).exists
    rw [← h,act_one]
  · intro x y
    obtain ⟨k,h,g,e⟩ := ((hf (x*y)).and ((hf x).and (hf y))).exists
    rw [← h,← g,← e,act_mul]
  · intro x
    change f x n ≫ₐ (i n).hom = _ ≫ₐ R.act (x.row 0) ⊗ₐ f (read skip x) (n+1)
    obtain ⟨k,h,g⟩ := (((tendsto_add_atTop_nat 1).eventually (hf x)).and
      (hf (read skip x))).exists
    rw [← h,act,g,Mor.seq_assoc,Mor.seq_assoc,(i n).inv_hom,Mor.seq_aid]

end Chain

open Chain

public theorem exists_iid [Tensor A] [Abel A] [Measured A]
    (ha : BatterySequences A) (R : Env Rtr A) (hr : R.mass = 1) :
    ∃ T : Env S A, IID R Set.univ T := by
  obtain ⟨X,h,g⟩ := ha (fun _ => R.obj) (fun _ => hr)
  obtain ⟨T,t,e⟩ := chain R X (fun n => (g n).some)
  refine ⟨T 0,hr,by rw [mass,t,h],uses_univ _,fun i _ => ?_⟩
  suffices ∀ n, Peel R i (T n) from this 0
  induction i with
  | zero =>
    intro n
    refine ⟨_,?_, (e n).trans (like_braid ..)⟩
    exact fun _ _ h => congrArg (T _).act (Slots.ext fun k => h (k+1) (Nat.succ_ne_zero k))

  | succ i ih =>
    intro n
    apply Peel.like _ (e n)
    exact ((ih trivial (n+1)).read skip).second (fun _ _ h =>
      congrArg R.act (h 0 (Nat.zero_ne_add_one i)))

end Env

end OAI.Probability.Langlands.Amal
