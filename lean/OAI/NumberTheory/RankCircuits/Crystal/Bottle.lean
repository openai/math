module
public import OAI.NumberTheory.RankCircuits.Crystal.Vintage
public import OAI.NumberTheory.RankCircuits.Spectral.Color

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal
open EC

namespace Brew
variable {E : Env} {J : Job E} {q : Nat.Primes}
open Stave Real Divisor

local notation "G" => Grid J.d

open Sheet Spectral

variable {C X : Type*} (r : Rain J)
variable {d e j k n : ℕ}

def paper (s : X → G) (d : ℕ) := series E.T d (label (r.bunch d))
  (fun x => (s x).val.up)

def ribbon (s : X → G) (d : ℕ) (x : X) := den (r.bunch d) (s x).val.up

lemma ribbon_ne (s : X → G) (x : X) : ribbon r s d x ≠ 0 := den_ne _ _

lemma stamp_leaf (s : X → G) (i : Leaf d) :
    ribbon r s d * (leaf J i ∘ s) ∈ paper r s d := by
  obtain ⟨F,h⟩ := (r.mild_leaf i).mer
  refine mem_series.mpr ⟨_,h.sec.adjust (by rw [Rain.card_bunch]) rfl,?_⟩
  ext x
  exact (h.eq _).trans (mul_comm ..)

lemma vine_pow (v w : X → ℂ) {i j : ℕ} (low : i+j ≤ k) :
    v^i * w^j ∈ (cell v ⊔ cell w)^k := by
  set S := cell v ⊔ cell w
  have l : cell v ≤ S := le_sup_left
  have a : cell w ≤ S := le_sup_right
  obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le low
  rw [pow_add,pow_add]
  simpa using Submodule.mul_mem_mul (Submodule.mul_mem_mul
    (S.pow_mem_pow (l (mem_cell v)) i) (S.pow_mem_pow (a (mem_cell w)) j))
    (S.pow_mem_pow (l (one_mem_cell _)) t)

variable (c : X → C) (s t : X → Grid J.d)

def serve (z : C → Cluster d e k → J.K) (x : X) :=
  press J (z (c x)) (s x,t x)

lemma stamp_press (z : C → Cluster d e k → J.K) :
    ribbon r s d * ribbon r t e * (J.incl ∘ serve c s t z) ∈
    (paper r s d * paper r t e * pull c ⊤) *
      (cell (vine J ∘ s) ⊔ cell (vine J ∘ t))^k := by
  have exp : J.incl ∘ serve c s t z = ∑ i, fun x =>
      cluster J i (s x,t x) * J.incl (z (c x) i) := by
    ext; simp [serve,pour,mix]
  rw [exp, Finset.mul_sum]
  apply Submodule.sum_mem
  intro i _
  convert Submodule.mul_mem_mul (Submodule.mul_mem_mul
    (Submodule.mul_mem_mul (stamp_leaf r s i.1) (stamp_leaf r t i.2.1))
    (pull_mem c (show (fun a => J.incl (z a i)) ∈ ⊤ from trivial)))
    (vine_pow _ _ i.2.2.property) using 1
  ext
  simp only [Pi.mul_apply,cluster,Function.comp_apply,Pi.pow_apply]
  ring

include r in
lemma baseDraw (x : C → Cluster d e k → J.K) (y : C → Cluster d e n → J.K)
    (nz : ∀ i, serve c s t x i ≠ 0) :
    ColoredDraw J c s t d e k n (serve c s t y / serve c s t x) := by
  refine ⟨_,_,_, ?_, stamp_press r c s t x, ?_⟩
  · exact fun i => mul_ne_zero (mul_ne_zero (ribbon_ne r s _) (ribbon_ne r t _))
      ((map_ne_zero J.incl).mpr (nz i))
  · convert stamp_press r c s t y using 1
    · rfl
    · ext i
      simp [mul_assoc,mul_div_cancel₀ _ ((map_ne_zero J.incl).mpr (nz i))]

structure Vessel (q : Nat.Primes) (N j n d e : ℕ)
    (f : FinEmb J.K q → X → J.K) where
  bot : X → J.K
  top : X → J.K
  bot_cost : ∀ i, Paged q N n (j+16*n) (bot i)
  top_cost : ∀ i, Paged q N n (j+16*n) (top i)
  near : ∀ (v : FinEmb J.K q) i, ‖v (bot i * f v i - top i)‖ ≤ Recess.err q n
  draw : ColoredDraw J c s t (d+2) (e+2) (16*n) (j+16*n) (top / bot)

lemma Paged.ne {x : J.K} {N a b} (h : Paged q N a b x) : x ≠ 0 := by
  rintro rfl
  simpa using h.2.1 (Classical.ofNonempty)

theorem bottle [PlaceAPI] (N : ℕ) (test : J.Test q)
    (hn : 0 < n) (hd : d+2 < J.d^2) (he : e+2 < J.d^2) (hj : j+16*n ≤ J.d^2)
    {f : FinEmb J.K q → X → J.K}
    (prep : ∀ a, ∃ F : FinEmb J.K q → G×G → J.K, Steady F ∧
      (∀ v, Prepared (site test v) j n d e (F v)) ∧
      (∀ v i, c i = a → F v (s i,t i) = f v i)) :
    Nonempty (Vessel c s t q N j n d e f) := by
  choose F steady pre eq using prep
  choose x y xc yc near using fun a => global_pair N test hn hd he hj (steady a) (pre a)
  exact ⟨{
    bot := serve c s t x
    top := serve c s t y
    bot_cost i := xc _ _
    top_cost i := yc _ _
    near v i := by rw [←eq (c i) v i rfl];exact near _ v _
    draw := baseDraw (site test Classical.ofNonempty) c s t x y fun _ => (xc _ _).ne
  }⟩

end Brew
end OAI.NumberTheory.RankCircuits.Crystal
