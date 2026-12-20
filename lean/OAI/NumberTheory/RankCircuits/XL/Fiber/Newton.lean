module
public import OAI.NumberTheory.RankCircuits.XL.Silk.Tactic
import Mathlib.Tactic.Ring

/-!
# A little local Kummer algebra

Newton lifting for powers. Also gluing mod different bad ideals
using rigidity of principal roots.
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


variable {F : Type*} [Field F] {R m I J : Span F} {n : ℕ} {x y u f : F}

lemma pow_slope (r : Box R) (hx : x ∈ R) (hy : y ∈ R) (n : ℕ) :
    ∃ c ∈ R, x^(n+1) - y^(n+1) =
      (x-y) * ((n+1 : ℕ) * y^n + c*(x-y)) := by
  induction n with
  | zero => exact ⟨0,zero_mem _,by ring⟩
  | succ n ih =>
    obtain ⟨c,hc,e⟩ := ih
    refine ⟨(n+1 : ℕ)*y^n + c*x, by silk,?_⟩
    calc
      _ = (x^(n+1)-y^(n+1))*x + y^(n+1)*(x-y) := by ring
      _ = _ := by rw [e,Nat.cast_succ (n+1)]; ring

lemma depower (r : Local R m) (hn : UnitAt R (n : F)) (i : Over R I)
    (hy : UnitAt R y) (h : x-y ∈ m) (pow : x^n - y^n ∈ I) : x-y ∈ I := by
  cases n with
  | zero => rw [Nat.cast_zero] at hn; silk
  | succ n =>
    obtain ⟨c,hc,e⟩ := pow_slope r.box (x := x) (by silk) hy.mem n
    rw [e] at pow
    silk [((n+1 : ℕ)*y^n + c*(x-y))⁻¹]

lemma adjust (r : Box R) (hn : UnitAt R ((n+1 : ℕ) : F))
    (i : Pocket R I) (small : I^2 ≤ J)
    (hu : UnitAt R u) (hx : x ∈ R)
    (err : f - u*x^(n+1) ∈ J + I * ⌜x^n⌝) :
    ∃ y, y-x ∈ I ∧ f - u*y^(n+1) ∈ J := by
  obtain ⟨a,ha,_,hb,e⟩ := Span.mem_add.mp err
  obtain ⟨b,hb,rfl⟩ := mem_mul_atom.mp hb
  let d := b / u / ((n+1 : ℕ) : F)
  have hd : d ∈ I := by silk
  have eb : u*d*(n+1 : ℕ) = b := by
    dsimp [d]
    rw [mul_assoc, div_mul_cancel₀ _ hn.ne,mul_div_cancel₀ _ hu.ne]
  refine ⟨x+d,by rw [add_sub_cancel_left]; exact hd, ?_⟩
  obtain ⟨c,hc,g⟩ := pow_slope r (x := x+d) (by silk) hx n
  rw [← eb] at e
  have : f - u*(x+d)^(n+1) = a - u*c*(d*d) := by
    rw [sub_eq_iff_eq_add.mp g, sub_eq_iff_eq_add.mp e.symm]
    ring
  rw [this]; silk

lemma hensel_unit (r : Local R m) (hn : UnitAt R (n : F)) (hy : UnitAt R y)
    {z : F} (hz : z ∈ m) (err : f - y^n ∈ R * ⌜z⌝) (k : ℕ) :
    ∃ b, b-y ∈ R * ⌜z⌝ ∧ f - b^n ∈ R * ⌜z^k⌝ := by
  cases n with
  | zero => rw [Nat.cast_zero] at hn; silk
  | succ n =>
    have step (l : ℕ) : ∃ b, b-y ∈ R * ⌜z⌝ ∧
        f - b^(n+1) ∈ R * ⌜z^(l+1)⌝ := by
      induction l with
      | zero => rw [zero_add, pow_one]; exact ⟨y,by silk,err⟩
      | succ l ih =>
        obtain ⟨b,hb,e⟩ := ih
        obtain ⟨c,hc,h⟩ := adjust (I := R * ⌜z^(l+1)⌝) (J := R * ⌜z^(l+1+1)⌝)
          (u := 1) (x := b) (f := f) r.box hn (by silk) (by silk)
          (by silk) (by silk)
          (by rw [one_mul]; silk [(b^n)⁻¹])
        rw [one_mul] at h
        exact ⟨c,by silk,h⟩
    obtain ⟨b,hb,h⟩ := step k
    exact ⟨b,hb,by silk⟩

lemma glue_powers {α : Type*} (r : Local R m) (hn : UnitAt R (n : F))
    (s : Finset α) (J : α → Span F)
    (hJ : ∀ i ∈ s, Over R (J i) ∧ J i ≤ m)
    (can : ∀ i ∈ s, ∃ x : F, x-1 ∈ m ∧ f - x^n ∈ J i) :
    ∃ x : F, x-1 ∈ m ∧ ∀ i ∈ s, f - x^n ∈ J i := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1,by silk,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨x,hx,ex⟩ := ih
      (fun _ h => hJ _ (Finset.mem_insert_of_mem h))
      (fun _ h => can _ (Finset.mem_insert_of_mem h))
    have ji := hJ i (Finset.mem_insert_self ..)
    obtain ⟨y,hy,ey⟩ := can i (Finset.mem_insert_self ..)
    let I := ⨅ j, ⨅ _ : j ∈ s, J j
    have le (j) (hj : j ∈ s) : I ≤ J j := iInf₂_le j hj
    have e : f - x^n ∈ I := by simpa [I]
    have over : Over R I := by
      refine le_iInf₂ fun j hj => ?_
      silk [le j hj,hJ j (Finset.mem_insert_of_mem hj)]
    have : x - y ∈ I + J i :=
      depower r hn (by silk) (by silk) (by silk) (by silk)
    obtain ⟨a,ha,b,hb,h⟩ := Span.mem_add.mp this
    let c := y+b
    have cy : c-y ∈ J i := by unfold c; rwa [add_sub_cancel_left]
    have xc : x-c ∈ I := by unfold c; rwa [← sub_sub, ← h,add_sub_cancel_right]
    refine ⟨c,by silk,fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hs
    · silk! [y^n - c^n]
    silk! [le j hs,hJ j hj,x^n - c^n]

end OAI.NumberTheory.RankCircuits.XL.Fiber
