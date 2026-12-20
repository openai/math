module
public import OAI.NumberTheory.RankCircuits.XL.Fiber.Fabric

/-!
# Completeness of finitely generated modules
-/
@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Fiber

open Silk


variable {F : Type*} [Field F] {z : F} {R A B : Span F}

def Spools (z : F) (A : Span F) (s : ℕ → F) : Prop :=
  s 0 ∈ A ∧ ∀ i, s (i+1) - s i ∈ A * ⌜z ^ i⌝

lemma Spools.break {s} (h : Spools z (A+B) s) :
    ∃ a b, Spools z A a ∧ Spools z B b ∧ ∀ i, a i + b i = s i := by
  obtain ⟨u,hu,v,hv,e⟩ := Span.mem_add.mp h.1
  have step := h.2
  simp only [add_mul, Span.mem_add] at step
  choose c hc d hd k using step
  refine ⟨Nat.rec u (fun i x => x+c i), Nat.rec v (fun i x => x+d i),
    ⟨hu,fun i => ?_⟩,⟨hv,fun i => ?_⟩, ?_⟩
  · simpa using hc i
  · simpa using hd i
  intro i
  induction i with
  | zero => exact e
  | succ i ih =>
    dsimp
    rw [add_add_add_comm, ih,k,add_sub_cancel]

lemma Spools.mem {s} (h : Spools z A s) (over : A * ⌜z⌝ ≤ A)
    (i) : s i ∈ A := by
  induction i with
  | zero => exact h.1
  | succ i ih => silk [h.2 i]

lemma Thick.add (a : Thick z A) (b : Thick z B) :
    Thick z (A+B) := by
  intro s hs h
  obtain ⟨c,d,p,q,e⟩ := Spools.break (A := A) (B := B) ⟨hs,h⟩
  obtain ⟨u,hu,cu⟩ := a c p.1 p.2
  obtain ⟨v,hv,dv⟩ := b d q.1 q.2
  refine ⟨u+v,by silk,fun i => ?_⟩
  rw [← e i]
  silk! [cu i,dv i]

lemma Thick.zero : Thick z (0 : Span F) := by
  intro s hs h
  have p : Spools z 0 s := ⟨hs,h⟩
  exact ⟨0,zero_mem _,fun i => by silk [p.mem (by silk) i]⟩

lemma Thick.scale (h : Thick z A) (x : F) : Thick z (A * ⌜x⌝) := by
  by_cases n : x = 0
  · rw [n,atom_zero,mul_zero]; exact zero
  intro s hs step
  obtain ⟨a,ha,u⟩ := h (fun i => s i / x) (by silk) (fun i => by
    rw [← sub_div]; silk [step i])
  refine ⟨a*x,by silk,fun i => ?_⟩
  rw [show s i = s i / x * x from (div_mul_cancel₀ _ n).symm, ← sub_mul]
  silk [u i]

lemma Thick.transfer (h : Thick z R) (small : FG R A) : Thick z A := by
  classical
  obtain ⟨s,rfl⟩ := small
  induction s using Finset.induction_on with
  | empty =>
    have : hull (↑(∅ : Finset F) : Set F) = 0 :=
      le_antisymm (hull_le.mpr (by simp)) bot_le
    rw [this,mul_zero]; exact zero
  | @insert x s _ ih =>
    have : hull (↑(insert x s)) = ⌜x⌝ + hull s := by
      apply eq_of_forall_ge_iff
      intro T
      rw [show ⌜x⌝ + hull s = ⌜x⌝ ⊔ hull s by rfl, sup_le_iff]
      simp [hull_le]
    rw [this,mul_add]
    exact (h.scale x).add ih

/-- Use completeness in the first summand for limits mod the second. -/
lemma Thick.modulo (h : Thick z A) (over : B * ⌜z⌝ ≤ B)
    {s} (p : Spools z (A+B) s) :
    ∃ a ∈ A, ∀ i, a - s i ∈ B + A * ⌜z ^ i⌝ := by
  obtain ⟨c,d,p,q,e⟩ := p.break
  obtain ⟨a,ha,u⟩ := h c p.1 p.2
  exact ⟨a,ha,fun i => by silk [u i,e i,q.mem over i]⟩

end OAI.NumberTheory.RankCircuits.XL.Fiber
