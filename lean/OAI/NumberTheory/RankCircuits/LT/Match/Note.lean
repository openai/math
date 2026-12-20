module
public import OAI.NumberTheory.RankCircuits.LT.Match.Adams
public import OAI.NumberTheory.RankCircuits.LT.Amp.Basic

/-! Elementary amplitude eigen-relations. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open Amp

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- A continuous eigen-relation; f may be zero. -/
structure Note (f : G → ℂ) (A : Amp G) (x : ℂ) : Prop where
  cont : Continuous f
  eqn : A.act f = x • f

namespace Note

variable {f : G → ℂ} {A B : Amp G} {x y : ℂ}

lemma unique (a : Note f A x) (b : Note f A y) (hf : f ≠ 0) : x = y :=
  smul_left_injective ℂ hf (a.eqn.symm.trans b.eqn)

lemma play (a : Note f A 1) : A.act f = f := a.eqn.trans (one_smul _ _)

lemma played (hf : Continuous f) (h : A.act f = f) : Note f A 1 :=
  ⟨hf,by rw [h, one_smul]⟩

lemma mute (a : Note f A 0) : A.act f = 0 := a.eqn.trans (zero_smul _ _)

lemma one (hf : Continuous f) : Note f 1 1 := played hf (one_act hf)

lemma mul (a : Note f A x) (b : Note f B y) : Note f (A*B) (x*y) :=
  ⟨a.cont,by rw [mul_act _ _ a.cont, b.eqn, act_smul _ _ a.cont, a.eqn, smul_smul, mul_comm y]⟩

lemma prepend (b : Note f B 0) (A) : Note f (A*B) 0 :=
  ⟨b.cont,by rw [mul_act _ _ b.cont, b.mute, act_zero, zero_smul]⟩

lemma pow (a : Note f A x) (n : ℕ) : Note f (A^n) (x^n) := by
  induction n with
  | zero => rw [pow_zero, pow_zero]; exact one a.cont
  | succ n ih => rw [pow_succ, pow_succ]; exact ih.mul a

lemma zero (hf : Continuous f) : Note f 0 0 := ⟨hf,by rw [zero_act, zero_smul]⟩

lemma add (a : Note f A x) (b : Note f B y) : Note f (A+B) (x+y) :=
  ⟨a.cont,by rw [add_act, a.eqn, b.eqn, add_smul]⟩

lemma sub (a : Note f A x) (b : Note f B y) : Note f (A-B) (x-y) :=
  ⟨a.cont,by rw [sub_act, a.eqn, b.eqn, sub_smul]⟩

lemma smul (a : Note f A x) (z : ℂ) : Note f (z • A) (z*x) :=
  ⟨a.cont,by rw [smul_act, a.eqn, smul_smul]⟩

lemma trace (a : Note f A x) (b : Note f B y) (n : ℕ) :
    Note f (adams n A B) (adams n x y) := by
  induction n using Nat.twoStepInduction with
  | zero =>
    rw [adams_zero, adams_zero, ← one_add_one_eq_two, ← one_add_one_eq_two]
    exact (one a.cont).add (one a.cont)
  | one => rw [adams_one, adams_one]; exact a
  | more n h k => rw [adams_add_two, adams_add_two]; exact (a.mul k).sub (b.mul h)

lemma project (a : Note f A x) (hx : x ≠ 0) (h : B*A=A) : Note f B 1 := by
  apply played a.cont
  apply smul_right_injective _ hx
  dsimp only
  rw [← act_smul _ _ a.cont, ← a.eqn, ← mul_act _ _ a.cont, h]

lemma split (a : Note f A x) (hf : f ≠ 0) (h : A*A=A) : Note f A 0 ∨ Note f A 1 := by
  have k := a.mul a
  rw [h] at k
  by_cases hz : x = 0
  · exact .inl (hz ▸ a)
  have e : x = 1 := mul_left_cancel₀ hz ((k.unique a hf).trans (mul_one _).symm)
  exact .inr (e ▸ a)

lemma list {ι : Type*} (hf : Continuous f) {l : List ι} {op : ι → Amp G} {val : ι → ℂ}
    (h : ∀ i ∈ l, Note f (op i) (val i)) :
    Note f (l.map op).prod (l.map val).prod := by
  induction l with
  | nil => exact one hf
  | cons i l ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons,List.map_cons,List.prod_cons,List.prod_cons]
    exact a.mul (ih b)

lemma sum {ι : Type*} (hf : Continuous f) {s : Finset ι} {op : ι → Amp G} {val : ι → ℂ}
    (h : ∀ i ∈ s, Note f (op i) (val i)) :
    Note f (∑ i ∈ s, op i) (∑ i ∈ s, val i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty,Finset.sum_empty]; exact zero hf
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (by simp)).add (ih fun _ hj => h _ (Finset.mem_insert_of_mem hj))

end Note

variable {H : Type*} [Monoid H] {f : G → ℂ}

lemma hear_char (p : H →* G) (hf : f ≠ 0)
    (h : ∀ x, ∃ z, Note f (point (p x)) z) :
    ∃ χ : H →* ℂ, ∀ x, Note f (point (p x)) (χ x) := by
  choose c hc using h
  have one : c 1 = 1 := by
    have h1 := hc 1
    rw [map_one, point_one] at h1
    exact h1.unique (.one h1.cont) hf
  have mul (x y : H) : c (x*y) = c x * c y := by
    have h1 := hc (x*y)
    rw [map_mul, point_mul] at h1
    exact h1.unique ((hc x).mul (hc y)) hf
  exact ⟨⟨⟨c,one⟩,mul⟩,hc⟩

end OAI.NumberTheory.RankCircuits.LT.Match
