module

public import Mathlib.Analysis.SpecificLimits.Basic
public import OAI.NumberTheory.Langlands.Tensor.Placement.Route

/-! # Iterating the split for joint convexity

Paper I, `tensor:reduction` proof. We give the elementary real-variable
argument at all parameters directly rather than just the midpoint.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Placement

/-- The three configurations for a leg. -/
public inductive Config | left | right | joint
open Config

public abbrev Table := Config → Config → ℝ

@[expose] public def weight (a : ℝ) : Config → ℝ
  | left => 1
  | right => 0
  | joint => a

variable {S : Set Table} {a : ℝ}

public structure Splits (S : Set Table) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  le : a ≤ 1
  row : ∀ N ∈ S, ∀ i, N i joint ≤ a * N i left + (1-a) * N i right
  split : ∀ N ∈ S, ∀ c ε : ℝ, 0 < ε →
    ∃ Q ∈ S, Q ≤ N ∧ N joint joint ≤ Q joint joint + ε ∧
      ((∀ i j, Q i j ≤ N right j + weight a i * c) ∨
       (∀ i j, Q i j ≤ N left j + (1 - weight a i) * (-c)))

namespace Splits
variable (h : Splits S a)
include h

def bound (a r : ℝ) (N : Table) : ℝ :=
  ((a-r) * N left left + (1-a-r) * N right right) +
    r * (N left right + N right left)

def Holds (S : Set Table) (a r : ℝ) : Prop := ∀ N ∈ S, N joint joint ≤ bound a r N

lemma start : Holds S a (a * (1-a)) := by
  intro N hN
  have h0 : N joint joint ≤ a * N left joint + (1-a) * N right joint := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    obtain ⟨Q, _, _, approx, hh⟩ := h.split N hN (N left joint - N right joint) ε hε
    refine approx.trans (add_le_add_left ?_ _)
    rcases hh with b | b <;>
      exact (b joint joint).trans_eq (by unfold weight; ring)
  unfold bound
  refine h0.trans ?_
  have h₁ := mul_le_mul_of_nonneg_left (h.row N hN left) h.nonneg
  have h₂ := mul_le_mul_of_nonneg_left (h.row N hN right) (sub_nonneg.mpr h.le)
  exact (add_le_add h₁ h₂).trans_eq (by ring)

lemma step {r} (hr : 0 ≤ r) (hs : r ≤ a * (1-a)) (H : Holds S a r) :
    Holds S a (r * (1 / 2)) := by
  intro N hN
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨Q, hQ, mono, approx, hh⟩ := h.split N hN
    ((N left left + N left right - N right left - N right right) / 2) ε hε
  have hb : Q left right + Q right left ≤
      (N left right + N right left + N left left + N right right) / 2 := by
    rcases hh with b | b
    · refine (add_le_add (b left right) (mono right left)).trans_eq ?_
      unfold weight; ring
    · refine (add_le_add (mono left right) (b right left)).trans_eq ?_
      unfold weight; ring
  refine approx.trans (add_le_add_left ((H Q hQ).trans ?_) _)
  have hl : 0 ≤ a-r := by linarith [sq_nonneg a]
  have hh' : 0 ≤ 1-a-r := by linarith [sq_nonneg (1-a)]
  unfold bound
  exact (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left (mono left left) hl)
    (mul_le_mul_of_nonneg_left (mono right right) hh'))
    (mul_le_mul_of_nonneg_left hb hr)).trans_eq (by ring)

lemma iter (n : ℕ) : Holds S a (a * (1-a) * (1 / 2)^n) := by
  induction n with
  | zero => simpa using h.start
  | succ n ih =>
    rw [pow_succ, ← mul_assoc]
    have ht := mul_nonneg h.nonneg (sub_nonneg.mpr h.le)
    exact h.step (mul_nonneg ht (by positivity))
      (mul_le_of_le_one_right ht (pow_le_one₀ (by norm_num) (by norm_num))) ih

open Filter Topology in
public lemma convex {N} (hN : N ∈ S) :
    N joint joint ≤ a * N left left + (1-a) * N right right := by
  have ht : Tendsto (fun n : ℕ => a * (1-a) * (1 / 2)^n) atTop (𝓝 0) := by
    simpa using Tendsto.const_mul (a * (1-a))
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num))
  have hc : Continuous (fun r => bound a r N) := by unfold bound; fun_prop
  have hh : N joint joint ≤ bound a 0 N :=
    ge_of_tendsto' ((hc.tendsto 0).comp ht) (fun n => h.iter n N hN)
  simpa [bound] using hh

end Splits
end OAI.NumberTheory.Langlands.Tensor.Placement

/-! # The step adding a moving leg -/

namespace OAI.NumberTheory.Langlands.Tensor.Placement
open Config

variable {X K Y I α : Type} [Field K] [Finite I] [Finite α]
variable {p : Price X K} {τ : Tariff K}

@[expose] public def Convex (a : ℝ) (f : Config → WithBot ℝ) : Prop :=
  f joint ≤ ↑a * f left + ↑(1-a : ℝ) * f right

@[expose] public def Good (p : Price X K) (a : ℝ) (ρ : Config → Y → X) : Prop :=
  ∀ {α} [Finite α] (A : Format Y α) (t : α → K),
    Convex a (fun j => p.eval (A.map (ρ j)) t)

public structure Scene (p : Price X K) (τ : Tariff K) (a : ℝ)
    (P : Config → X) (ρ : Config → Y → X) : Prop extends Rules p τ where
  h0 : 0 ≤ a
  h1 : a ≤ 1
  left_gap (i) : p.gap τ (P i) (P left) = (1 - weight a i) * p.gap τ (P left) (P right)
  right_gap (i) : p.gap τ (P i) (P right) = weight a i * p.gap τ (P left) (P right)
  fixed (x : X) : ∃ y, ∀ j, ρ j y = x
  good : Good p a ρ

def val (p : Price X K) (P : Config → X) (ρ : Config → Y → X)
    (A : Format Y α) (t : I × α → K) (i j : Config) :=
  p.eval (leg (P i) (A.map (ρ j))) t

def Models (p : Price X K) (P : Config → X) (ρ : Config → Y → X)
    (N : Table) (s : Finset X) (r : ℝ) : Prop :=
  ∃ I α : Type, ∃ _ : Finite I, ∃ _ : Finite α,
    ∃ (A : Format Y α) (t : I × α → K) (b : ℝ),
      (A.map (ρ joint)).On s ∧ ∀ i j, val p P ρ A t i j = ↑(r * N i j + b)

def tables (p : Price X K) (P : Config → X) (ρ : Config → Y → X) : Set Table :=
  {N | ∃ s : Finset X, (∀ i, P i ∈ s) ∧ ∃ r > 0, Models p P ρ N s r}

variable {a : ℝ} {P : Config → X} {ρ : Config → Y → X} {N : Table}

namespace Scene
variable (h : Scene p τ a P ρ)
include h

lemma norm (A : Format Y α) (t : I × α → K)
    (hne : val p P ρ A t joint joint ≠ ⊥) {r} (hr : 0 < r) (b : ℝ) :
    ∃ N ∈ tables p P ρ, ∀ i j, val p P ρ A t i j = ↑(r * N i j + b) := by
  classical
  have hv (i j) : ∃ x : ℝ, val p P ρ A t i j = ↑(r*x+b) := by
    have : val p P ρ A t i j ≠ ⊥ := fun e => hne (h.bot_iff.mpr (h.bot_iff.mp e))
    obtain ⟨x,hx⟩ := WithBot.ne_bot_iff_exists.mp this
    exact ⟨(x-b) / r, by rw [mul_div_cancel₀ _ hr.ne', sub_add_cancel, hx]⟩
  choose N hN using hv
  let s := ({P left, P right, P joint} : Finset X) ∪ (A.map (ρ joint)).support
  refine ⟨N, ⟨s, ?_, r, hr, I, α, ‹_›, ‹_›, A, t, b,
    Format.on_iff.mpr Finset.subset_union_right, hN⟩, hN⟩
  intro i
  cases i <;> simp [s]

lemma double {s r} (hn : Models p P ρ N s r) : Models p P ρ N s (r*2) := by
  obtain ⟨I,α,fI,fα,A,t,b,hs,hv⟩ := hn
  let e : (I × I) × α × α ≃ (I × α) × I × α :=
    ⟨fun z => ((z.1.1,z.2.1),z.1.2,z.2.2), fun z => ((z.1.1,z.2.1),z.1.2,z.2.2),
      fun _ => rfl, fun _ => rfl⟩
  refine ⟨I × I, α × α, inferInstance, inferInstance, A.prod A,
    fun z => t (e z).1 * t (e z).2, b*2, ?_, fun i j => ?_⟩
  · exact fun _ hx _ _ y hy => ⟨hs hx _ _ y hy, hs hx _ _ y hy⟩
  · rw [show r * 2 * N i j + b * 2 = (r * N i j + b) + (r * N i j + b) by ring,
      WithBot.coe_add, ← hv]
    unfold val
    rw [← h.prod]
    refine p.eval_equiv e ?_ (fun _ => rfl)
    intro x u v
    simp [leg, e, Prod.ext_iff, forall_and]
    tauto

lemma amplify (hn : N ∈ tables p P ρ) {ε : ℝ} (he : 0 < ε) :
    ∃ s : Finset X, (∀ i, P i ∈ s) ∧ ∃ r > 0, p.width τ s * Real.log 2 ≤ r*ε ∧
      Models p P ρ N s r := by
  obtain ⟨s,hp,r,hr,H⟩ := hn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (p.width τ s * Real.log 2 / (r*ε))
    (by norm_num : (1 : ℝ) < 2)
  refine ⟨s,hp,r*2^n,by positivity,?_,?_⟩
  · exact ((div_lt_iff₀ (mul_pos hr he)).mp hn).le.trans_eq (by ring)
  · clear hn
    induction n with
    | zero => simpa using H
    | succ n ih => rw [pow_succ, ← mul_assoc]; exact h.double ih

omit h [Finite I] [Finite α] in
public lemma map_leg (f : Y → X) (y : Y) (A : Format Y α) :
    (leg (I := I) y A).map f = leg (f y) (A.map f) := by
  ext
  simp [leg, forall_and]
  grind

omit h [Finite I] [Finite α] in
lemma leg_on {x} {s} {A : Format X α} (hx : x ∈ s) (hA : A.On s) :
    (leg (I := I) x A).On s := by
  intro y hy b b'
  have : y ≠ x := by rintro rfl; exact hy hx
  simp [leg, this, hA hy]

lemma weight_range (i : Config) : 0 ≤ weight a i ∧ weight a i ≤ 1 := by
  cases i <;> simp [weight, h.h0, h.h1]

lemma pick (A : Format Y α) (t : I × α → K)
    {s : Finset X} (hp : ∀ i, P i ∈ s) (hs : (A.map (ρ joint)).On s) (c : ℝ) :
    let N := val p P ρ A t
    ∃ β : Type, ∃ _ : Finite β, ∃ (B : Format Y β) (u : I × β → K) (k : ℝ),
      let Q := val p P ρ B u
      (∀ i j, Q i j ≤ N i j + ↑k) ∧
      N joint joint + ↑k ≤ Q joint joint + ↑(p.width τ s * Real.log 2) ∧
      ((∀ i j, Q i j ≤ N right j + ↑(k + weight a i * c)) ∨
        (∀ i j, Q i j ≤ N left j + ↑(k + (1 - weight a i) * (-c)))) := by
  intro N
  let := Fintype.ofFinite I
  let d := p.gap τ (P left) (P right)
  obtain ⟨S⟩ := exists_split I d c
  let k := d * dim S.R
  obtain ⟨l,hl⟩ := h.fixed (P left)
  obtain ⟨r,hr⟩ := h.fixed (P right)
  let B : Format Y (S.R × S.R × α) := leg l (leg r A)
  have map (j) : B.map (ρ j) = leg (P left) (leg (P right) (A.map (ρ j))) := by
    simp [B, map_leg, hl, hr]
  let C := route S.C t
  let D := swap (route S.D t)
  let q := val (I := I) p P ρ B
  have fold : N joint joint + ↑k ≤
      max (q C joint joint) (q D joint joint) + ↑(p.width τ s * Real.log 2) := by
    unfold q val
    rw [map]
    refine (h.route_cost S (P joint) (P left) (P right) (A.map (ρ joint)) t).symm.le.trans ?_
    exact h.fold s ⟨_,hp joint⟩ _ (leg_on (hp _) (leg_on (hp _) (leg_on (hp _) hs))) C D
  refine ⟨_,?_, B,?_⟩
  · infer_instance
  rcases max_choice (q C joint joint) (q D joint joint) with e | e <;> rw [e] at fold
  · have b (i j) : q C i j ≤ N i j + ↑k ∧
        q C i j ≤ N right j + ↑(k + weight a i * c) := by
      unfold q val
      rw [map]
      exact h.route_bounds _ _ _ (h.weight_range i).1 (h.left_gap i)
        (h.right_gap i) _ S.C S.plus t
    exact ⟨C,k,fun i j => (b i j).1,fold,.inl fun i j => (b i j).2⟩
  · have b (i j) : q D i j ≤ N i j + ↑k ∧
        q D i j ≤ N left j + ↑(k + (1 - weight a i) * (-c)) := by
      unfold q D val
      rw [map, Rules.eval_swap]
      refine h.route_bounds _ _ _ (sub_nonneg.mpr (h.weight_range i).2) ?_
        (h.left_gap i) _ S.D S.minus t
      rw [sub_sub_cancel]
      exact h.right_gap i
    exact ⟨D,k,fun i j => (b i j).1,fold,.inr fun i j => (b i j).2⟩

lemma row (hn : N ∈ tables p P ρ) (i) :
    N i joint ≤ a * N i left + (1-a) * N i right := by
  obtain ⟨_,_,r,hr,I,α,fI,fα,A,t,b,_,hv⟩ := hn
  obtain ⟨y,hy⟩ := h.fixed (P i)
  have H := h.good (leg y A) t
  unfold Convex at H
  unfold val at hv
  simp only [map_leg,hy,hv,← WithBot.coe_mul,← WithBot.coe_add,WithBot.coe_le_coe] at H
  apply le_of_mul_le_mul_left _ hr
  linarith

lemma splits : Splits (tables p P ρ) a := by
  refine ⟨h.h0,h.h1,fun N => h.row,?_⟩
  intro N hn c ε he
  obtain ⟨s,hp,r,hr,hε,I,α,fI,fα,A,t,b,hs,hv⟩ := h.amplify hn he
  obtain ⟨β,fβ,B,u,k,hmono,happrox,alt⟩ := h.pick A t hp hs (r*c)
  rw [hv, ← WithBot.coe_add] at happrox
  have ne : val p P ρ B u joint joint ≠ ⊥ := by
    intro e
    rw [e, WithBot.bot_add] at happrox
    exact WithBot.coe_ne_bot (le_bot_iff.mp happrox)
  obtain ⟨Q,hQ,hq⟩ := h.norm B u ne hr (b+k)
  simp only [hv,hq,← WithBot.coe_add,WithBot.coe_le_coe] at hmono happrox alt
  refine ⟨Q,hQ,?_,?_,?_⟩
  · intro i j
    apply le_of_mul_le_mul_left _ hr
    linarith only [hmono i j]
  · apply le_of_mul_le_mul_left _ hr
    linarith only [hε,happrox]
  · refine alt.imp (fun h₀ i j => ?_) (fun h₀ i j => ?_) <;>
      apply le_of_mul_le_mul_left _ hr <;>
      linarith only [h₀ i j]

public lemma convex (A : Format Y α) (t : I × α → K) :
    Convex a (fun i => p.eval (leg (P i) (A.map (ρ i))) t) := by
  change val p P ρ A t joint joint ≤
    ↑a * val p P ρ A t left left + ↑(1-a : ℝ) * val p P ρ A t right right
  by_cases e : val p P ρ A t joint joint = ⊥
  · exact e.trans_le bot_le
  obtain ⟨N,hn,hv⟩ := h.norm A t e zero_lt_one 0
  simp only [hv, one_mul, add_zero, ← WithBot.coe_mul, ← WithBot.coe_add, WithBot.coe_le_coe]
  exact h.splits.convex hn

end Scene
end OAI.NumberTheory.Langlands.Tensor.Placement

/-! # Induction on the moving legs -/

namespace OAI.NumberTheory.Langlands.Tensor.Placement
open Config

variable {X Y K α : Type} [Field K] {p : Price X K} {τ : Tariff K}

/-- A leg can be singled out, after padding. -/
@[expose] public def Singled (p : Price X K) : Prop :=
  ∀ {Y α} [Finite α] (A : Format Y α) (t : α → K) (y : Y),
    ∃ I β : Type, ∃ _ : Finite I, ∃ _ : Finite β, ∃ (B : Format Y β) (u : I × β → K),
      y ∉ B.support ∧ ∀ f : Y → X, p.eval (A.map f) t = p.eval ((leg y B).map f) u

lemma map_congr (A : Format Y α) {f g : Y → X} (h : ∀ y ∈ A.support, f y = g y) :
    A.map f = A.map g := by
  ext x a b
  change (∀ y, f y = x → A.eqAt y a b) ↔ ∀ y, g y = x → A.eqAt y a b
  refine forall_congr' fun y => ?_
  by_cases hy : y ∈ A.support
  · rw [h y hy]
  · simp [A.on_support hy]

lemma good_const (a) (f : Y → X) : Good p a (fun _ => f) := by
  intro α _ A t
  change p.eval (A.map f) t ≤ _
  dsimp
  induction p.eval (A.map f) t with
  | bot => exact bot_le
  | coe x =>
    rw [← WithBot.coe_mul, ← WithBot.coe_mul, ← WithBot.coe_add]
    exact (congrArg _ (by ring)).le

open Classical in
def clip (x y z : Y → X) (s : Finset Y) (i : Config) : Y ⊕ X → X :=
  Sum.elim (fun j => if j ∈ s then
      match i with
      | left => x j
      | right => y j
      | joint => z j
    else x j) id

variable (h : Rules p τ) (sp : Singled p) (x y z : Y → X) {a : ℝ}
  (h0 : 0 ≤ a) (h1 : a ≤ 1)
  (hx : ∀ i, p.gap τ (x i) (z i) = (1-a) * p.gap τ (x i) (y i))
  (hy : ∀ i, p.gap τ (z i) (y i) = a * p.gap τ (x i) (y i))

include h sp h0 h1 hx hy in
lemma good_clip (s : Finset Y) : Good p a (clip x y z s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [show clip x y z ∅ = fun _ => Sum.elim x id from by
      funext i u
      cases u <;> simp [clip]]
    exact good_const _ _
  | @insert j s _ ih =>
    let P := fun i => clip x y z (insert j s) i (.inl j)
    have scene : Scene p τ a P (clip x y z s) := by
      refine ⟨h,h0,h1,?_,?_,fun v => ⟨.inr v, fun _ => rfl⟩,ih⟩
      · rintro (_ | _ | _) <;> simp [P,clip,weight,h.same]
        · exact h.symm _ _
        · rw [h.symm,hx]
      · rintro (_ | _ | _) <;> simp [P,clip,weight,h.same,hy]
    intro α _ A t
    obtain ⟨I,β,fi,fb,B,u,hB,he⟩ := sp A t (.inl j)
    have k (i) : B.map (clip x y z (insert j s) i) = B.map (clip x y z s i) := by
      apply map_congr
      rintro (l|l) hl
      · have : l ≠ j := by rintro rfl; exact hB hl
        simp [clip,this]
      · rfl
    simp only [he,Scene.map_leg,k]
    exact scene.convex B u

include h sp h0 h1 hx hy in
public theorem convex [Finite α] (A : Format Y α) (t : α → K) :
    p.eval (A.map z) t ≤ ↑a * p.eval (A.map x) t + ↑(1-a : ℝ) * p.eval (A.map y) t := by
  have H := good_clip h sp x y z h0 h1 hx hy A.support (A.map Sum.inl) t
  unfold Convex at H
  have k (i : Config) :
      (A.map Sum.inl).map (clip x y z A.support i) =
        A.map (match i with | left => x | right => y | joint => z) := by
    refine Eq.trans (b := A.map (clip x y z A.support i ∘ Sum.inl)) ?_ (map_congr _ ?_)
    · ext v c d
      simp
    · intro j hj
      cases i <;> simp [clip,hj]
  simpa only [k] using H

end OAI.NumberTheory.Langlands.Tensor.Placement
