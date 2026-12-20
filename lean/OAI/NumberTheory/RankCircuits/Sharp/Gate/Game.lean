module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Boxes
public import OAI.NumberTheory.RankCircuits.Cash.L

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

/-- A test of signals on Ω, evaluating to forward, rooted elements
of a spectral ring. -/
structure Watch (K : Type) [Field K] (Ω : Type) where
  R : Stage K
  e : (Ω → K) →ₐ[K] R.A
  pos x : R.Pos (e x)
  root x : R.Rooted (e x)

/-- Finite programs, which can expend resources to constrain the set
of possible tests. -/
structure Game (K : Type) [Field K] where
  Ω : Type
  State : Type 1
  sees : State → Set (Watch K Ω)
  Step : State → State → ℝ → Prop
  narrower {s t c} : Step s t c → sees t ⊆ sees s
  refl s : Step s s 0
  mono {s t b c} : Step s t b → b ≤ c → Step s t c
  add {s t u b c} : Step s t b → Step t u c → Step s u (b+c)

open Real

namespace Game

variable {K : Type} [Field K] {G : Game K}

abbrev Signal (G : Game K) := G.Ω → K

abbrev Scope (G : Game K) := Set (Watch K G.Ω)

/-- A task solvable at cost `c`.
The desired predicate on the final scope is understood to be
persistent (passes to smaller scopes); we include this requirement
in the definition. -/
def Win (G : Game K) (c : ℝ) (P : G.Scope → Prop) :=
  ∀ s : G.State, ∃ t : G.State, G.Step s t c ∧ ∀ U ⊆ G.sees t, P U

/-- Budget exp(−g). -/
def Get (G : Game K) (g : ℝ) := G.Win (exp (-g))

variable {P Q : G.Scope → Prop} {a b c : ℝ}

namespace Win

lemma pure (hc : 0 ≤ c) (h : ∀ U, P U) : G.Win c P :=
  fun s => ⟨s,G.mono (G.refl s) hc,fun U _ => h U⟩

lemma weaken (h : G.Win a P) (e : a ≤ b) : G.Win b P := by
  intro s
  obtain ⟨t,k,u⟩ := h s
  exact ⟨t,G.mono k e,u⟩

lemma map (h : G.Win a P) (f : ∀ U, P U → Q U) : G.Win a Q := by
  intro s
  obtain ⟨t,k,u⟩ := h s
  exact ⟨t,k,fun V hv => f V (u V hv)⟩

lemma bind (h : G.Win a P) (e : a+b ≤ c)
    (f : ∀ U, P U → G.Win b (fun V => V ⊆ U → Q V)) :
    G.Win c Q := by
  intro s
  obtain ⟨t,k,u⟩ := h s
  obtain ⟨t',k',u'⟩ := f _ (u _ Set.Subset.rfl) t
  exact ⟨t',G.mono (G.add k k') e,fun V hv => u' V hv (hv.trans (G.narrower k'))⟩

lemma both (hp : G.Win a P) (hq : G.Win b Q) :
    G.Win (a+b) (fun U => P U ∧ Q U) := by
  intro s
  obtain ⟨t,k,u⟩ := hp s
  obtain ⟨t',k',u'⟩ := hq t
  exact ⟨t',G.add k k',fun V hv => ⟨u V (hv.trans (G.narrower k')),u' V hv⟩⟩

lemma batchOn {I : Type*} {cost : I → ℝ} {P : I → G.Scope → Prop} {s : Finset I}
    (h : ∀ i ∈ s, G.Win (cost i) (P i)) :
    G.Win (∑ i ∈ s, cost i) (fun U => ∀ i ∈ s, P i U) := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact pure le_rfl (by simp)
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    refine ((h i (by simp)).both (ih (fun j hj => h j (Finset.mem_insert_of_mem hj)))).map ?_
    intro U h j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact h.1
    · exact h.2 _ hj

lemma batch {I : Type*} [Fintype I] {cost : I → ℝ} {P : I → G.Scope → Prop}
    (h : ∀ i, G.Win (cost i) (P i)) :
    G.Win (∑ i, cost i) (fun U => ∀ i, P i U) :=
  (batchOn (fun i _ => h i)).map (fun _ f i => f i (Finset.mem_univ _))

end Win

namespace Get

lemma win (h : G.Get a P) : G.Win (exp (-a)) P := h

lemma pure (h : ∀ U, P U) : G.Get a P :=
  Win.pure (exp_pos _).le h

lemma map (h : G.Get a P) (f : ∀ U, P U → Q U) : G.Get a Q :=
  Win.map h f

lemma weaken (h : G.Get a P) (e : b ≤ a) : G.Get b P :=
  Win.weaken h (exp_le_exp.mpr (neg_le_neg e))

lemma use (h : G.Get a P) (e : b ≤ a) (f : ∀ U, P U → Q U) : G.Get b Q :=
  (h.weaken e).map f

lemma pair_cost (c : ℝ) : exp (-(c+1)) + exp (-(c+1)) ≤ exp (-c) := by
  rw [← two_mul]
  lcash

/-- Budgeted sequential composition. -/
lemma bind (h : G.Get a P) (e : c+1 ≤ a)
    (f : ∀ U, P U → G.Get (c+1) (fun V => V ⊆ U → Q V)) :
    G.Get c Q :=
  Win.bind (h.weaken e) (pair_cost _) f

lemma both (hp : G.Get a P) (hq : G.Get b Q) (e : c+1 ≤ a) (g : c+1 ≤ b) :
    G.Get c (fun U => P U ∧ Q U) :=
  Win.weaken (Win.both (hp.weaken e) (hq.weaken g)) (pair_cost _)

variable {I : Type*}

lemma batch_cost {n : ℕ} (h : n ≤ exp (a-b)) :
    n • exp (-a) ≤ exp (-b) := by
  rw [nsmul_eq_mul]
  lcash

lemma batchOn {P : I → G.Scope → Prop} {s : Finset I}
    (h : ∀ i ∈ s, G.Get a (P i)) (b : ℝ) (hc : s.card ≤ exp (a-b)) :
    G.Get b (fun U => ∀ i ∈ s, P i U) :=
  (Win.batchOn (fun i hi => (h i hi).win)).weaken
    (by rw [Finset.sum_const]; exact batch_cost hc)

lemma batch [Fintype I] {P : I → G.Scope → Prop}
    (h : ∀ i, G.Get a (P i)) (b : ℝ) (hc : Fintype.card I ≤ exp (a-b)) :
    G.Get b (fun U => ∀ i, P i U) :=
  (Win.batch (fun i => (h i).win)).weaken
    (by rw [Finset.sum_const]; exact batch_cost hc)

lemma pair {P : Bool → G.Scope → Prop} (h : ∀ i, G.Get a (P i)) :
    G.Get (a-1) (fun U => ∀ i, P i U) :=
  batch h _ (by rw [Fintype.card_bool]; lcash)

lemma fraction [Fintype I] {P : I → G.Scope → Prop} {c : I → ℝ}
    (hc : ∑ i, exp (-c i) ≤ 1) (h : ∀ i, G.Get (a+c i) (P i)) :
    G.Get a (fun U => ∀ i, P i U) := by
  apply (Win.batch (fun i => (h i).win)).weaken
  simp only [neg_add, exp_add, ← Finset.mul_sum]
  exact mul_le_of_le_one_right (exp_pos _).le hc

end Get

end Game

/-! ## Small signals -/

variable {K : Type} [Field K] {Ω : Type} {x y : Ω → K} {a b c : ℝ}

/-- Integer magnitude at most `exp w`. -/
def Integer (w : ℝ) (x : Ω → K) : Prop :=
  ∀ i, ∃ z : ℤ, x i = z ∧ |(z:ℝ)| ≤ exp w

namespace Integer

lemma mono (hx : Integer a x) (h : a ≤ b) : Integer b x := by
  intro i
  obtain ⟨z,e,g⟩ := hx i
  exact ⟨z,e,g.trans (exp_le_exp.mpr h)⟩

lemma zero : Integer a (0 : Ω → K) :=
  fun _ => ⟨0,by simp,by simpa using (exp_pos a).le⟩

lemma neg (hx : Integer a x) : Integer a (-x) := by
  intro i
  obtain ⟨z,e,g⟩ := hx i
  exact ⟨-z,by simp [e],by simpa⟩


lemma sub (hx : Integer a x) (hy : Integer a y) : Integer (a+1) (x-y) := by
  intro i
  obtain ⟨z,e,g⟩ := hx i
  obtain ⟨t,f,h⟩ := hy i
  refine ⟨z-t,by simp [e,f],?_⟩
  rw [Int.cast_sub,exp_add]
  cash [add_one_le_exp 1]

lemma mul (hx : Integer a x) (hy : Integer b y) : Integer (a+b) (x*y) := by
  intro i
  obtain ⟨z,e,g⟩ := hx i
  obtain ⟨t,f,h⟩ := hy i
  refine ⟨z*t,by simp [e,f],?_⟩
  rw [Int.cast_mul,abs_mul,exp_add]
  exact mul_le_mul g h (abs_nonneg _) (exp_pos _).le

lemma sum {I : Type*} {s : Finset I} {x : I → Ω → K} (h : ∀ i ∈ s, Integer a (x i))
    (b : ℝ) (hs : s.card ≤ exp (b-a)) :
    Integer b (∑ i ∈ s, x i) := by
  intro j
  choose! z hz hw using fun i hi => h i hi j
  refine ⟨∑ i ∈ s, z i, ?_,?_⟩
  · rw [Int.cast_sum,Finset.sum_apply]; exact Finset.sum_congr rfl hz
  rw [Int.cast_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans ((Finset.sum_le_sum hw).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  lcash only [hs]

lemma sum_bool {x : Bool → Ω → K} (h : ∀ i, Integer a (x i)) :
    Integer (a+1) (∑ i, x i) :=
  sum (fun i _ => h i) _ (by rw [Finset.card_univ,Fintype.card_bool]; lcash)

end Integer

/-- One-sided marker estimate at a test. -/
abbrev Watch.Slope (w : Watch K Ω) (l : Line) (a : ℝ) (x : Ω → K) :=
  w.R.Slope l a (w.e x)

namespace Game

/-- Primitive moves. -/
class Live (G : Game K) : Prop where
  compact {g : ℝ} {s : G.Signal} (hg : 1 ≤ g) (hs : Integer g s) (l : Line) :
    G.Get g (fun U => ∀ w ∈ U, w.Slope l (-exp (32*g)) s)
  split {g : ℝ} {s : G.Signal} (hg : 1 ≤ g) (hs : Integer g s) (l : Line) (t : ℝ) :
    G.Get g (fun U =>
      ∃ u v, u + v = s ∧
        Integer (32*g) u ∧ Integer (32*g) v ∧
        ∀ w ∈ U, w.Slope l (t + exp (-32*g)) u ∧ w.Slope (-l) (-t + exp (-32*g)) v)

end Game

end OAI.NumberTheory.RankCircuits.Sharp
