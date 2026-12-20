module

public import OAI.NumberTheory.RankCircuits.Leaf.RV

/-!
# Channel definitions and total variation toolkit
-/

@[expose] public section

noncomputable section
open scoped Classical

namespace OAI.NumberTheory.RankCircuits.Leaf

/-- Bundled kernel, with output alphabet explicit. -/
structure Channel (P : Type) where
  Out : Type
  [finite : Finite Out]
  k : P → Prob Out

attribute [instance] Channel.finite

variable {P Q A B : Type}

namespace Channel

def delta [Finite A] (X : P → A) : Channel P :=
  ⟨A, fun p => Prob.point (X p)⟩

def pull (K : Channel P) (S : Q → P) : Channel Q :=
  ⟨K.Out, fun q => K.k (S q)⟩

def prod (K L : Channel P) : Channel P :=
  ⟨K.Out × L.Out, fun p => (K.k p).prod (L.k p)⟩

def map (K : Channel P) [Finite A] (f : K.Out → A) : Channel P :=
  ⟨A, fun p => (K.k p).map f⟩

/-- Equivalence up to bijective output relabeling. -/
def Equ (K L : Channel P) : Prop :=
  ∃ e : K.Out ≃ L.Out, ∀ p, (K.k p).map e = L.k p

end Channel

/-- Input-averaged total variation. -/
def TV [Finite P] [Nonempty P] (K L : P → Prob A) : ℝ :=
  (unif P).avg fun p => (K p).tv (L p)

namespace Prob
variable (p q : Prob A)

theorem tv_le {c : ℝ} (h : ∀ s, p.event s - q.event s ≤ c) :
    p.tv q ≤ c :=
  h _

theorem tv_le_one : p.tv q ≤ 1 :=
  (sub_le_self _ (q.event_nonneg _)).trans (p.event_le_one _)

@[simp] theorem tv_self : p.tv p = 0 := sub_self _

variable [Finite A]

/-- Total variation controls performance of any [0,1]-valued test. -/
theorem test {f : A → ℝ} (h : ∀ x, f x ∈ Set.Icc 0 1) :
    p.avg f - q.avg f ≤ p.tv q := by
  let := Fintype.ofFinite A
  unfold tv event
  simp only [avg_eq_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro x _
  rw [← sub_mul, ← sub_mul]
  split
  · rename_i hx
    exact mul_le_mul_of_nonneg_left (h x).2 (sub_nonneg.mpr hx)
  · rename_i hx
    exact mul_le_mul_of_nonpos_left (h x).1 (sub_nonpos.mpr (not_le.mp hx).le)

theorem tv_nonneg : 0 ≤ p.tv q := by
  simpa using p.test q (f := fun _ => 0) (fun _ => ⟨le_rfl, zero_le_one⟩)

theorem event_le (s : A → Prop) : p.event s - q.event s ≤ p.tv q :=
  p.test q (fun x => by split <;> constructor <;> norm_num)

theorem tv_triangle (r : Prob A) : p.tv r ≤ p.tv q + q.tv r := by
  apply tv_le
  intro s
  rw [← sub_add_sub_cancel (p.event s) (q.event s) (r.event s)]
  exact add_le_add (p.event_le q s) (q.event_le r s)

omit [Finite A] in
theorem event_not (s : A → Prop) : p.event (fun x => ¬ s x) = 1 - p.event s := by
  unfold event
  rw [eq_sub_iff_add_eq, ← p.avg_add]
  apply Eq.trans _ (p.avg_const 1)
  exact p.avg_congr (fun x => by by_cases h : s x <;> simp [h])

theorem tv_comm : p.tv q = q.tv p := by
  have aux (p q : Prob A) : p.tv q ≤ q.tv p := by
    apply tv_le
    intro s
    have := q.event_le p (fun x => ¬s x)
    rwa [event_not, event_not, sub_sub_sub_cancel_left] at this
  exact le_antisymm (aux p q) (aux q p)

theorem tv_map (f : A → B) : (p.map f).tv (q.map f) ≤ p.tv q :=
  tv_le _ _ fun s => p.event_le q (fun x => s (f x))

theorem tv_equiv [Finite B] (e : A ≃ B) :
    (p.map e).tv (q.map e) = p.tv q := by
  apply le_antisymm (tv_map ..)
  simpa using tv_map (p.map e) (q.map e) e.symm

omit [Finite A] in
theorem event_prod (r : Prob B) (s : A × B → Prop) :
    (p.prod r).event s = p.avg (fun x => r.event (fun y => s (x,y))) := rfl

theorem tv_prod [Finite B] (r t : Prob B) :
    (p.prod r).tv (q.prod t) ≤ p.tv q + r.tv t := by
  apply tv_le
  intro s
  rw [← sub_add_sub_cancel _ ((q.prod r).event s), event_prod, event_prod, event_prod]
  apply add_le_add (p.test q fun x => ⟨event_nonneg .., event_le_one ..⟩)
  rw [← avg_sub]
  exact q.avg_le fun x => r.event_le t _

/-- TV bound by likelihood-ratio defect on a good set plus failure probability. -/
theorem tv_le_bad (bad : A → Prop) {ε : ℝ} (hε : 0 ≤ ε)
    (hg : ∀ x, ¬bad x → (1-ε)*p.mass x ≤ q.mass x) :
    p.tv q ≤ ε + p.event bad := by
  apply tv_le
  intro s
  let := Fintype.ofFinite A
  calc p.event s - q.event s ≤ p.avg (fun x => ε + if bad x then 1 else 0) := by
        unfold event
        rw [avg_eq_sum, avg_eq_sum, avg_eq_sum, ← Finset.sum_sub_distrib]
        apply Finset.sum_le_sum
        intro x _
        rw [← sub_mul, mul_add]
        have := mul_nonneg (p.mass_nonneg x) hε
        by_cases hb : bad x
        · rw [ite_eq_left hb]
          split <;> linarith [p.mass_nonneg x, q.mass_nonneg x]
        · rw [ite_eq_right hb]
          split <;> linarith [hg x hb]
       _ = _ := by rw [avg_add, avg_const, event]

end Prob

section

variable [Finite P] [Nonempty P] (K L : P → Prob A)

@[simp] theorem TV_self : TV K K = 0 := by
  simp [TV]

theorem TV_le_one : TV K L ≤ 1 := (unif P).avg_le fun _ => Prob.tv_le_one ..

variable [Finite A]

theorem TV_nonneg : 0 ≤ TV K L := (unif P).le_avg fun _ => Prob.tv_nonneg ..

theorem TV_comm : TV K L = TV L K := (unif P).avg_congr fun _ => Prob.tv_comm ..

theorem TV_triangle (R : P → Prob A) : TV K R ≤ TV K L + TV L R := by
  unfold TV
  rw [← Prob.avg_add]
  exact (unif P).avg_mono fun _ => Prob.tv_triangle ..

theorem TV_map (f : P → A → B) :
    TV (fun p => (K p).map (f p)) (fun p => (L p).map (f p)) ≤ TV K L :=
  (unif P).avg_mono fun _ => Prob.tv_map ..

theorem TV_prod [Finite B] (R T : P → Prob B) :
    TV (fun p => (K p).prod (R p)) (fun p => (L p).prod (T p)) ≤ TV K L + TV R T := by
  unfold TV
  rw [← Prob.avg_add]
  exact (unif P).avg_mono fun _ => Prob.tv_prod ..

end

end OAI.NumberTheory.RankCircuits.Leaf
