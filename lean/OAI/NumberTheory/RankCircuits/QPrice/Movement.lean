module

public import OAI.NumberTheory.RankCircuits.QPrice.Diagonal
public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Movement

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.QPrice

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

open Layout (atom)

variable {I X Y : Type} [Finite X] [Finite Y]

lemma via_wire (L : Layout S Y) (T : X × Y → K) (a b : S) :
    p.val ((atom b X).prod L) T ≤
      p.val ((atom a X).prod L) T + p.val (Layout.wire a b X) (wire X K) := by
  classical
  cases nonempty_fintype X
  rw [← p.val_tmul]
  exact p.val_le_of_pull_contract (atom a X)
    (fun q => ((q.2,q.1.2),(q.2,q.1.1))) (fun _ => 1)
    (fun _ _ _ h => ⟨⟨h.2,h.1.2⟩,h.2,h.1.1⟩)
    (by rintro ⟨⟨_,_⟩,_⟩ ⟨⟨_,_⟩,_⟩; simp; aesop) (Layout.pure_const ..) (by simp)
    (fun _ => by simp [wire])

lemma real_on_comap (L : Layout S X) (e : Y ≃ X) (T : Y → K) :
    p.real (L.comap e) T = p.real L (T ∘ e.symm) := by
  simpa [Function.comp_def] using p.real_comap L (T ∘ e.symm) e

private lemma log_card_nonneg (X : Type) : 0 ≤ Real.log (Nat.card X) := by
  by_cases h : Nat.card X = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

lemma move_leg_left (L : Layout S Y) (T : X × Y → K) (a b : S) :
    |p.real ((atom a X).prod L) T - p.real ((atom b X).prod L) T| ≤
      p.dist a b * Real.log (Nat.card X) := by
  by_cases hT : T = 0
  · rw [hT, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.dist_nonneg ..) (log_card_nonneg _)
  have : Nonempty X := ⟨(Function.ne_iff.mp hT).choose.1⟩
  have h (c d : S) :
      p.real ((atom d X).prod L) T - p.real ((atom c X).prod L) T ≤
      p.dist c d * Real.log (Nat.card X) := by
    rw [sub_le_iff_le_add', ← WithBot.coe_le_coe, WithBot.coe_add, ← p.val_eq_real _ hT,
      ← p.val_eq_real _ hT, ← p.val_wire]
    exact p.via_wire L T c d
  exact abs_sub_le_iff.mpr ⟨by rw [p.dist_comm]; exact h .., h ..⟩

lemma move_leg (L : Layout S X) (T : X × Y → K) (a b : S) :
    |p.real (L.prod (atom a Y)) T - p.real (L.prod (atom b Y)) T| ≤
      p.dist a b * Real.log (Nat.card Y) := by
  have h c : L.prod (atom c Y) = ((atom c Y).prod L).comap (Equiv.prodComm ..) := by
    ext; exact and_comm
  rw [h, p.real_on_comap, h, p.real_on_comap]
  exact p.move_leg_left ..

lemma move_one (L : Layout I X) (T : X → K) (f g : I → S) (i : I)
    (h : ∀ j ≠ i, f j = g j) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      p.dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
  cases isEmpty_or_nonempty X with
  | inl hX =>
    rw [show T = 0 from funext fun x => isEmptyElim x, p.real_zero, p.real_zero, sub_self, abs_zero]
    exact mul_nonneg (p.dist_nonneg ..) (log_card_nonneg _)
  | inr hX =>
    obtain ⟨A,Y,_,_,_,R,e,hA,hR,hL⟩ := L.exists_split i
    rw [hA, hL]
    have hfg : R.map f = R.map g :=
      R.map_congr fun j hj => h j (ne_of_mem_of_not_mem hj hR)
    simp only [Layout.map_comap, Layout.map_prod, Layout.map_atom, p.real_on_comap, hfg]
    exact p.move_leg_left ..

lemma move_on (L : Layout I X) (T : X → K) (f g : I → S) (s : Finset I)
    (h : ∀ i ∈ L.supp, i ∉ s → f i = g i) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ s, p.dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty =>
    rw [L.map_congr (fun i hi => h i hi (by simp)), sub_self, abs_zero, Finset.sum_empty]
  | @insert i s hi ih =>
    let k := Function.update f i (g i)
    have ki : k i = g i := Function.update_self ..
    have ko : ∀ j ≠ i, f j = k j := fun _ h => (Function.update_of_ne h ..).symm
    have h' : ∀ j ∈ L.supp, j ∉ s → k j = g j := by
      intro j hj hn
      obtain rfl|hne := eq_or_ne j i
      · exact ki
      rw [← ko _ hne]
      exact h _ hj (by simpa [hne])
    rw [Finset.sum_insert hi]
    refine (abs_sub_le _ (p.real (L.map k) T) _).trans (add_le_add ?_ ?_)
    · rw [← ki]; exact p.move_one L T f k i ko
    · exact (ih k h').trans_eq (Finset.sum_congr rfl fun j hj =>
        by rw [← ko _ (ne_of_mem_of_not_mem hj hi)])

/-- Movement cost over all legs. -/
lemma move (L : Layout I X) (T : X → K) (f g : I → S) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤
      ∑ i ∈ L.finite_supp.toFinset, p.dist (f i) (g i) * Real.log (Nat.card (L.Leg i)) :=
  p.move_on L T f g _ fun _ hi hn =>
    (hn (L.finite_supp.mem_toFinset.mpr hi)).elim

/-- Uniform movement cost. -/
lemma move_le (L : Layout I X) (T : X → K) (f g : I → S)
    {d : ℝ} (hd : ∀ i ∈ L.supp, p.dist (f i) (g i) ≤ d) :
    |p.real (L.map f) T - p.real (L.map g) T| ≤ d * Real.log (Nat.card X) := by
  rw [← L.sum_log_card_leg, Finset.mul_sum]
  exact (p.move ..).trans <| Finset.sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_right (hd i (by simpa using hi)) (log_card_nonneg _)

open View (push)

variable [DecidableEq S]

lemma width_insert (s : Finset S) {a : S} (ha : a ∈ s) (b : S) :
    p.width (insert b s) ≤ p.width s + p.dist a b := by
  let L := Layout.shared (Subtype.val : s → S) Bool
  let f (i : Bool) := (i, fun _ : s => i)
  have h x : p.val ((atom x Bool).prod L) (push f (fun _ => 1)) =
      ↑(p.width (insert x s) * Real.log (Fintype.card Bool)) := by
    refine p.val_uniform (by simp) f ?_
    intro y i j
    constructor
    · intro r hy
      rcases Finset.mem_insert.mp hy with e | hs
      · exact r.1 e
      · exact r.2 ⟨y,hs⟩ rfl
    · intro e
      exact ⟨fun hy => e (Finset.mem_insert.mpr (.inl hy)), fun i h =>
        e (Finset.mem_insert.mpr (.inr (h.symm ▸ i.property)))⟩
  have w := p.via_wire L (push f (fun _ => 1)) a b
  rw [h, h, Finset.insert_eq_of_mem ha, p.val_wire, Nat.card_eq_fintype_card,
    ← WithBot.coe_add, WithBot.coe_le_coe, ← add_mul,
    mul_le_mul_iff_of_pos_right (Real.log_pos (by simp))] at w
  exact w

omit [DecidableEq S] in
lemma dist_triangle (a b c : S) : p.dist a c ≤ p.dist a b + p.dist b c := by
  classical
  rw [dist_eq _ a c, dist_eq _ a b]
  refine (p.width_mono ?_).trans (p.width_insert {a,b} (by simp : b ∈ _) c)
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  tauto

omit [DecidableEq S] in
lemma width_le_star (a : S) (s : Finset S) :
    p.width s ≤ p.dist a a + ∑ b ∈ s, p.dist a b := by
  classical
  refine (p.width_mono (Finset.subset_insert a s)).trans ?_
  induction s using Finset.induction_on with
  | empty => simp [dist_eq]
  | insert b s hb ih =>
    rw [Finset.insert_comm, Finset.sum_insert hb, add_comm (p.dist a b), ← add_assoc]
    exact (p.width_insert _ (Finset.mem_insert_self ..) _).trans (add_le_add ih le_rfl)

end OAI.NumberTheory.RankCircuits.QPrice
