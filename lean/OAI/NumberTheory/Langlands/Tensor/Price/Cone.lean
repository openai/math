module

public import OAI.NumberTheory.Langlands.Tensor.GaugeBasic
public import OAI.NumberTheory.Langlands.Tensor.Price.Topology
public import OAI.NumberTheory.Langlands.Tensor.Wlog

/-!
# Compact cones of potentials

Here "cone" informally refers to closure under a max-plus operation.
Prices are kept normalized at the unit.
-/

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

open Filter Topology

variable {X K : Type} [Field K]

section
variable {α β : Type} [Finite α] [Finite β] {p q : Price X K}
variable {A : Format X α} {B : Format X β} {M : Matrix β α K} {c : WithBot ℝ}

/-- Operator cost bounds are contextual also in the sense of
`Increase`, simply by including extra spectators. -/
theorem CostLE.increase (h : p.CostLE A B M c) {γ} [Finite γ]
    (C : Format X γ) (t : α × γ → K) :
    p.Increase (Test.mk (A.prod C) t) (Test.mk (B.prod C) (act M t)) c := by
  intro z
  induction z using Test.ind with
  | @h δ _ D u =>
  let v : α × γ × δ → K := fun i => t (i.1, i.2.1) * u i.2.2
  have hin : Test.mk (A.prod (C.prod D)) v =
      Test.mk ((A.prod C).prod D) (outer t u) :=
    Test.mk_equiv (Equiv.prodAssoc ..).symm (fun _ _ _ => and_assoc) (fun _ => rfl)
  have hout : Test.mk (B.prod (C.prod D)) (act M v) =
      Test.mk ((B.prod C).prod D) (outer (act M t) u) := by
    apply Test.mk_equiv (Equiv.prodAssoc ..).symm (fun _ _ _ => and_assoc)
    rintro ⟨i,j,k⟩
    let := Fintype.ofFinite α
    simp [outer, act, v, finsum_eq_sum_of_fintype, Finset.sum_mul, mul_assoc]
  rw [Test.mk_mul, Test.mk_mul, ← hin, ← hout]
  exact h (C.prod D) v

theorem Inherits.cost (h : q.Inherits p) (hM : p.CostLE A B M c) :
    q.CostLE A B M c := by
  intro _ _ C t
  exact (h (hM.increase C t)).eval

end

theorem continuous_at_test (x : Test X K) : Continuous (fun p : Price X K => p x) :=
  continuous_apply x

theorem isClosed_increase (x y : Test X K) (a : WithBot ℝ) :
    IsClosed {p | Increase p x y a} := by
  unfold Increase
  rw [Set.ofPred_forall]
  exact isClosed_iInter fun _ =>
    isClosed_le (continuous_at_test _) ((continuous_at_test _).add continuous_const)

theorem isClosed_gauge (τ : Tariff K) (c : Finset X → ℝ) : IsClosed {p | Gauge p τ c} := by
  apply isClosed_iff_frequently.mpr
  intro p hp
  change p.Gauge τ c
  constructor
  · constructor
    intro α β _ _ x M γ _ C t
    exact le_of_tendsto_of_tendsto_of_frequently
      (continuous_eval _ _ |>.tendsto p)
      (((continuous_eval _ _).add continuous_const).tendsto p)
      (hp.mono fun _ h => h.matrix x M C t)
  · exact (isClosed_eq (continuous_at_test _) continuous_const).mem_of_frequently_of_tendsto
      (hp.mono fun _ h => h.unit) tendsto_id
  · intro α _ s hs A hA t u z
    exact le_of_tendsto_of_tendsto_of_frequently
      ((continuous_at_test _).tendsto p)
      ((((continuous_at_test _).max (continuous_at_test _)).add continuous_const).tendsto p)
      (hp.mono fun _ h => h.crude s hs A hA t u z)

theorem isCompact_gauge [Nonempty X] (τ : Tariff K) (c : Finset X → ℝ) :
    IsCompact {p | Gauge p τ c} := by
  choose b hb using Gauge.bounded τ c
  have : IsCompact {p : Price X K | ∀ x, p x ∈ Set.Icc ⊥ (b x)} :=
    isCompact_pi_infinite (fun _ => isCompact_Icc)
  exact this.of_isClosed_subset (isClosed_gauge ..) (fun p hp x => ⟨bot_le,hb x p hp⟩)

/-- q is the max of shifts of p with weights w. -/
structure IsMaxShift (q p : Price X K) {ι : Type} (z : ι → Test X K) (w : ι → ℝ) : Prop where
  le (i) (x) : p (x * z i) + ↑(w i) ≤ q x
  attained x : ∃ i, q x = p (x * z i) + ↑(w i)

structure Cone (S : Set (Price X K)) : Prop where
  compact : IsCompact S
  unit : ∀ {p}, p ∈ S → p 1 = 0
  bot : ∀ {p}, p ∈ S → ∀ {x}, p x = ⊥ ↔ x = 0
  maxShift : ∀ {p}, p ∈ S → ∀ {q} {ι : Type} {z : ι → Test X K} {w},
    IsMaxShift q p z w → q 1 = 0 → q ∈ S



theorem IsMaxShift.inherits {ι : Type} {p q : Price X K}
    {z : ι → Test X K} {w} (h : IsMaxShift q p z w) : q.Inherits p := by
  intro x y a hp b
  obtain ⟨i,e⟩ := h.attained (y * b)
  rw [e, mul_assoc]
  refine (add_le_add_left (hp _) _).trans ?_
  rw [add_right_comm, ← mul_assoc]
  exact add_le_add_left (h.le i _) _

theorem cone_gauge [Nonempty X] (τ : Tariff K) (c : Finset X → ℝ) :
    Cone {p | Gauge p τ c} where
  compact := isCompact_gauge ..
  unit hp := hp.unit
  bot hp := ⟨not_imp_not.mp hp.finite, fun h => h ▸ hp.zero⟩
  maxShift := by
    intro p hp q ι z w h hu
    change q.Gauge τ c
    refine ⟨⟨?_⟩,hu,?_⟩
    · intro _ _ _ _ x M
      exact h.inherits.cost (hp.matrix x M)
    · intro α _ s hs A hA t u b
      obtain ⟨i,e⟩ := h.attained (Test.mk A (t+u) * b)
      rw [e, mul_assoc]
      refine (add_le_add_left (hp.crude s hs A hA t u _) _).trans ?_
      rw [add_right_comm, ← max_add_add_right, ← mul_assoc, ← mul_assoc]
      exact add_le_add_left (max_le_max (h.le i _) (h.le i _)) _

namespace Cone

variable {S : Set (Price X K)}

theorem impose (hS : Cone S) (R : Test X K → Test X K → WithBot ℝ → Prop) :
    Cone (S ∩ {p | ∀ ⦃x y a⦄, R x y a → Increase p x y a}) where
  compact := by
    apply hS.compact.inter_right
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
      isClosed_iInter fun _ => isClosed_increase ..
  unit hp := hS.unit hp.1
  bot hp := hS.bot hp.1
  maxShift := by
    intro p hp q ι z w h hu
    exact ⟨hS.maxShift hp.1 h hu, fun _ _ _ hr => h.inherits (hp.2 hr)⟩

theorem impose_one (hS : Cone S) (x y : Test X K) (a : WithBot ℝ) :
    Cone (S ∩ {p | Increase p x y a}) where
  compact := hS.compact.inter_right (isClosed_increase ..)
  unit hp := hS.unit hp.1
  bot hp := hS.bot hp.1
  maxShift := by
    intro p hp q ι z w h hu
    exact ⟨hS.maxShift hp.1 h hu, h.inherits hp.2⟩

theorem normalize (hS : Cone S) {p} (hp : p ∈ S) {ι : Type} [Nonempty ι] [Finite ι]
    (z : ι → Test X K) (hz : ∀ i, z i ≠ 0) (w : ι → ℝ) :
    ∃ q ∈ S, ∃ c : ℝ, IsMaxShift q p z (fun i => w i - c) := by
  choose i hi using fun x => Finite.exists_max (fun i => p (x*z i) + ↑(w i))
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (mt (hS.bot hp).mp (hz (i 1)))
  let c := a + w (i 1)
  let q : Price X K := fun x => p (x*z (i x)) + ↑(w (i x) - c)
  have h : IsMaxShift q p z (fun j => w j - c) := by
    refine ⟨fun j x => ?_, fun x => ⟨i x, rfl⟩⟩
    simp only [q, sub_eq_add_neg, WithBot.coe_add, ← add_assoc]
    exact add_le_add_left (hi x j) _
  have hu : q 1 = 0 := by
    dsimp only [q, c]
    rw [one_mul, ← ha, ← WithBot.coe_add, ← WithBot.coe_zero]
    congr 1
    abel
  exact ⟨q,hS.maxShift hp h hu,c,h⟩

/-- In particular translates. -/
theorem shift (hS : Cone S) {p} (hp : p ∈ S) {z : Test X K} (hz : z ≠ 0) :
    ∃ q ∈ S, ∀ x, p (x*z) = p z + q x := by
  obtain ⟨q,hq,c,h⟩ := hS.normalize hp (fun _ : Unit => z) (fun _ => hz) (fun _ => 0)
  obtain ⟨_,e⟩ := h.attained 1
  rw [hS.unit hq, one_mul] at e
  refine ⟨q,hq,fun x => ?_⟩
  obtain ⟨_,f⟩ := h.attained x
  rw [f, add_left_comm, ← e, add_zero]


theorem bounded_gap (hS : Cone S) (hne : S.Nonempty) (x : Test X K) :
    ∃ C : ℝ, ∀ p ∈ S, ∀ q ∈ S, p x ≤ q x + ↑C := by
  by_cases hx : x = 0
  · exact ⟨0, fun p hp _ _ => ((hS.bot hp).mpr hx).trans_le bot_le⟩
  have hc : ContinuousOn (fun p : Price X K => p x) S := (continuous_at_test x).continuousOn
  obtain ⟨u,hu,hu'⟩ := hS.compact.exists_isMaxOn hne hc
  obtain ⟨l,hl,hl'⟩ := hS.compact.exists_isMinOn hne hc
  obtain ⟨a,ha⟩ := WithBot.ne_bot_iff_exists.mp (mt (hS.bot hl).mp hx)
  obtain ⟨b,hb⟩ := WithBot.ne_bot_iff_exists.mp (mt (hS.bot hu).mp hx)
  refine ⟨b-a, fun p hp q hq => (hu' hp).trans (le_trans ?_ (add_le_add_left (hl' hq) _))⟩
  change u x ≤ l x + ↑(b-a)
  rw [← ha, ← hb, ← WithBot.coe_add, add_sub_cancel]

end Cone
end OAI.NumberTheory.Langlands.Tensor.Price
