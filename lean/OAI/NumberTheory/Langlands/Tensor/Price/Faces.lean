module

public import OAI.NumberTheory.Langlands.Tensor.Price.Cone
import OAI.NumberTheory.Langlands.Tensor.Price.WeakLaw.Product

/-! # Extract additive prices preserving a whole submonoid -/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K : Type} [Field K]

theorem isClosed_mul : IsClosed {p : Price X K | ∀ x y, p (x*y) = p x + p y} := by
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_eq (continuous_at_test _) ((continuous_at_test _).add (continuous_at_test _))

theorem isClosed_inherits (p : Price X K) : IsClosed {q | Inherits q p} := by
  unfold Inherits
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_iInter fun _ => isClosed_increase ..

variable [Nonempty X] [UpgradeAPI] [GaugeAPI]
variable {p : Price X K} {τ c}

/-- Suppose on the image of a monoid our subadditive gauge is additive.
Then we can extract a weak price agreeing on that image. -/
theorem Gauge.preserve {M : Type*} [Monoid M]
    (hp : p.Gauge τ c) (ha : p.Subadd)
    (f : M →* Test X K) (hf : ∀ x y, p (f (x*y)) = p (f x) + p (f y)) :
    ∃ q : Price X K, q.WeakLaw τ ∧ q.Inherits p ∧ ∀ x, q (f x) = p (f x) := by
  -- Agreement on one test gives a closed face; agreement on products
  -- of nonzero tests gives simultaneous agreement on the factors.
  let T := {x : M // f x ≠ 0}
  let e : T := ⟨1,by simp⟩
  have : Nonempty T := ⟨e⟩
  let S (i : T) := {q : Price X K | q.Gauge τ c ∧ q.Inherits p ∧
    (∀ x y, q (x*y) = q x + q y) ∧ p (f i.1) ≤ q (f i.1)}
  have closed (i) : IsClosed (S i) :=
    (isClosed_gauge ..).inter ((isClosed_inherits _).inter
      (isClosed_mul.inter (isClosed_le continuous_const (continuous_at_test _))))
  have compact (i) := (isCompact_gauge τ c).of_isClosed_subset (closed i) (fun _ h => h.1)
  have exists_one (i) : (S i).Nonempty := by
    obtain ⟨a,he⟩ := WithBot.ne_bot_iff_exists.mp (hp.finite i.property)
    have hpow (n : ℕ) : (↑(n*a : ℝ) : WithBot ℝ) = p (f (i.1 ^ n)) := by
      induction n with
      | zero => simp [hp.unit]
      | succ n ih =>
        rw [pow_succ, hf, Nat.cast_succ, add_mul, one_mul, WithBot.coe_add, ih, he]
    obtain ⟨q,hq,g,inh,h⟩ := hp.separate one_ne_zero i.property (d := a) (fun n => by
      rw [one_pow, hp.unit, zero_add, hpow, map_pow])
    rw [g.unit, zero_add, he] at h
    exact ⟨q,g,inh,hq.mul,h⟩
  have dir : Directed (· ⊇ ·) S := by
    rintro ⟨x,hx⟩ ⟨y,hy⟩
    refine ⟨⟨x*y,(map_mul f x y).symm ▸ mul_ne_zero hx hy⟩, ?_, ?_⟩
    all_goals
      rintro q ⟨g,n,a,h⟩
      rw [hf, map_mul, a] at h
      refine ⟨g,n,a,?_⟩
    · exact (WithBot.add_le_add_iff_right (hp.finite hy)).mp
        (h.trans (add_le_add le_rfl (n.le g.unit ha _)))
    · exact (WithBot.add_le_add_iff_left (hp.finite hx)).mp
        (h.trans (add_le_add (n.le g.unit ha _) le_rfl))
  obtain ⟨q,hq⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    S dir exists_one compact closed
  rw [Set.mem_iInter] at hq
  obtain ⟨g,n,a,_⟩ := hq e
  refine ⟨q,g.weakLaw a,n,fun x => ?_⟩
  by_cases hx : f x = 0
  · rw [hx, g.zero, hp.zero]
  exact le_antisymm (n.le g.unit ha _) (hq ⟨x,hx⟩).2.2.2

end OAI.NumberTheory.Langlands.Tensor.Price
