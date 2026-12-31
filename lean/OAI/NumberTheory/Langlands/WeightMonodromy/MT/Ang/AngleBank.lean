module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.Laws
public import OAI.NumberTheory.Langlands.EN.Metric
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang.AngleLimit
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.EmSees
import OAI.NumberTheory.Langlands.BTMetric

/-!
# Extending a palette of true taps to a bank

Using the angular-meet construction.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang

open Analysis.Langlands.Square EN MeasureTheory Topology Filter

variable {G : Geo finiteKit} [Control G] [Split G] [EmMetricTheorem]

private lemma extend (A : AL) (s : Seed (Em G A)) :
    ∃ S : Profile → Em G A, ∀ p, Reg p → s.Lim p (S p) := by
  classical
  refine ⟨fun p => if h : Reg p then (s.exists_lim Em.isComplete_Icc h).choose else 0, ?_⟩
  intro p hp
  dsimp only
  rw [dite_eq_left hp]
  exact (s.exists_lim Em.isComplete_Icc hp).choose_spec

private lemma rank {A : AL} {s : Seed (Em G A)}
    (h : s.w = G.rate A.lab) (hc : ∀ c, s.F (fun _ => c) = Em.c G A c)
    {p} (hp : Reg p) {x} (hx : s.Lim p x) :
    rk x = s.w * ∫ a, p a ∂ω := by
  have e (c) := hx.dist_sq (Seed.Lim.single s (IsTap.const c))
  simp_rw [hc, ← Em.shift_origin] at e
  have h₀ := e 0
  have h₁ := e 1
  rw [shift_zero] at h₀
  rw [BTMetric.dist_shift_right_sq, h₀, Em.mass_eq, ← h, Em.rk_zero,
    D_anchor _ hp 1] at h₁
  linear_combination - h₁ / 2

private lemma cont {A : AL} {s : Seed (Em G A)}
    {S : Profile → Em G A} (hs : ∀ p, Reg p → s.Lim p (S p))
    {p} {q : ℕ → Profile} (hp : Reg p) (hq : ∀ n, Reg (q n))
    (h : Tendsto (fun n => ∫ a, (q n a - p a)^2 ∂ω) atTop (𝓝 0)) :
    Tendsto (fun n => S (q n)) atTop (𝓝 (S p)) := by
  have ht : Tendsto (fun n => dist (S (q n)) (S p)^2) atTop (𝓝 0) := by
    simp_rw [(hs _ (hq _)).dist_sq (hs _ hp),D]
    simpa using h.const_mul s.w
  rw [tendsto_iff_dist_tendsto_zero]
  simpa [Real.sqrt_sq dist_nonneg] using ht.sqrt

public theorem extend_bank (F : ∀ A : AL, Profile → Em G A)
    (phys : ∀ X, G.rate X = Real.log (Nat.card X))
    (const : ∀ A c, F A (fun _ => c) = Em.c G A c)
    (d : ∀ A, ∀ {p q}, IsTap p → IsTap q →
      dist (F A p) (F A q) ^ 2 = Real.log (Nat.card A) * ∫ x, (p x - q x)^2 ∂ω)
    (mono : ∀ A, ∀ {p q}, IsTap p → IsTap q → p ≤ q → F A p ≤ F A q)
    (add : ∀ A C : AL, ∀ {p}, IsTap p → ∀ f : A →+ C, Sees (F C p) (F A p).state f)
    (gate : ∀ A C : AL, ∀ {p}, IsTap p → ∀ e : Lab.Gate A.lab C.lab,
      push e (F A p).state = (F C p).state) :
    ∃ S, Bank.OK ⟨G,S⟩ ∧ ∀ A p, IsTap p → S A p = F A p := by
  let s (A) : Seed (Em G A) := ⟨Real.log (Nat.card A), F A, d A, mono A⟩
  choose S hs using fun A => extend A (s A)
  have e A p (h : IsTap p) : S A p = F A p :=
    (hs A p h.reg).unique (Seed.Lim.single (s A) h)
  have inf_eq A {p q} (hp : Reg p) (hq : Reg q) :
      S A (p ⊓ q) = S A p ⊓ S A q :=
    (hs A _ (hp.inf hq)).unique ((hs A _ hp).inf (hs A _ hq))
  have maps (A C : AL) {p} (hp : Reg p) (f : A →+ C) :
      Sees (S C p) (S A p).state f := by
    refine reg_induction (fun p => Sees (S C p) (S A p).state f) ?_ ?_ ?_ hp
    · intro p h
      rw [e _ _ h,e _ _ h]
      exact add _ _ h f
    · intro _ _ hp hq i j
      rw [inf_eq _ hp hq,inf_eq _ hp hq]
      exact Sees.inf f i j
    · intro _ _ hp hq h ih
      exact sees_limit ((Em.isometry_state.continuous.tendsto _).comp (cont (hs A) hp hq h))
        (cont (hs C) hp hq h) (.of_forall ih)
  refine ⟨S, ⟨inferInstance, inferInstance, phys,
    fun A c => (e A _ (.const c)).trans (const A c),
    fun A _ _ hp hq => (hs A _ hp).mono (hs A _ hq),
    fun A _ hp => rank (s := s A) (phys A.lab).symm (const A) hp (hs A _ hp),
    fun A _ _ hp hq => (hs A _ hp).dist_sq (hs A _ hq),
    ?_, maps, ?_⟩, e⟩
  · intro A C p hp
    exact congrArg Em.state (pair_eq_of_maps (maps (A.prod C) A hp (AddMonoidHom.fst _ _))
      (maps (A.prod C) C hp (AddMonoidHom.snd _ _))
      (maps A (A.prod C) hp (AddMonoidHom.inl _ _))
      (maps C (A.prod C) hp (AddMonoidHom.inr _ _)))
  · intro A C p hp g
    change push g (S A p).state = (S C p).state
    rw [e _ _ hp,e _ _ hp]
    exact gate A C hp g

end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang

