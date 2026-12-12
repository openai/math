module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalInterpolation
import OAI.NumberTheory.Vojta.Unbounded.Switch.SpecializationOfExpressions
import OAI.NumberTheory.Vojta.Unbounded.Switch.AlgebraicIndependence
import Mathlib.Data.Multiset.DershowitzManna

/-!
# From separated to generated expressions

The stage stays fixed while the tuple gains coordinates. We induct on
the multiset of levels of all moves in the finite family of expressions.
Interpolation removes one move. Each move in an auxiliary expression
has strictly lower level.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Stage

open Multiset Filter

/-- Induction statement for a multiset `M`. A finite list of expressions
(allowing repeats, indexed by `A`) covers the test set `J`. -/
def At (s : Stage) (M : Multiset ℕ) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I] {x : I → s.K}, AlgebraicIndependent ℚ x →
    ∀ {A : Type} [Fintype A] (w : A → s.K) (c : A → Multiset ℕ),
      (∀ i, Generated x (w i) (c i)) → M = ∑ i, c i →
      ∀ J, (∀ j ∈ J, ∃ i, w i = j) → Good x J

variable {I A : Type} [Fintype I] [DecidableEq I] [Fintype A]
    {s : Stage} {x z : I → s.K} {d : s.K} {n : ℕ}

/-- Pay for a list plus any helpers by induction: we have freed up
one move of level `n` from the total complexity. -/
lemma pay {M : Multiset ℕ} (ih : ∀ M', IsDershowitzMannaLT M' M → At s M')
    (hx : AlgebraicIndependent ℚ x) (w : A → s.K) (c : A → Multiset ℕ)
    (hw : ∀ i, Generated x (w i) (c i)) (hM : M = n ::ₘ ∑ i, c i)
    (L : Finset s.K) (hL : ↑L ⊆ helpers n x) :
    ∃ T : Finset s.K, L ⊆ T ∧ (∀ i, w i ∈ T) ∧ Good x T := by
  classical
  choose l hl hlt using fun i : L => hL i.prop
  have lt : IsDershowitzMannaLT ((∑ i, c i) + ∑ i, l i) M := by
    refine ⟨_, _, {n}, by simp, rfl, by rw [add_comm, singleton_add, hM], ?_⟩
    intro m hm
    obtain ⟨i, -, hi⟩ := mem_sum.mp hm
    exact ⟨n, by simp, hlt i m hi⟩
  let w' := Sum.elim w (Subtype.val : L → s.K)
  let T := Finset.univ.image w'
  have mem (i) : w' i ∈ T := Finset.mem_image_of_mem _ (Finset.mem_univ i)
  refine ⟨T, fun _ h => mem (.inr ⟨_, h⟩), fun i => mem (.inl i), ?_⟩
  refine ih _ lt hx w' (Sum.elim c l) ?_ (Fintype.sum_sum_type (Sum.elim c l)).symm T ?_
  · rintro (i | i)
    · exact hw i
    · exact hl i
  · simp [T]

/-- Source expression `j` requesting the state `σ` at a switch, with `l`
its costs after removal. -/
def Request (x z : I → s.K) (d : s.K) (σ : Bool) (j : s.K) (l : Multiset ℕ) : Prop :=
  ∃ j', Generated (if σ then z else x) j' l ∧ j = (if σ then d else 1) * j'

/-- Produce the transported expression on `y t` corresponding to a request. -/
lemma fill (hx : AlgebraicIndependent ℚ x) (hz : AlgebraicIndependent ℚ z)
    {a σ : Bool} {y : s.K → I → s.K} {Δ : s.K → s.K}
    (hy : ∀ i, Endpoints a (fun t => y t i) (x i) (z i))
    (hΔ : Endpoints a Δ 1 d)
    {j : s.K} {l : Multiset ℕ} (request : Request x z d σ j l) :
    ∃ f : s.K → s.K, (∀ t, Generated (y t) (f t) l) ∧
      Specializes (some (state σ)) (fun t => Δ t * f t) j ∧
      (σ = a → Specializes none (fun t => Δ t * f t) j) := by
  obtain ⟨j', hj, rfl⟩ := request
  obtain ⟨f, hf, hspec⟩ := hj.transport (by cases σ; exact hx; exact hz) y
  refine ⟨f, hf, ?_, ?_⟩
  · cases σ
    · exact hΔ.1.mul (hspec _ (fun i => (hy i).1))
    · exact hΔ.2.1.mul (hspec _ (fun i => (hy i).2.1))
  · rintro rfl
    exact hΔ.2.2.mul (hspec _ (fun i => by cases σ <;> exact (hy i).2.2))

lemma switch_step (cs : CanSwitch s)
    {M : Multiset ℕ} (ih : ∀ M', IsDershowitzMannaLT M' M → At s M')
    (hx : AlgebraicIndependent ℚ x) (hz : AlgebraicIndependent ℚ z)
    (h : Interpolation x z d n)
    (σ : A → Bool) (w : A → s.K) (c : A → Multiset ℕ)
    (hr : ∀ i, Request x z d (σ i) (w i) (c i)) (hM : M = n ::ₘ ∑ i, c i)
    {J : Finset s.K} (cover : ∀ j ∈ J, ∃ i, w i = j)
    (hne : ∀ j ∈ J, j ≠ 0) :
    Good x J := by
  -- Use the analytic switch lemma on the set by choosing a request for each j.
  choose r re using fun j : J => cover j j.prop
  apply cs hne (fun j => σ (r j))
  intro a
  obtain ⟨y, Δ, hy, hΔ, hp⟩ := h a
  choose f gen spec inf using fun i => fill hx hz hy hΔ (hr i)
  refine ⟨fun j t => Δ t * f (r j) t, ⟨?_, ?_⟩, ?_⟩
  · intro j
    rw [← re j]
    exact spec _
  · intro j eq
    rw [← re j]
    exact inf _ eq
  · have hx' := eventually_algebraicIndependent hx (y := fun _ => x) (fun i => .const _)
    have hy' := eventually_algebraicIndependent hx (y := y) (fun i => (hy i).1)
    filter_upwards [hp, hx', hy', hΔ.1.eventually_ne one_ne_zero] with t hp hx' hy' hne
    refine ⟨y t, Δ t, _, hne, hp hx' hy' hne, fun L hL => ?_⟩
    -- Append the parameter to each expression, then use induction.
    let v (i) := f i t / (t - state (σ i))
    have hv (i) : Generated (extend (y t) t) (v i) (c i) := by
      unfold v
      have e : (state (σ i) : s.K) = (state (σ i) : ℚ) := by cases σ i <;> simp
      rw [e]
      exact (gen i t).append _ _
    obtain ⟨T, hT, mem, g⟩ := pay ih hy' v c hv hM L hL
    exact ⟨T, hT, fun j => ⟨_, mem (r j), (mul_div_assoc ..).symm⟩, g⟩

@[expose] public def HasInterpolation (s : Stage) : Prop :=
  ∀ {I : Type} [Fintype I] [DecidableEq I]
    {x z : I → s.K} {d : s.K} {n : ℕ},
      AlgebraicIndependent ℚ x → Move x z d n → Interpolation x z d n

lemma remove {j : s.K} {c : Multiset ℕ} (h : Generated x j c) (hn : ¬ Separated x j) :
    ∃ z d n l, Move x z d n ∧ Request x z d true j l ∧ c = n ::ₘ l := by
  cases h with
  | sep h => exact (hn h).elim
  | step h tail => exact ⟨_, _, _, _, h, ⟨_, tail, rfl⟩, rfl⟩

lemma induction_aux (sep : SeparatedJacobianBound s) (cs : CanSwitch s)
    (inter : HasInterpolation s) (M : Multiset ℕ) : At s M := by
  classical
  induction M using (wellFounded_isDershowitzMannaLT (α := ℕ)).induction with
  | h M ih =>
    intro I _ _ x hx A _ w c hw hM J cover
    by_cases hall : ∀ i, Separated x (w i)
    · refine sep I x hx J (fun j hj => ?_)
      obtain ⟨i, rfl⟩ := cover _ hj
      exact hall i
    obtain ⟨k, hn⟩ := not_forall.mp hall
    -- Remove one move of the kth expression by switching.
    obtain ⟨z, d, n, l, move, req, eq⟩ := remove (hw k) hn
    refine switch_step cs ih hx (move.ai hx) (inter hx move)
      (fun i => decide (i = k)) w (Function.update c k l) ?_ ?_ cover ?_
    · intro i
      rcases eq_or_ne i k with rfl | h
      · simpa
      · rw [Function.update_of_ne h, decide_eq_false h]
        exact ⟨_, hw i, (one_mul _).symm⟩
    · have e := Finset.sum_update_of_mem (Finset.mem_univ k) c (c k)
      rw [Function.update_eq_self] at e
      rw [hM, e, Finset.sum_update_of_mem (Finset.mem_univ k), eq, cons_add]
    · intro j hj
      obtain ⟨i, rfl⟩ := cover j hj
      exact (hw i).ne_zero hx

public theorem generatedJacobianBound (sep : SeparatedJacobianBound s) (cs : CanSwitch s)
    (inter : HasInterpolation s) : GeneratedJacobianBound s := by
  intro I _ _ x hx J h
  choose c hc using fun j : J => h j j.prop
  exact induction_aux sep cs inter _ hx Subtype.val c hc rfl J
    (fun j hj => ⟨⟨j, hj⟩, rfl⟩)

end OAI.NumberTheory.Vojta.Unbounded.Switch.Stage
