module

public import OAI.NumberTheory.Langlands.Tensor.Rules
public import OAI.NumberTheory.Langlands.Tensor.GaugeAPI
import OAI.NumberTheory.Langlands.Tensor.Preorder
import OAI.NumberTheory.Langlands.Tensor.Blocks
import OAI.NumberTheory.Langlands.Tensor.SpectrumBasic
import OAI.NumberTheory.Langlands.Tensor.Price.Faces
import OAI.NumberTheory.Langlands.Tensor.Move

/-!
# General criterion for extending prices (finite sites)

Applies to adding a midpoint, also to extending the ground field.

Take an infimum of old prices over supplies, then extract an additive
price by the general gauge machinery, retaining exact values on old tests.
-/

@[expose] public section

/-! ## Comparison relations at finite tariffs -/

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K]

/-- Compatibility with tensor operations, allowing nontrivial tariffs. -/
structure Comparisons.Legal (R : Comparisons K) (τ : Tariff K) : Prop where
  nonarch : τ.side = 0
  of_restricts : ∀ {X} [Finite X] [Nonempty X] {x y : Test X K},
    Test.Restricts τ y x → R x y
  trans : ∀ {X} [Finite X] [Nonempty X] {x y z : Test X K},
    R x y → R y z → R x z
  add : ∀ {X} [Finite X] [Nonempty X] {x y z w : Test X K},
    R x y → R z w → R (x + z) (y + w)
  mul : ∀ {X} [Finite X] [Nonempty X] {x y z w : Test X K},
    R x y → R z w → R (x * z) (y * w)
  relabel : ∀ {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    {x y : Test X K}, R x y → ∀ (f : X → Y), R (Test.relabel f x) (Test.relabel f y)

/-- Additional simulation property for geometry. -/
structure Comparisons.Extends (R : Comparisons K) (τ : Tariff K)
    : Prop extends R.Legal τ where
  sim : ∀ {X Y} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]
    (f : X → Y), Function.Injective f →
    ∀ {x : Test X K} {y : Test Y K}, R (Test.relabel f x) y →
      ∀ {z : Test X K},
        (∀ (n : ℕ) (w : Test X K),
          Test.Restricts τ (y ^ n) (Test.relabel f w) →
          Test.Restricts τ (z ^ n) w) →
        R x z

namespace Comparisons

variable {R : Comparisons K} {τ : Tariff K}

theorem Rules.legal (h : R.Rules) : R.Legal .trivial :=
  ⟨rfl,h.of_restricts,h.trans,h.add₂,h.mul₂,h.relabel⟩

theorem Rules.extends_ (h : R.Rules) (s : R.Simulation) : R.Extends .trivial :=
  ⟨h.legal,s⟩

theorem Legal.refl (h : R.Legal τ) [Finite X] [Nonempty X] (x : Test X K) : R x x :=
  h.of_restricts (.refl x)

end Comparisons

def contractions (τ : Tariff K) : Comparisons K :=
  fun {_} _ _ x y => Test.Restricts τ y x

theorem extends_contractions {τ : Tariff K} (hna : τ.side = 0) :
    (contractions τ).Extends τ where
  nonarch := hna
  of_restricts := id
  trans h k := Test.Restricts.trans k h
  add h k := Test.Restricts.add h hna k
  mul := Test.Restricts.mul
  relabel := Test.Restricts.relabel
  sim := by
    intro X Y _ _ _ _ f _ x y h z k
    specialize k 1 x
    rw [pow_one, pow_one] at k
    exact k h

theorem Price.MatrixLaw.respects_contractions {p : Price X K} {τ} (hp : p.MatrixLaw τ) :
    p.Respects (contractions τ) := by
  intro Y _ _ f x y h
  rw [along_test, along_test]
  exact hp.of_restricts (Test.Restricts.relabel h f)

end OAI.NumberTheory.Langlands.Tensor

/-! ## Working with contractions (nonarchimedean) -/

namespace OAI.NumberTheory.Langlands.Tensor

variable {X K : Type} [Field K] {τ : Tariff K}

namespace Test

/-- Every test can be obtained by scalar tests, full direct sums and restriction. -/
theorem of_contractions [Finite X] [Nonempty X] (hna : τ.side = 0) (P : Test X K → Prop)
    (scalar : ∀ c, P (Test.mk .triv (fun _ : Unit => c)))
    (sum : ∀ x y, P x → P y → P (x+y))
    (mono : ∀ x y, Restricts τ x y → P x → P y) (x : Test X K) : P x := by
  classical
  induction x using ind with | @h α _ A t =>
  let := Fintype.ofFinite α
  let t' (a : α) : α → K := fun b => if a = b then t a else 0
  rw [show t = ∑ a, t' a by ext; simp [t']]
  apply mono _ _ (Restricts.fold_sum hna A t')
  have one (a : α) : P (Test.mk A (t' a)) := by
    have : Test.mk .triv (fun _ : Unit => t a) = Test.mk A (t' a) :=
      pad (fun _ => a) ⟨fun _ _ _ => iff_of_true (A.eqAt_refl ..) trivial,
        fun _ => ite_eq_left rfl, fun _ h => ite_eq_right (fun e => h ⟨(),e⟩)⟩
    rw [← this]
    exact scalar _
  refine Finset.sum_induction _ P sum ?_ (fun a _ => one a)
  have : Test.mk .triv (fun _ : Unit => (0 : K)) = (0 : Test X K) := mk_zero _
  rw [← this]
  exact scalar _

end Test

/-- Scalar times contraction. -/
theorem Tariff.exists_factor (hna : τ.side = 0) {α β} [Finite α] [Finite β]
    (M : Matrix β α K) :
    ∃ (c : K) (N : Matrix β α K),
      (∀ i j, M i j = c * N i j) ∧ τ.op N ≤ 0 ∧ τ.charge c ≤ τ.op M := by
  by_cases h : M = 0
  · refine ⟨0,0,by simp [h], ?_, by simp⟩
    rw [τ.op_eq_bot.mpr rfl]
    exact bot_le
  have : Nonempty (β × α) := not_isEmpty_iff.mp fun _ =>
    h (Matrix.ext fun i j => isEmptyElim (i,j))
  obtain ⟨⟨a,b⟩,hab⟩ := Finite.exists_max (fun ij : β × α => τ.charge (M ij.1 ij.2))
  let c := M a b
  have hc : τ.charge c ≠ ⊥ := fun e =>
    h (τ.op_eq_bot.mp (le_bot_iff.mp
      (((τ.op_nonarch_le hna).mpr fun i j => hab (i,j)).trans e.le)))
  let N : Matrix β α K := .of fun i j => c⁻¹ * M i j
  have eq (i j) : c * N i j = M i j :=
    mul_inv_cancel_left₀ (mt τ.charge_eq_bot.mpr hc) _
  refine ⟨c,N,fun i j => (eq i j).symm, (τ.op_nonarch_le hna).mpr ?_, τ.entry_le_op ..⟩
  intro i j
  rw [← WithBot.add_le_add_iff_left hc, add_zero, ← τ.charge_mul, eq]
  exact hab (i,j)

theorem Price.MatrixLaw.of_contractions (hna : τ.side = 0) {p : Price X K}
    (scalar : ∀ c x, p (Test.mk .triv (fun _ : Unit => c) * x) ≤ p x + τ.charge c)
    (mono : ∀ x y, Test.Restricts τ x y → p y ≤ p x) :
    p.MatrixLaw τ := by
  constructor
  intro α β _ _ x M γ _ C t
  obtain ⟨c,N,h,hN,hc⟩ := Tariff.exists_factor hna M
  have : Test.mk ((Format.single x).prod C) (act M t) =
      Test.mk .triv (fun _ : Unit => c) * Test.mk ((Format.single x).prod C) (act N t) := by
    let := Fintype.ofFinite α
    rw [Test.mk_mul]
    refine Test.mk_equiv (Equiv.punitProd _).symm (fun _ _ _ => and_iff_right trivial) ?_
    simp [outer, act, h, finsum_eq_sum_of_fintype, Finset.mul_sum, mul_assoc]
  rw [Price.eval, this]
  exact (scalar ..).trans (add_le_add (mono _ _ (.step _ _ _ _ hN)) hc)

end OAI.NumberTheory.Langlands.Tensor

/-! ## The bridge construction -/

namespace OAI.NumberTheory.Langlands.Tensor

variable {X Y K L : Type} [Field K] [Field L]
  [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

/-- The bridge data:
* A multiplicative map f tells how to present old tests as new tests.
* An additive and multiplicative relation `pair` says a new test y is
  on offer for the cost of an old test x.
* All old tests are offered; no offer can supply an old test for cheaper.
-/
structure Bridge (p : Price X K) (R : Comparisons L) (σ : Tariff L)
    (f : Test X K →* Test Y L) (pair : Test X K → Test Y L → Prop) : Prop where
  old (x) : pair x (f x)
  add {x y x' y'} : pair x y → pair x' y' → pair (x+x') (y+y')
  mul {x y x' y'} : pair x y → pair x' y' → pair (x*x') (y*y')
  sound {x y u} : pair x y → R (f u) y → p u ≤ p x
  scalar (a : L) :
    ∃ x y, pair x y ∧ R (Test.mk .triv (fun _ : Unit => a)) y ∧ p x ≤ σ.charge a

open Price

variable {p : Price X K} {R : Comparisons L} {τ : Tariff K} {σ : Tariff L}
  {f : Test X K →* Test Y L} {pair : Test X K → Test Y L → Prop}

theorem Bridge.extend [GaugeAPI] [UpgradeAPI] (h : Bridge p R σ f pair)
    (hp : p.WeakLaw τ) (hR : R.Legal σ) :
    ∃ q : Price Y L, q.Law σ ∧ q.Respects R ∧ (∀ x, q (f x) = p x) ∧
      ∀ x y, pair x y → q y ≤ p x := by
  -- Supply price as infimum
  let costs (z : Test Y L) : Set (WithBot ℝ) :=
    {c | ∃ x y, pair x y ∧ R z y ∧ p x = c}
  let g : Price Y L := fun z => sInf (costs z)
  have inhabited (z) : (costs z).Nonempty := by
    refine Test.of_contractions hR.nonarch (fun z => (costs z).Nonempty) ?_ ?_ ?_ z
    · intro a
      obtain ⟨x,y,e,r,_⟩ := h.scalar a
      exact ⟨_,x,y,e,r,rfl⟩
    · rintro _ _ ⟨_,_,_,e,r,_⟩ ⟨_,_,_,e',r',_⟩
      exact ⟨_,_,_,h.add e e',hR.add r r',rfl⟩
    · rintro _ _ a ⟨_,_,_,e,r,_⟩
      exact ⟨_,_,_,e,hR.trans (hR.of_restricts a) r,rfl⟩
  have le {x y z} (e : pair x y) (r : R z y) : g z ≤ p x :=
    csInf_le (OrderBot.bddBelow _) ⟨_,_,e,r,rfl⟩
  have mono {u v : Test Y L} (d : R u v) : g u ≤ g v := by
    apply le_csInf (inhabited v)
    rintro _ ⟨_,_,e,r,rfl⟩
    exact le e (hR.trans d r)
  have exact_old (x) : g (f x) = p x := by
    refine le_antisymm (le (h.old x) (hR.refl _)) (le_csInf (inhabited _) ?_)
    rintro _ ⟨_,_,e,r,rfl⟩
    exact h.sound e r
  -- Combining supplies
  have approx (z) : g z ∈ closure (costs z) :=
    csInf_mem_closure (inhabited z) (OrderBot.bddBelow _)
  have combine (z z' u : Test Y L) (F : WithBot ℝ × WithBot ℝ → WithBot ℝ)
      (hc : Continuous F)
      (hk : ∀ x y x' y', pair x y → R z y → pair x' y' → R z' y' →
        g u ≤ F (p x, p x')) :
      g u ≤ F (g z, g z') := by
    have ha : (g z, g z') ∈ closure (costs z ×ˢ costs z') := by
      rw [closure_prod_eq]; exact ⟨approx z,approx z'⟩
    have cl : IsClosed {a | g u ≤ F a} := isClosed_le continuous_const hc
    refine closure_minimal ?_ cl ha
    rintro ⟨_,_⟩ ⟨⟨_,_,e,r,rfl⟩,⟨_,_,e',r',rfl⟩⟩
    exact hk _ _ _ _ e r e' r'
  have sub : g.Subadd := by
    intro z z'
    refine combine z z' _ (fun a => a.1 + a.2) (continuous_fst.add continuous_snd) ?_
    intro x y x' y' e r e' r'
    rw [← hp.mul]
    exact le (h.mul e e') (hR.mul r r')
  have mat : g.MatrixLaw σ := by
    refine MatrixLaw.of_contractions hR.nonarch ?_ (fun _ _ r => mono (hR.of_restricts r))
    intro a z
    obtain ⟨x,y,e,r,c⟩ := h.scalar a
    rw [mul_comm]
    exact (sub ..).trans (add_le_add le_rfl ((le e r).trans c))
  have gauge : g.Gauge σ (fun _ => p.amount 2) := by
    apply mat.gauge_of_add hR.nonarch
    · rw [← map_one f, exact_old, hp.one]
    intro z z'
    rw [hp.coe_amount Test.two_ne]
    refine combine z z' _ (fun a => max a.1 a.2 + p 2)
      ((continuous_fst.max continuous_snd).add continuous_const) ?_
    intro x y x' y' e r e' r'
    exact (le (h.add e e') (hR.add r r')).trans (hp.add_le ..)
  -- Extraction
  obtain ⟨q,hq,n,d⟩ := gauge.preserve sub f fun x y => by
    rw [exact_old, exact_old, exact_old, hp.mul]
  refine ⟨q,hq.law_of_nonarch hR.nonarch, ?_, fun x => (d x).trans (exact_old x),
    fun x y e => (n.le hq.one sub y).trans (le e (hR.refl _))⟩
  intro Z _ _ k u v r
  rw [along_test, along_test]
  have inc : g.Increase (Test.relabel k v) (Test.relabel k u) 0 := by
    intro z
    rw [add_zero]
    exact mono (hR.mul (hR.relabel r k) (hR.refl z))
  simpa only [add_zero] using (n inc).eval

end OAI.NumberTheory.Langlands.Tensor
