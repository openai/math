module

public import OAI.NumberTheory.Langlands.Tensor.EnvelopeAPI
import OAI.NumberTheory.Langlands.Tensor.Price.Cone
import OAI.NumberTheory.Langlands.Tensor.Full
import OAI.NumberTheory.Langlands.Tensor.SoftContinuity

/-!
# Envelope via infimal decomposition cost

Decompositions may use arbitrary presentations. To combine them
or apply uniform cost bounds, first transport to a common format
which must be full (via restriction to a box).
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Price

variable {X K α β : Type} [Field K] [Finite α] [Finite β]

def costs (p : Price X K) (w : ℝ) (x : Test X K) : Set (WithBot ℝ) :=
  {c | ∃ (α : Type) (_ : Finite α) (A : Format X α) (ι : Type) (_ : Finite ι)
    (v : ι → α → K),
    Test.mk A (fun a => ∑ᶠ i, v i a) = x ∧ soft w (fun i => p.eval A (v i)) ≤ c}

def env (p : Price X K) (w : ℝ) : Price X K := fun x => sInf (p.costs w x)

variable {τ : Tariff K} {p : Price X K} {w : ℝ}
variable {A : Format X α}

namespace Env

theorem self (p : Price X K) (w : ℝ) (x : Test X K) : p x ∈ p.costs w x := by
  induction x using Test.ind with | @h _ _ A t =>
  refine ⟨_,inferInstance,A,Unit,inferInstance,fun _ => t,
    by simp [finsum_eq_sum_of_fintype],?_⟩
  exact (soft_singleton _ _ ()).le

theorem nonempty (p : Price X K) (w : ℝ) (x : Test X K) : (p.costs w x).Nonempty :=
  ⟨_,self ..⟩


theorem lower {x} {c} (h : c ∈ p.costs w x) : p.env w x ≤ c :=
  csInf_le (OrderBot.bddBelow _) h


theorem approx (p : Price X K) (w : ℝ) (x : Test X K) :
    p.env w x ∈ closure (p.costs w x) :=
  csInf_mem_closure (nonempty ..) (OrderBot.bddBelow _)

theorem lower_mk {ι : Type} [Finite ι] {t : α → K} (v : ι → α → K)
    (hv : ∀ a, ∑ᶠ i, v i a = t a) :
    (p.env w).eval A t ≤ soft w (fun i => p.eval A (v i)) :=
  lower ⟨_,inferInstance,A,ι,inferInstance,v,congrArg _ (funext hv),le_rfl⟩

theorem le_add {a b : WithBot ℝ} {x} (h : ∀ c ∈ p.costs w x, a ≤ c + b) :
    a ≤ p.env w x + b := by
  have : IsClosed {c | a ≤ c + b} :=
    isClosed_le continuous_const (continuous_id.add continuous_const)
  exact closure_minimal h this (approx p w x)

theorem increase (h : p.Subadd) (w : ℝ) (x : Test X K) :
    (p.env w).Increase 1 x (p x) := by
  induction x using Test.ind with | @h _ _ A t =>
  intro z
  rw [one_mul]
  apply le_add
  rintro c ⟨β,_,B,ι,_,v,rfl,hv⟩
  rw [Test.mk_mul]
  refine (lower_mk (fun i => outer t (v i)) (fun a => ?_)).trans ?_
  · simp only [outer, mul_finsum]
  refine le_trans ?_ (add_le_add_left hv _)
  rw [add_comm, ← soft_const_add]
  refine soft_mono (fun i => ?_)
  simpa only [eval, Test.mk_mul] using h (Test.mk A t) (Test.mk B (v i))

variable [Nonempty X] (hp : p.MatrixLaw τ)

include hp

theorem decomp (hA : A.IsFull) {t : α → K} {c}
    (h : c ∈ p.costs w (Test.mk A t)) :
    ∃ (ι : Type) (_ : Finite ι) (v : ι → α → K),
      (∀ a, ∑ᶠ i, v i a = t a) ∧ soft w (fun i => p.eval A (v i)) ≤ c := by
  obtain ⟨β,_,B,ι,_,v,r,hv⟩ := h
  obtain ⟨u,e,s⟩ := Test.transfer_decomp r hA v (fun _ => rfl)
  exact ⟨ι,inferInstance,u,e, le_trans (soft_mono (fun i => hp.of_restricts (s i τ))) hv⟩

theorem one (hp1 : p 1 = 0) (hw : 2 * τ.side ≤ w) : p.env w 1 = 0 := by
  apply le_antisymm ((lower (self ..)).trans_eq hp1)
  refine le_csInf (nonempty ..) (fun c hc => ?_)
  rw [Test.one_def] at hc
  obtain ⟨ι,_,v,hv,hv'⟩ := decomp hp (fun _ _ a => ⟨a,trivial, fun _ _ => trivial⟩) hc
  let := Fintype.ofFinite ι
  rw [← τ.charge_one, ← hv (), finsum_eq_sum_of_fintype]
  refine (τ.charge_sum _).trans (le_trans ?_ hv')
  exact soft_le_soft (by rwa [two_mul] at hw) (fun i => hp.entry_le_of_unit hp1 _ _ _)

theorem cost (w : ℝ) : (p.env w).InheritsCost p := by
  intro α β _ _ A B M c hA hM
  apply CostLE.of_full
  intro γ _ C hC t
  apply le_add
  intro a ha
  obtain ⟨ι,_,v,hv,hv'⟩ := decomp hp (hA.prod hC) ha
  refine (lower_mk (fun i => act M (v i)) ?_).trans (le_trans ?_ (add_le_add_left hv' _))
  · let := Fintype.ofFinite ι
    let := Fintype.ofFinite α
    intro b
    simp only [act, ← hv, finsum_eq_sum_of_fintype, Finset.mul_sum]
    exact Finset.sum_comm
  · rw [← soft_add]
    exact soft_mono fun i => hM C (v i)

theorem sum_full {ι : Type} [Fintype ι] (hA : A.IsFull) (t : ι → α → K) :
    (p.env w).eval A (fun a => ∑ i, t i a) ≤
      soft w (fun i => (p.env w).eval A (t i)) := by
  let S := Set.univ.pi (fun i => p.costs w (Test.mk A (t i)))
  have hmem : (fun i => (p.env w).eval A (t i)) ∈ closure S := by
    rw [closure_pi_set]
    exact fun i _ => approx p w (Test.mk A (t i))
  have hcl : IsClosed {c : ι → WithBot ℝ | (p.env w).eval A (fun a => ∑ i, t i a) ≤ soft w c} :=
    isClosed_le continuous_const (continuous_soft continuous_const continuous_apply)
  refine closure_minimal ?_ hcl hmem
  intro c hc
  choose κ hκ v hv hv' using fun i => decomp hp hA (hc i (Set.mem_univ _))
  let := fun i => Fintype.ofFinite (κ i)
  refine (lower_mk (fun ij : Σ i, κ i => v ij.1 ij.2) ?_).trans ?_
  · intro a
    simp only [← hv, finsum_eq_sum_of_fintype, Fintype.sum_sigma]
  · exact (soft_sigma w (fun i j => p.eval A (v i j))).trans_le (soft_mono hv')

theorem add (hw : 0 ≤ w) (A : Format X α) (t u : α → K) :
    (p.env w).eval A (t + u) ≤
      max ((p.env w).eval A t) ((p.env w).eval A u) + ↑(w * Real.log 2) := by
  obtain ⟨β,_,B,f,hB,hf⟩ := A.exists_full
  let v : Bool → β → K := fun
    | true => pad f t
    | false => pad f u
  have e : pad f (t+u) = fun b => ∑ i, v i b := by
    funext b
    rw [Fintype.sum_bool]
    by_cases hb : b ∈ Set.range f
    · obtain ⟨a,rfl⟩ := hb
      simp only [v, pad_apply hf.injective, Pi.add_apply]
    · simp only [v, pad_zero _ hb, add_zero]
  rw [hf.eval, hf.eval _ t, hf.eval _ u, e, show (2 : ℝ) = Nat.card Bool by simp]
  refine (sum_full hp hB v).trans (soft_le hw ?_)
  rintro (_ | _)
  · exact le_max_right ..
  · exact le_max_left ..

theorem gauge (hp1 : p 1 = 0) (hw : 2 * τ.side ≤ w) :
    (p.env w).Gauge τ (fun _ => w * Real.log 2) where
  matrix x M := cost hp w (Format.isFull_single _) (hp.matrix x M)
  unit := one hp hp1 hw
  crude := by
    intro α _ s _ A _ t u z
    induction z using Test.ind with | h B v =>
    have e : outer (t+u) v = outer t v + outer u v := funext fun _ => add_mul ..
    rw [Test.mk_mul, Test.mk_mul, Test.mk_mul, e]
    exact add hp ((mul_nonneg (by norm_num) τ.side_nonneg).trans hw) _ _ _

end Env

public theorem envAPI [GaugeAPI] : EnvelopeAPI where
  envelope := by
    intro X K _ _ τ p hp hp1 hs w hw x
    obtain ⟨q,hq,hq',hq'',h⟩ := (Env.gauge hp hp1 hw).attain x
    refine ⟨q,hq,fun z => ?_,?_,fun r hr => ?_⟩
    · simpa only [hq'.unit, zero_add] using (hq'' (Env.increase hs w z)).eval
    · intro α β _ _ A B M c hA hM
      exact hq''.cost (Env.cost hp w hA hM)
    · obtain ⟨N,hN⟩ := h r hr
      refine ⟨N,?_⟩
      intro n hn α _ A t hA e
      obtain ⟨c,hc,hc'⟩ := (csInf_lt_iff (OrderBot.bddBelow _)
        (Env.nonempty ..)).mp (hN n hn)
      rw [← e] at hc
      obtain ⟨ι,_,v,hv,hv'⟩ := Env.decomp hp hA hc
      exact ⟨ι,inferInstance,v,hv,hv'.trans_lt hc'⟩

end OAI.NumberTheory.Langlands.Tensor.Price
