module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove.Sample
public import Mathlib.Analysis.Normed.Operator.Basic

import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.Convex.Mul

/-!
# Expectation lemmas
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove

variable {R G : Type} [CommRing R] {S : Grove R G} {rt : G}

namespace Trial

variable (t : S.Trial rt)

/-- The payoff is valid and has this expectation. -/
def Expect (p : G → ℝ) (x : ℝ) : Prop := S.Valid rt p ∧ t.val p = x

namespace Expect

variable {t} {p q : G → ℝ} {x y : ℝ}

lemma add (h : t.Expect p x) (i : t.Expect q y) :
    t.Expect (fun g => p g + q g) (x+y) :=
  ⟨h.1.add i.1,(t.add h.1 i.1).trans (congrArg₂ (·+·) h.2 i.2)⟩

lemma mul (h : t.Expect p x) (c : ℝ) : t.Expect (fun g => c * p g) (c*x) :=
  ⟨h.1.smul c,(t.smul h.1 c).trans (congrArg _ h.2)⟩

lemma neg (h : t.Expect p x) : t.Expect (fun g => -p g) (-x) := by
  simpa using h.mul (-1)

lemma zero : t.Expect (fun _ => 0) 0 := ⟨.zero,t.zero⟩

lemma mono (h : t.Expect p x) (i : t.Expect q y)
    (le : ∀ ⦃g⦄, S.Reach rt g → p g ≤ q g) : x ≤ y := by
  rw [← h.2, ← i.2]; exact t.mono h.1 i.1 le

lemma eq (h : t.Expect p x) (i : t.Expect q y)
    (e : ∀ ⦃g⦄, S.Reach rt g → p g = q g) : x = y :=
  (h.mono i (fun _ r => (e r).le)).antisymm (i.mono h (fun _ r => (e r).ge))

lemma congr (h : t.Expect p x) (e : ∀ ⦃g⦄, S.Reach rt g → p g = q g) : t.Expect q x := by
  have v : S.Valid rt q := h.1.of_abs_le (fun _ r => by rw [e r])
  exact ⟨v,(h.eq ⟨v,rfl⟩ e).symm⟩

lemma sum {ι : Type*} {s : Finset ι} {p : ι → G → ℝ} {x : ι → ℝ}
    (h : ∀ i ∈ s, t.Expect (p i) (x i)) :
    t.Expect (fun g => ∑ i ∈ s, p i g) (∑ i ∈ s, x i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact zero
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at h
    exact h.1.add (ih h.2)

end Expect
end Trial

lemma Sample.expect_const (m : S.Sample rt) (s x) :
    (m.read s).Expect (fun _ => x) (m.P.mass s * x) :=
  ⟨.const _,(m.const ..).trans (mul_comm ..)⟩

variable {E : Type} {F : G → Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [∀ g, NormedAddCommGroup (F g)] [∀ g, NormedSpace ℝ (F g)]

/-- Expected energy of linear descendants is continuous if energy cost decreases. -/
lemma Trial.continuous_energy (t : S.Trial rt) (f : ∀ g, E →L[ℝ] F g)
    (h : ∀ x, S.Cost rt (fun g => ‖f g x‖^2)) :
    Continuous (fun x => t.val (fun g => ‖f g x‖^2)) := by
  let v x := t.val (fun g => ‖f g x‖^2)
  have he (x) : t.Expect (fun g => ‖f g x‖^2) (v x) := ⟨(h x).valid,rfl⟩
  have hv : ConvexOn ℝ Set.univ v := by
    refine ⟨convex_univ,?_⟩
    intro x _ y _ a b ha hb hab
    apply (he _).mono (((he x).mul a).add ((he y).mul b))
    intro g _
    rw [map_add,map_smul,map_smul]
    exact (convexOn_univ_norm.pow (fun _ _ => norm_nonneg _) 2).2
      (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hn : Continuous (fun x => ‖f rt x‖^2) := by fun_prop
  apply continuousOn_univ.mp
  apply ((hv.continuousOn_tfae isOpen_univ Set.univ_nonempty).out 4 2).mp
  exact ⟨0, trivial, hn.continuousAt.isBoundedUnder_le.mono_le
    (Filter.Eventually.of_forall (fun x => t.bound (h x)))⟩

lemma Reach.factor {i j} (r : S.Reach i j) :
    ∃ c, 0 ≤ c ∧ ∀ {p : G → ℝ}, S.Cost i p → p j ≤ c * p i := by
  induction r with
  | refl => exact ⟨1,zero_le_one,by simp⟩
  | trans r _ h h' =>
    obtain ⟨c,hc,h⟩ := h
    obtain ⟨d,hd,h'⟩ := h'
    exact ⟨d*c,mul_nonneg hd hc,fun {_} hp => by
      rw [mul_assoc]
      exact (h' (hp.reach r)).trans (mul_le_mul_of_nonneg_left (h hp) hd)⟩
  | @ker g b hk =>
    refine ⟨_,(inv_pos.mpr (sub_pos.mpr hk)).le,fun {p} hp => ?_⟩
    rw [le_inv_mul_iff₀ (sub_pos.mpr hk)]
    refine le_trans ?_ (hp.split (.refl _) b)
    simpa [avg,mix] using S.mix_mono g b (fun _ => le_refl (p (S.ker g b)))
      (fun hs => hp.nonneg (.quot hs))
  | @quot g b hq =>
    refine ⟨_,(inv_pos.mpr hq).le,fun {p} hp => ?_⟩
    rw [le_inv_mul_iff₀ hq]
    refine le_trans ?_ (hp.split (.refl _) b)
    simpa [avg,mix] using S.mix_mono g b (fun hs => hp.nonneg (.ker hs))
      (fun _ => le_refl (p (S.quot g b)))

lemma Cost.congr {p q : G → ℝ} (hp : S.Cost rt p)
    (e : ∀ ⦃g⦄, S.Reach rt g → p g = q g) : S.Cost rt q where
  nonneg r := by rw [← e r]; exact hp.nonneg r
  split r b := by
    rw [← e r]
    exact (S.mix_mono _ b (fun hk => (e (r.trans (.ker hk))).ge)
      (fun hq => (e (r.trans (.quot hq))).ge)).trans (hp.split r b)

lemma energy_closed (S : Grove R G) (rt) (f : ∀ g, E →L[ℝ] F g) :
    IsClosed {x | S.Cost rt (fun g => ‖f g x‖^2)} := by
  have h : {x | S.Cost rt (fun g => ‖f g x‖^2)} = ⋂ g, ⋂ (_ : S.Reach rt g), ⋂ b,
      {x | S.avg g b (fun i => ‖f i x‖^2) ≤ ‖f g x‖^2} := by
    ext
    simp only [Set.mem_iInter,Set.mem_ofPred_eq]
    exact ⟨fun h g r b => h.split r b, fun h => ⟨fun _ => sq_nonneg _,fun r => h _ r⟩⟩
  rw [h]
  refine isClosed_iInter fun _ => isClosed_iInter fun _ => isClosed_iInter fun _ =>
    isClosed_le ?_ ?_
  · unfold avg mix; fun_prop
  · fun_prop

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove
