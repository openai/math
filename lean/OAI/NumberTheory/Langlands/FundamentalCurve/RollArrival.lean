module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowRoll
public import OAI.NumberTheory.Langlands.FundamentalCurve.WinRead.ReadBasic

/-!
# Sending predicates by rollout

A variant of Travels: Arrives, via witnesses which moreover fill.
Proximates suffice if charge differences can be controlled.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open MeasureTheory Filter Topology
open scoped Ac

variable {C : Ac.{0}} [Tensor C] {S : WireSys C} {T X : C}
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable section
namespace WinRead

/-- Specialize through a mark. -/
def thru (p : WinRead S) (c : ℝ) (x : S.pred X) : p.pred X := p.sp x ⊔ p.mark c X

variable {p : WinRead S} {d : ℝ}

theorem Good.gap_thru (h : p.Good d)
    (x y : S.pred X) (c b : ℝ) :
    gap (p.thru c x) (p.thru b y) ≤
      max d 0 * gap x y + |c-b| * S.mass X := by
  exact ((le_add_of_nonneg_right (gap_nonneg ..)).trans (gap_sup_add_gap_inf ..)).trans
    (add_le_add (h.gap_sp ..) ((gap_le_rdist ..).trans (h.dist_mark ..)))

theorem Good.thru_end (h : p.Good d) (x : S.pred X) :
    p.thru d x = p.sp x := by
  have hm : p.mark d X = ⊥ := by
    refine (eq_of_le_of_rk_ge bot_le ?_).symm
    rw [h.rk_mark, sub_self, max_self, zero_mul, RankPP.rk_bot]
  rw [thru, hm, sup_bot_eq]

end WinRead

namespace RollFlow
section
variable {q : Ω → RankPP C}

/-- Travel with filling witnesses. -/
def Arrives (F : RollFlow S T μ q) (a : S.pred (X ⊗ₒ T))
    (u : ∀ z, (q z).pred X) : Prop :=
  ∀ ε > 0, ∀ᶠ R in F.rolls, ∃ x, R.Fills x ∧ gap a (R.front x) ≤ ε ∧ R.Budget μ x u ε

variable {F : RollFlow S T μ q} {a : S.pred (X ⊗ₒ T)} {u : ∀ z, (q z).pred X}

theorem Arrives.travels (h : F.Arrives a u) : F.Travels a u := by
  intro ε he
  filter_upwards [h ε he] with R hR
  obtain ⟨x,_,h⟩ := hR
  exact ⟨x,h⟩

theorem Safe.strong (h : F.Safe)
    (ha : ∀ X, ∃ a : S.pred (X ⊗ₒ T), F.Arrives a (fun _ => ⊥)) :
    F.Strong where
  toSafe := h
  closed X ε he := by
    obtain ⟨a,ha⟩ := ha X
    filter_upwards [ha ε he] with R hR
    obtain ⟨x,hf,_,h⟩ := hR
    exact ⟨x,hf,h⟩

theorem Safe.arrives_approx (h : F.Safe)
    (ha : ∀ ε > 0, ∃ a' u', F.Arrives a' u' ∧ gap a a' ≤ ε ∧
      ∃ g : Ω → ℝ, Integrable g μ ∧ (∀ᵐ z ∂μ, gap (u' z) (u z) ≤ g z) ∧ ∫ z, g z ∂μ ≤ ε) :
    F.Arrives a u := by
  intro ε he
  obtain ⟨b,v,hb,hab,g,ig,hg,ag⟩ := ha _ (half_pos he)
  filter_upwards [h.sound, hb _ (half_pos he)] with R s hx
  obtain ⟨x,hf,hx,hv⟩ := hx
  obtain ⟨f,i,c,k⟩ := hv.cover
  refine ⟨x,hf,(gap_triangle ..).trans ((add_le_add hab hx).trans (add_halves _).le),
    hv.mem,f+g,i.add ig,?_,(integral_add' i ig).le.trans ((add_le_add k ag).trans (add_halves _).le)⟩
  filter_upwards [c,hg] with z hc hz
  exact (s.shift hv.mem z (v z) (u z)).trans (add_le_add hc hz)

end

variable {p : Ω → WinRead S}

variable {F : RollFlow S T μ (fun z => (p z).toRankPP)}
  {a : S.pred (X ⊗ₒ T)} {x : S.pred X} {c d : Ω → ℝ}

theorem Safe.thru_approx (h : F.Safe)
    (hp : ∀ z, (p z).Good (d z)) (hn : ∀ z, 0 ≤ d z) (hi : Integrable d μ)
    (ha : ∀ ε > 0, ∃ a', ∃ c' : Ω → ℝ, ∃ x',
      F.Arrives a' (fun z => (p z).thru (c' z) x') ∧ gap a a' ≤ ε ∧
      gap x' x ≤ ε ∧ Integrable (c' - c) μ ∧ (∫ z, |c' z - c z| ∂μ) ≤ ε) :
    F.Arrives a (fun z => (p z).thru (c z) x) := by
  refine h.arrives_approx fun ε he => ?_
  let k := (∫ z, d z ∂μ) + S.mass X
  have hk : 0 ≤ k := add_nonneg (integral_nonneg hn) (S.mass_nonneg _)
  have hk' : 0 < 1 + k := add_pos_of_pos_of_nonneg zero_lt_one hk
  let δ := ε / (1+k)
  have hδ : 0 < δ := div_pos he hk'
  have eδ : (1+k)*δ = ε := mul_div_cancel₀ _ hk'.ne'
  have de : δ ≤ ε := by linarith only [mul_nonneg hk hδ.le, eδ]
  obtain ⟨a',c',x',har,ha',hx',ic',hc'⟩ := ha _ hδ
  have i : Integrable (fun z => |c' z - c z|) μ := ic'.abs
  refine ⟨a', _, har, ha'.trans de, fun z => d z * δ + |c' z - c z| * S.mass X,
    (hi.mul_const _).add (i.mul_const _), Eventually.of_forall ?_, ?_⟩
  · intro z
    apply ((hp z).gap_thru ..).trans
    rw [max_eq_left (hn z)]
    exact add_le_add_left (mul_le_mul_of_nonneg_left hx' (hn z)) _
  · rw [integral_add (hi.mul_const _) (i.mul_const _), integral_mul_const, integral_mul_const]
    unfold k at eδ
    linarith only [eδ,hδ,mul_le_mul_of_nonneg_right hc' (S.mass_nonneg X)]

end RollFlow
end
end OAI.NumberTheory.Langlands.FundamentalCurve
