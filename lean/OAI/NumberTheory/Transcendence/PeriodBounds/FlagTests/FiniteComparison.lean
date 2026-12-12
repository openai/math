module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.TemperatureComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.ColdSwitches
public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FieldUpperBound
import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixLaws

/-!
# Finite comparison

One-bin upper bound with cold sector price, by the thermal
sector formulas and a norm calculation. Cf. Conjecture.Template.Bin
and OAI.NumberTheory.Transcendence.PeriodRelations.Score.Thermal.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests

open OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice Tensor Tensor.Flat OAI.NumberTheory.Transcendence.PeriodRelations.Score Filter Topology
open GHZ (Bin Tile)

class Slate : Prop where
  upper [PadicSchanuel.LocalWeights.HasFullValueGroup] {t : ℝ} (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice ℂ t)
    {X : Type} [Fintype X] [Nonempty X] (L : Layout Plane X) (u : X → ℂ) (hu : u ≠ 0)
    (s : X → ℝ) (hs : IsScore L s)
    (d : X → ℂ) (hd : L.Pure d) (hn : ∀ i, d i ≠ 0)
    (hv : ∀ i, t * Real.log (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (d i)) = s i)
    (b : ℝ)
    (h : ∀ n, 0 < n → ∀ q : Sector L n, piece q u ≠ 0 →
      P.log (L.pow n) (piece q u) + total s n (sample q) ≤ n * b) :
    P.log L (d * u) ≤ b

variable [Slate] {v : Profile} {R : Subfield ℂ} {σ : ℂ →+* ℂ} {o : Wheel}
variable {X : Type} [Fintype X] [Nonempty X]

lemma Skirt.scored (h : Skirt v R σ o)
    (L : Layout Plane X) (u : X → ℂ) (hu : u ≠ 0)
    (field : ∀ i, u i ∈ R)
    (int : o.fire ≠ .arch → ∀ i, o.v (σ (u i)) ≤ 1)
    (s : X → ℝ) (hs : IsScore L s) (p : Plane) (ha : L.At p s) :
    Real.log (o.cost L (fun i => cash o.fire (s i / o.t) * σ (u i))) ≤
      fee v L u s + fluid o.fire (o.t * Real.log (eu (σ ∘ u))) := by
  induction o using Wheel.split with
  | arch b =>
    exact thermal_upper_field b.price v R.subtype (σ.comp R.subtype)
      (fun M T => (h M (R.subtype ∘ T) (fun i => (T i).property)).1 rfl)
      hs (fun i => ⟨u i, field i⟩)
  | frost k b =>
    have na : ValuationType.frost k ≠ .arch := nofun
    rw [show fluid .. = 0 from rfl, add_zero]
    refine Slate.upper b.price L (σ ∘ u)
      (fun e => hu (funext fun i => σ.injective (by rw [Pi.zero_apply,map_zero]; exact congrFun e i)))
      s hs (fun i => cash (.frost k) (s i / b.t))
      (ha.then_apply (fun x => cash _ (x / b.t))).pure (fun _ => cash_ne _ _) (fun i => ?_) _ ?_
    · rw [show OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν _ = Real.exp _ from v_cash (.frost k) _, Real.log_exp,
        mul_div_cancel₀ _ b.tpos.ne']
    intro n hn q ne
    rw [← piece_map] at ne ⊢
    have base : ∀ i, piece q u i ∈ R := by
      intro i
      rw [piece, Pi.mul_apply, tpow_apply, mask]
      split
      · rw [mul_one]; exact prod_mem fun _ _ => field _
      · simp
    have norm : ∀ i, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν (σ (piece q u i)) ≤ 1 := by
      intro i
      rw [piece, Pi.mul_apply, tpow_apply, mask]
      split
      · rw [mul_one,map_prod,map_prod]
        exact Finset.prod_le_one₀ (fun _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.ν.nonneg _) (fun _ _ => int na _)
      · simp
    have nz : piece q u ≠ 0 := fun e => ne (by rw [e]; ext; simp)
    exact (add_le_add_left (Real.log_le_log (b.price.pos _ ne)
          ((h _ _ base).2 na norm)) _).trans
      ((fee_le_iff_sector hs hu).mp le_rfl n hn q nz)

lemma Skirt.canopy (h : Skirt v R σ o) (hv : v.Tight)
    {p q : Tile X}
    (hp : InMat R p.gen.mat) (hq : InMat R q.gen.mat)
    (hx : Shines o.fire p) (hy : Shines o.fire q)
    (a : Bin p.gen.portLayout q.gen.portLayout) (s : ℝ) :
    ThermalShift v σ o p q a s := by
  let u := vec (a.gen p q).mat
  have e : σ ∘ u = vec (a.gen (voyage σ p) (voyage σ q)).mat := by
    rw [← map_bin]; rfl
  let z := ticker (voyage σ p) (voyage σ q) a o.fire o.t s
  have zmat : vec z.mat =
      fun i => cash o.fire (a.score p q s i.2 / o.t) * σ (u i) := by
    ext i
    exact (ticker_mat (voyage σ p) (voyage σ q) a ..).trans
      (congrArg (_ * ·) (congrFun e.symm i))
  have n : eu (σ ∘ u)^2 = 2 * Fintype.card X := by
    rw [e, Bin.eu_sq, (hx σ).eu,(hy σ).eu,two_mul]
  have bounded (na : o.fire ≠ .arch) (i) : o.v (σ (u i)) ≤ 1 := by
    rw [show σ (u i) = _ from congrFun e i]
    exact entries_bin (P := (o.v · ≤ 1)) (by simp)
      ((hx σ).integral _ (.refl _) na) ((hy σ).integral _ (.refl _) na) a i.1 i.2
  have height (r) :
      Real.log (o.face z r) ≤ fee v (a.dst.scene (o.side.hub r) X) u
        (fun i => a.score p q s i.2)
        + fluid o.fire (o.t/2 * Real.log (2 * Fintype.card X)) := by
    rw [Wheel.face,dite_eq_left (by infer_instance), zmat, ← n, Real.log_pow,
      show o.t/2 * (↑(2:ℕ) * Real.log (eu (σ ∘ u))) = o.t * Real.log (eu (σ ∘ u)) by push_cast; ring]
    exact h.scored _ _ (a.gen p q).vec_ne
      (fun i => inMat_bin hp hq a i.1 i.2)
      bounded _
      (((a.isScore p q s).map wall).pull (Layout.local_snd _ _))
      (wall a.y) (fun _ _ r => tag_at p q a s _ _ (r.2 _ rfl))
  refine ⟨height, le_of_tendsto_of_tendsto' (o.tends_fee z)
    (((a.gen p q).tendsto_coldVolume hv (a.isScore p q s) o.side).add_const _) fun r => ?_⟩
  change Real.log (o.face z r) - _ ≤ fee v (a.dst.scene _ X) u _ - _ + _
  refine (tsub_le_tsub_right (height r) _).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity),Wheel.offset]
  unfold fluid
  cases o.fire <;> dsimp only <;> apply le_of_eq <;> ring!

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests
