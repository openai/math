module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ShearDisplacement
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Box
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.NormalizedStates
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandIntervals


public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

/-- Library proof environment (for the solution side). -/
class Stove : Prop where
  scalars : FullBand.Scalars
  tensor : StateSpace.TensorFacts
  complex : StateSpace.ComplexFacts
  act : StateSpace.ActLaw
  actBlock : StateSpace.ActBlockLaw
  maxwell : StateSpace.MaxwellFacts

attribute [instance low] Stove.scalars Stove.tensor Stove.complex Stove.act Stove.actBlock
  Stove.maxwell

theorem Stove.of_prerequisites [FullBand.Scalars] [StateSpace.TensorFacts] [StateSpace.ComplexFacts]
    [StateSpace.ActLaw] [StateSpace.ActBlockLaw] [StateSpace.MaxwellFacts] : Stove :=
  ⟨inferInstance,inferInstance,inferInstance,inferInstance,inferInstance,inferInstance⟩

section

variable [Stove] [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
  {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ}
  {I : Type}

section
variable [Fintype I] [DecidableEq I]

lemma saturated_wire {g : Ω → Matrix I I ℂ} (hg : ∀ᶠ ω in B.U, IsUnit (g ω))
    (x y : ComplexBand B t I) :
    (x.wire g).Saturated (y.wire g) ↔ x.Saturated y := by
  rw [wire_eq_label, wire_eq_label, label_eq_act, label_eq_act, saturated_act]
  simpa [Matrix.isUnit_iff_isUnit_det, StateSpace.det_realify,
    Matrix.det_nonsing_inv, Ring.inverse_eq_inv] using hg

lemma saturated_jack {g : Matrix I I (UltraGerm B.U ℂ)} (hg : IsUnit g) (x y : ComplexBand B t I) :
    (actByGerm g x).Saturated (actByGerm g y) ↔ x.Saturated y := by
  obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
  rw [jack_flicker hg, jack_flicker hg, saturated_wire (isUnit_flicker.mp hg)]

lemma maxwell_jack {g : Matrix I I (UltraGerm B.U ℂ)} (hg : IsUnit g)
    {x : ComplexBand B t I} (hx : x.Maxwell) : (actByGerm g x).Maxwell := by
  obtain ⟨g,rfl⟩ := matrixGerm_surjective B.U g
  rw [jack_flicker hg]
  exact hx.wire (isUnit_flicker.mp hg)

end

namespace Station

section
variable [Finite I] {x y : ComplexBand B t I}

lemma Inside.inf (hx : S.Inside x) (hy : S.Inside y) : S.Inside (x ⊓ y) :=
  ⟨hx.mx.inf hy.mx, le_inf hx.lo hy.lo, inf_le_left.trans hx.hi⟩

lemma Inside.sup (hx : S.Inside x) (hy : S.Inside y) : S.Inside (x ⊔ y) :=
  ⟨hx.mx.sup hy.mx, hx.lo.trans le_sup_left, sup_le hx.hi hy.hi⟩

/-- Full-contrast assignments inside. -/
structure Luminous (S : Station B t) (x : ComplexBand B t I) : Prop extends S.Inside x where
  sat : (S.bottom I).Saturated x

end

namespace Ready

variable (h : S.Ready P σ)
include h

section
variable [Finite I]

lemma bright_family {d : I → ℤ × ℤ} (hd : ∀ i, Grid.In S.N (d i)) :
    S.Luminous (cfamily fun i => S.W.node (d i)) := by
  have sat := Saturated.cfamily (fun i => h.saturated base_in (hd i) (hd i).lower)
  exact ⟨⟨Maxwell.cfamily fun i => h.node_mx (hd i), sat.le,
    cfamily_le_iff.mpr fun i => h.node_le (hd i) summit_in (hd i).upper⟩, sat⟩

lemma bright_const {p} (hp : Grid.In S.N p) : S.Luminous (S.const I p) :=
  h.bright_family (d := fun _ => p) (fun _ => hp)

lemma bright_top : S.Luminous (S.top I) := h.bright_const summit_in

lemma bright_rim (s : Side) {d : I → ℤ} (hd : InScale S.N d) : S.Luminous (S.rim s d) :=
  h.bright_family (fun i => side_in s (hd i) base_mem)

end

variable [Fintype I] [DecidableEq I] {g : Matrix I I (UltraGerm B.U ℂ)} {x : ComplexBand B t I}

lemma inside_jack (c : Clear S.K g) (hx : S.Inside x) : S.Inside (actByGerm g x) where
  mx := maxwell_jack c.unit hx.mx
  lo := by rw [← h.jack_bottom c]; exact (actByGerm g).monotone hx.lo
  hi := by rw [← h.jack_top c]; exact (actByGerm g).monotone hx.hi

lemma bright_jack (c : Clear S.K g) (hx : S.Luminous x) : S.Luminous (actByGerm g x) where
  toInside := h.inside_jack c hx.toInside
  sat := by rw [← h.jack_bottom c, saturated_jack c.unit]; exact hx.sat

lemma bright_total (X : S.AdaptedOrientations I) : S.Luminous X.total := by
  rw [AdaptedOrientations.total, tableau, ← jack_flicker X.clear.unit]
  exact h.bright_jack X.clear (h.bright_family
    (d := fun i => (X.deg .plus i, X.deg .minus i))
    (fun i => ⟨X.range .plus i,X.range .minus i⟩))

lemma bright_face (s : Side) {F : Tape _ I} (hf : Fits S.N F) :
    S.Luminous (S.face s F) := by
  obtain ⟨d,A,a,c⟩ := hf.clear S.K
  rw [h.read s hf a c]
  exact h.bright_jack c (h.bright_rim s (a.fits_iff.mp hf))

omit [Fintype I] [DecidableEq I] in
lemma edge_sq (s : Side) {p q : ℤ} (hp : p ∈ Set.Icc (-(S.N:ℤ)) S.N)
    (hq : q ∈ Set.Icc (-(S.N:ℤ)) S.N) (le : p ≤ q) :
    (S.edge s p).sq (S.edge s q) =
      algebraMap ℝ _ ((q - (p : ℝ)) * t.width ^ 2) := by
  unfold edge
  rw [h.toCore.sq (side_in s hp base_mem) (side_in s hq base_mem), mul_comm]
  have neg : (p : ℝ) - q ≤ 0 := sub_nonpos.mpr (by exact_mod_cast le)
  cases s <;> simp only [Side.pair, sub_self, abs_zero, abs_of_nonpos neg, neg_sub,
    zero_add, add_zero]

lemma facets : S.Facets I where
  shard := h.shard
  fixed hg _ hp := by rw [← jack_flicker hg.unit, h.fix hg hp]
  axis s _ hf := ⟨(h.bright_face s hf).toInside, (h.face_on s hf).2⟩
  recipe s _ hf _ := h.recipe s hf
  equivariant s _ hf _ hg := by rw [h.face_push s hf hg, jack_flicker hg.unit]
  reflect s _ _ hf hg r := h.reflect s hf hg r
  meet_join s _ _ hf hg _ hc _ _ ha hb := h.meet_join s hf hg hc ha hb
  localizing := h.bright_top.sat
  interval X := ⟨(h.bright_total X).toInside, (h.bright_total X).sat⟩
  one_side := h.one_side
  both := h.both
  dist := h.sq
  twice X r _ hg hre := by
    rw [← jack_flicker hg.unit, ← jack_flicker hg.unit, h.twice X r hg hre]
  shear X s _ _ ne le _ hz := by
    rw [h.swing_icon X s ne le hz, h.edge_sq s (X.range s _) (X.range s _) le, mul_assoc,
      map_mul _ 2, map_ofNat]

end Ready
end Station

end

theorem SeparatedOrientations.of_prerequisites [Stove] : SeparatedOrientations := by
  refine ⟨inferInstance, ?_⟩
  intro _ _ _ _ _ _ _ _ h _ _ _
  exact h.facets

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
