module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ImageContinuity

/-!
# Iterating the splitting

Three factors, for *p-adic Schanuel*. Also assembles `BandSplittingLaws`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand Set

section
variable [Digit] {Ω I : Type} {B : Batch Ω} {t : Therm}

namespace Station

section
variable [Core] [B.VanishingBatch] [Finite I]
    {S : Station B t} {p q x y : ComplexBand B t I}

lemma Inside.pane (hx : S.Inside x) (hp : S.Inside p) : x ⊓ p ∈ Icc (S.bottom I) p :=
  ⟨le_inf hx.lo hp.lo, inf_le_right⟩

omit [B.VanishingBatch] in
lemma prism_reach (s : IntervalComplements (S.bottom I) (S.top I) p q)
    (hx : x ∈ Icc (S.bottom I) p) (hy : y ∈ Icc (S.bottom I) q) :
    S.reachHt (x ⊔ y) = S.reachHt x + S.reachHt y := by
  rw [reachHt, s.length hx hy, reachHt, reachHt]
  abel

lemma ComplementarySubbands.reach (p0 : S.ComplementarySubbands p q) (hx : S.Inside x) :
    S.reachHt x = S.reachHt (x ⊓ p) + S.reachHt (x ⊓ q) := by
  rw [← prism_reach p0.shard (hx.pane p0.red) (hx.pane p0.blue), p0.regen hx]

lemma ComplementarySubbands.proj_sup (p0 : S.ComplementarySubbands p q) (hx : S.Inside x) (hy : S.Inside y) :
    (x ⊔ y) ⊓ p = (x ⊓ p) ⊔ (y ⊓ p) ∧ (x ⊔ y) ⊓ q = (x ⊓ q) ⊔ (y ⊓ q) := by
  have ok {p x y : ComplexBand B t I} (a : x ∈ Icc (S.bottom I) p) (b : y ∈ Icc (S.bottom I) p) :
      x ⊔ y ∈ Icc (S.bottom I) p :=
    ⟨a.1.trans le_sup_left,sup_le a.2 b.2⟩
  have l := ok (hx.pane p0.red) (hy.pane p0.red)
  have r := ok (hx.pane p0.blue) (hy.pane p0.blue)
  have e := congrArg₂ (· ⊔ ·) (p0.regen hx) (p0.regen hy)
  rw [← e, sup_sup_sup_comm]
  exact ⟨p0.shard.left l r, p0.shard.right l r⟩

variable {ξ : Splits}
omit [B.VanishingBatch]
lemma calm_s (g : Generic S.K S.N S.W ξ) : S.Calm ξ.s := ⟨ξ.pos_s, ξ.lt, g.1⟩
lemma calm_a (g : Generic S.K S.N S.W ξ) : S.Calm ξ.a := ⟨ξ.pos, ξ.lt_a, g.2⟩

end

variable [Stove] [B.VanishingBatch] {S : Station B t} {P : PairGauge} {σ : ℕ → ℝ} {ξ : Splits}
  [Finite I] {x y : ComplexBand B t I}

namespace Ready

variable (h : S.Ready P σ)
include h

lemma slot_in (r) : S.Inside (S.slot I ξ r) := by
  fin_cases r
  · exact h.bulb_in _
  · exact (h.bulb_in _).inf (h.veil_in _)
  · exact h.veil_in _

lemma combine_in (x : Fin 3 → ComplexBand B t I) (hx : ∀ i, S.Inside (x i)) :
    S.Inside (S.combine ξ x) :=
  ((hx _).inf (h.slot_in _) |>.sup ((hx _).inf (h.slot_in _))).sup ((hx _).inf (h.slot_in _))

variable [StateSpace.DialLaw] (g : Generic S.K S.N S.W ξ)
include g

lemma prism_s : S.ComplementarySubbands (S.bulb I ξ.s) (S.veil I ξ.s) := h.current_prism (calm_s g)
lemma prism_a : S.ComplementarySubbands (S.bulb I ξ.a) (S.veil I ξ.a) := h.current_prism (calm_a g)

lemma red_red (hx : S.Inside x) :
    x ⊓ S.slot I ξ 0 ⊔ x ⊓ S.slot I ξ 1 = x ⊓ S.bulb I ξ.a := by
  have q := (h.prism_s g).regen (hx.inf (h.bulb_in ξ.a))
  rwa [inf_assoc, inf_eq_right.mpr (h.bulb_anti ξ.le), inf_assoc] at q

lemma blue_blue (hx : S.Inside x) :
    x ⊓ S.slot I ξ 1 ⊔ x ⊓ S.slot I ξ 2 = x ⊓ S.veil I ξ.s := by
  have q := (h.prism_a g).regen (hx.inf (h.veil_in ξ.s))
  rwa [inf_assoc, inf_comm (S.veil I ξ.s), inf_assoc _ (S.veil I ξ.s),
    inf_eq_right.mpr (h.veil_mono ξ.le)] at q

lemma combine_head (hx : S.Inside x) :
    S.combine ξ ![x,x,y] = x ⊓ S.bulb I ξ.a ⊔ y ⊓ S.veil I ξ.a :=
  congrArg₂ (· ⊔ ·) (h.red_red g hx) rfl

lemma combine_tail (hy : S.Inside y) :
    S.combine ξ ![x,y,y] = x ⊓ S.bulb I ξ.s ⊔ y ⊓ S.veil I ξ.s :=
  (sup_assoc ..).trans (congrArg₂ (· ⊔ ·) rfl (h.blue_blue g hy))

lemma combine_view (x : Fin 3 → ComplexBand B t I) (hx : ∀ i, S.Inside (x i)) :
    (∀ r, S.combine ξ x ⊓ S.slot I ξ r = x r ⊓ S.slot I ξ r) ∧
    S.reachHt (S.combine ξ x) = ∑ r, S.reachHt (x r ⊓ S.slot I ξ r) := by
  let p r := x r ⊓ S.slot I ξ r
  have u (r) : p r ∈ Icc (S.bottom I) (S.slot I ξ r) := (hx r).pane (h.slot_in r)
  have a : S.slot I ξ 0 ≤ S.bulb I ξ.a := h.bulb_anti ξ.le
  have b : S.slot I ξ 1 ≤ S.bulb I ξ.a := inf_le_left
  have ab : p 0 ⊔ p 1 ∈ Icc (S.bottom I) (S.bulb I ξ.a) :=
    ⟨(u 0).1.trans le_sup_left, sup_le ((u 0).2.trans a) ((u 1).2.trans b)⟩
  have v : p 1 ∈ Icc (S.bottom I) (S.veil I ξ.s) :=
    ⟨(u 1).1,(u 1).2.trans inf_le_right⟩
  have s := (h.prism_s (I := I) g).shard
  have t := (h.prism_a (I := I) g).shard
  have e : S.combine ξ x ⊓ S.bulb I ξ.a = p 0 ⊔ p 1 := t.left ab (u 2)
  constructor
  · intro r
    change _ = p r
    fin_cases r
    · have f := s.left (u 0) v
      rw [← e, inf_assoc, inf_eq_right.mpr (h.bulb_anti ξ.le)] at f
      exact f
    · change _ ⊓ (S.bulb I ξ.a ⊓ S.veil I ξ.s) = p 1
      rw [← inf_assoc, e]
      exact s.right (u 0) v
    · exact t.right ab (u 2)
  · rw [Fin.sum_univ_three]
    exact (prism_reach t ab (u 2)).trans (congrArg₂ _ (prism_reach s (u 0) v) rfl)

lemma mosaic : S.Mosaic I ξ where
  facet := h.slot_in
  ab := by
    have q := (h.prism_s (I := I) g).regen (h.bulb_in ξ.a)
    rwa [inf_eq_right.mpr (h.bulb_anti ξ.le)] at q
  bc := by
    have q := (h.prism_a (I := I) g).regen (h.veil_in ξ.s)
    rwa [inf_eq_right.mpr (h.veil_mono ξ.le), inf_comm] at q
  combine_in := h.combine_in _
  select hx := (h.combine_view g _ hx).1
  uniform hx := by rw [combine, h.red_red g hx]; exact (h.prism_a g).regen hx
  reach hx := (h.combine_view g _ hx).2

omit g

lemma carousel : S.BandClosureLaws I where
  base := h.bottom_in
  summit := h.top_in
  close hx hy := ⟨hx.inf hy,hx.sup hy⟩
  rank hx := hx.rank
  diluted p := ⟨h.iris_in p, h.hood_in p⟩
  bulb_anti := h.bulb_anti
  veil_mono := h.veil_mono
  splinter := h.splinter
  mosaic := h.mosaic

lemma revolves : S.BandSeparation where
  bulb_read := h.bulb_read
  reserve_anti := h.reserve_anti
  countable := h.countable
  carousel _ _ := h.carousel

end Ready
end Station
end

theorem BandSplittingLaws.of_prerequisites [Stove] [StateSpace.DialLaw] : BandSplittingLaws where
  toFacts := inferInstance
  revolves h := h.revolves

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
