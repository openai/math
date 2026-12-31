module

public import OAI.NumberTheory.Langlands.OrbitsRestrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.ProfileSlice
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! Profile approximation through Lie. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Filter Topology
open scoped CompactlySupported

variable {B : Base} [B.R.NeutralTensor] [B.Valid] (T : Tower B) [T.Valid]
  [HaveSpectrum]



private def chords : Subalgebra ℝ C((full : T.Level).CompactPt, ℝ) where
  carrier := {f | ∀ᶠ q : LieQuotient T.K in atTop,
    ∃ g : C((lie q).CompactPt, ℝ), ∀ x, f x = g (restrictCompactPt (le_full (lie q)) x)}
  algebraMap_mem' c := Eventually.of_forall fun q => ⟨ContinuousMap.const _ c, fun x => rfl⟩
  add_mem' {f g} hf hg := by
    refine (Eventually.and hf hg).mono ?_
    rintro q ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨a+b, fun x => congrArg₂ (·+·) (ha x) (hb x)⟩
  mul_mem' {f g} hf hg := by
    refine (Eventually.and hf hg).mono ?_
    rintro q ⟨⟨a,ha⟩,⟨b,hb⟩⟩
    exact ⟨a*b, fun x => congrArg₂ (·*·) (ha x) (hb x)⟩

private theorem separates : (chords T).SeparatesPoints := by
  intro x y h
  have d : Disjoint ({x.pt} : Set (full : T.Level).Pt) {y.pt} := by
    simpa using CompactPt.pt_injective.ne h
  obtain ⟨q,hq⟩ := (restrictPt_disjoint isCompact_singleton isCompact_singleton d).exists
  let r := restrictCompactPt (le_full (lie q))
  have ne : r x ≠ r y := by
    apply ne_of_apply_ne CompactPt.pt
    change restrictPt (le_full (lie q)) x.pt ≠ restrictPt (le_full (lie q)) y.pt
    simpa using hq
  obtain ⟨X,gap⟩ := Function.ne_iff.mp
    (Point.coord_injective.ne (CompactPt.point_injective.ne ne))
  let g : C((lie q).CompactPt, ℝ) :=
    ⟨_,(Point.continuous_apply X).comp CompactPt.continuous_point⟩
  let f := g.comp ⟨r, continuous_restrictCompactPt (le_full (lie q))⟩
  refine ⟨_,⟨f,?_,rfl⟩,gap⟩
  refine (eventually_ge_atTop q).mono ?_
  intro q' hq'
  have i : lie q ≤ lie q' := hq'
  exact ⟨g.comp ⟨_, continuous_restrictCompactPt i⟩, fun z =>
    congrArg g (restrictCompactPt_trans i (le_full _) z).symm⟩

variable {T} [∀ L : T.Level, L.CompactLaws] {s : Finset Pitch}

private def clip (L : T.Level) (s : Finset Pitch) (f : C(L.CompactPt, ℝ)) : C_c(L.CompactPt, ℝ) where
  toFun := f * ⇑(L.octave s)
  continuous_toFun := f.continuous.mul (L.octave s).continuous
  hasCompactSupport' := (L.octave s).hasCompactSupport'.mul_left

theorem Forte.lyre {p} (hp : (full : T.Level).Forte s p) {ε : ℝ} (he : 0 < ε) :
    ∃ (q : LieQuotient T.K) (f : C_c((full : T.Level).CompactPt, ℝ))
      (g : C_c((lie q).CompactPt, ℝ)),
      (full : T.Level).Forte s f ∧ (lie q).Forte s g ∧
      |f-p| ≤ ε • (full : T.Level).octave s ∧
      ∀ x, f x = g (restrictCompactPt (le_full (lie q)) x) := by
  let L := (full : T.Level)
  obtain ⟨d,hd,floor⟩ := hp.lower
  obtain ⟨f,hf,b⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      (separates T) p.toContinuousMap (L.venue s).isCompact (lt_min he hd)
  have bd (x) (hx : x.label ∈ s) : |f x - p x| < ε ∧ |f x - p x| < d := lt_min_iff.mp (b x hx)
  obtain ⟨q,g,hg⟩ := Eventually.exists hf
  have e (x) : clip L s f x = clip (lie q) s g (restrictCompactPt (le_full _) x) := by
    change f x * L.octave s x = g _ * (lie q).octave s _
    rw [hg, L.octave_apply, (lie q).octave_apply, label_restrictCompactPt]
  have z : L.Forte s (clip L s f) := by
    constructor
    · intro x hx
      have u : d * L.octave s x ≤ p x := floor x
      change 0 < f x * L.octave s x
      rw [L.octave_apply, ite_eq_left hx, mul_one] at u ⊢
      linarith [(abs_lt.mp (bd x hx).2).1]
    · intro x hx
      change f x * L.octave s x = 0
      rw [L.octave_apply, ite_eq_right hx, mul_zero]
  refine ⟨q,_,_,z, ?_, ?_, e⟩
  · constructor
    · intro y
      obtain ⟨x,rfl⟩ := surjective_restrictCompactPt (le_full _) y
      rw [label_restrictCompactPt, ← e]
      exact z.pos x
    · intro y
      obtain ⟨x,rfl⟩ := surjective_restrictCompactPt (le_full _) y
      rw [label_restrictCompactPt, ← e]
      exact z.off x
  · intro x
    change |f x * L.octave s x - p x| ≤ ε * L.octave s x
    rw [L.octave_apply]
    split_ifs with hx
    · rw [mul_one, mul_one]
      exact (bd x hx).1.le
    · rw [hp.off x hx, mul_zero, mul_zero, sub_zero, abs_zero]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
