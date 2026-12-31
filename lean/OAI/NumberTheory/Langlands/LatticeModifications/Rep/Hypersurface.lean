module

public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Calculus.LineDeriv.Basic

/-!
# Selecting coordinates on a level hypersurface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rep

open Function Module Filter Topology

variable {X ι O : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace O]

omit [FiniteDimensional ℝ X] in
lemma choose_coords (l : ι → X →ₗ[ℝ] ℝ)
    (hl : ∀ x, (∀ i, l i x = 0) → x = 0) (D : X →ₗ[ℝ] ℝ) (hd : D ≠ 0)
    (n) (hn : n < finrank ℝ X) :
    ∃ j : Fin n → ι, Surjective (fun x => (D x, fun i => l (j i) x)) := by
  induction n with
  | zero =>
    use Fin.elim0
    rintro ⟨r, u⟩
    obtain ⟨x, hx⟩ := LinearMap.surjective_of_ne_zero hd r
    exact ⟨x, Prod.ext hx (Subsingleton.elim ..)⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih (by omega)
    let m := D.prod (LinearMap.pi fun i => l (j i))
    have h : ¬ Injective m := by
      intro h
      have := LinearMap.finrank_le_finrank_of_injective h
      simp at this
      omega
    rw [injective_iff_map_eq_zero m] at h
    push Not at h
    obtain ⟨x, hx, ne⟩ := h
    obtain ⟨i, hi⟩ := not_forall.mp (mt (hl x) ne)
    use Fin.cons i j
    rintro ⟨r, u⟩
    obtain ⟨y, hy⟩ := hj (r, u ∘ Fin.succ)
    let z := y + ((u 0 - l i y) / l i x) • x
    have hz : m z = (r, u ∘ Fin.succ) := by
      simpa only [z, map_add, map_smul, hx, smul_zero, add_zero] using! hy
    refine ⟨z, Prod.ext (show D z = r from congrArg Prod.fst hz) (funext fun k => ?_)⟩
    change l (Fin.cons (α := fun _ => ι) i j k) z = u k
    cases k using Fin.cases with
    | zero => simp [z, div_mul_cancel₀ _ hi]
    | succ k =>
      rw [Fin.cons_succ]
      exact congrFun (congrArg Prod.snd hz) k

open scoped ContDiff

variable {Y : Type} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]

/-- `F` wears two hats: its first component cuts out a regular level hypersurface
(local image of `e`), its second tests candidate coordinates `c` on that surface.
We use surjectivity of its derivative as coordinate criterion. -/
structure Slice (e : O → X) (a : O) (F : X → ℝ × Y) (c : O → Y) : Prop where
  embedding : IsEmbedding e
  smooth : ContDiffAt ℝ ω F (e a)
  zero : c a = 0
  model (o) : F (e o) = (0, c o)
  onto : ∀ᶠ x in 𝓝 (e a), (F x).1 = 0 → x ∈ Set.range e
  regular : Surjective (fun x => (fderiv ℝ F (e a) x).1)
  dim : finrank ℝ X = finrank ℝ (ℝ × Y)

namespace Slice

variable {e : O → X} {a : O} {F : X → ℝ × Y} {c : O → Y} (h : Slice e a F c)
include h

/-- Coordinate criterion implies existence of a chart inverse, by IFT. -/
lemma make (hi : Surjective (fderiv ℝ F (e a))) :
    ∃ b : Y → O, (∀ᶠ o in 𝓝 a, b (c o) = o) ∧ (∀ᶠ y in 𝓝 0, c (b y) = y) ∧
      ContDiffAt ℝ ω (e ∘ b) 0 := by
  let u := (fderiv ℝ F (e a)).toLinearMap
  have hu : Bijective u :=
    ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank h.dim).mpr hi, hi⟩
  let E := (LinearEquiv.ofBijective u hu).toContinuousLinearEquiv
  have d : HasFDerivAt F E.toContinuousLinearMap (e a) :=
    (h.smooth.differentiableAt (by decide)).hasFDerivAt
  have p := h.smooth.hasStrictFDerivAt' d (by decide)
  let G := p.localInverse F E (e a)
  let i (y : Y) := ((0:ℝ), y)
  have z : F (e a) = i 0 := by rw [h.model, h.zero]
  have t : Tendsto i (𝓝 0) (𝓝 (F (e a))) :=
    z.symm ▸ tendsto_const_nhds.prodMk_nhds tendsto_id
  let : Nonempty O := ⟨a⟩
  let b (y) := invFun e (G (i y))
  have k : e ∘ b =ᶠ[𝓝 0] G ∘ i := by
    filter_upwards [(p.localInverse_tendsto.comp t).eventually h.onto,
      t.eventually p.eventually_right_inverse] with y hy eq
    exact invFun_eq (hy (congrArg Prod.fst eq))
  refine ⟨b, ?_, ?_, ?_⟩
  · filter_upwards [(h.embedding.continuous.tendsto a).eventually
      p.eventually_left_inverse] with o ho
    rw [model h] at ho
    exact (congrArg (invFun e) ho).trans (leftInverse_invFun h.embedding.injective o)
  · filter_upwards [k, t.eventually p.eventually_right_inverse] with y hy eq
    exact congrArg Prod.snd ((h.model _).symm.trans ((congrArg F hy).trans eq))
  · have s : ContDiffAt ℝ ω G (i 0) := by
      rw [← z]
      exact h.smooth.to_localInverse d (by decide)
    exact (s.comp 0 (contDiffAt_const.prodMk contDiffAt_id)).congr_of_eventuallyEq k

open Asymptotics

/-- Converse. Even having a section `b` with linear bounds suffices. Indeed
`F(e(b(y)))=(0, y)` implies the same equation up to little-o error when `F`
is replaced by its first order approximation (`d` below). Therefore `0×Y` is
in the range of the derivative: take directional limits and use closedness. -/
lemma recognize {b : Y → O} (z : b 0 = a) (t : Tendsto b (𝓝 0) (𝓝 a))
    (right : ∀ᶠ y in 𝓝 0, c (b y) = y)
    (control : (fun y => e (b y) - e a) =O[𝓝 0] (fun y => y)) :
    Surjective (fderiv ℝ F (e a)) ∧ ContDiffAt ℝ ω (e ∘ b) 0 := by
  let D := fderiv ℝ F (e a)
  let i := ContinuousLinearMap.inr ℝ ℝ Y
  have d : HasFDerivAt (fun y => D (e (b y))) i 0 := by
    rw [hasFDerivAt_iff_isLittleO]
    have l := (h.smooth.differentiableAt (by decide)).hasFDerivAt.isLittleO.comp_tendsto
      ((h.embedding.continuous.tendsto a).comp t)
    simp only [sub_zero, z]
    refine (l.trans_isBigO control).neg_left.congr' ?_ .rfl
    filter_upwards [right] with y hy
    simp [h.model, h.zero, hy, i, D]
  have j (y) : i y ∈ D.range := by
    apply D.range.closed_of_finiteDimensional.mem_of_tendsto
      (d.hasLineDerivAt y).tendsto_slope_zero
    exact Eventually.of_forall fun r => D.range.smul_mem _ (D.range.sub_mem ⟨_, rfl⟩ ⟨_, rfl⟩)
  have g : Surjective D := by
    rintro ⟨r, y⟩
    obtain ⟨x, hx⟩ := h.regular r
    subst r
    obtain ⟨u, hu⟩ := j (y - (D x).2)
    change D u = _ at hu
    exact ⟨u+x, by rw [map_add, hu]; exact Prod.ext (zero_add _) (sub_add_cancel ..)⟩
  obtain ⟨b', near, _, s⟩ := h.make g
  refine ⟨g, s.congr_of_eventuallyEq ?_⟩
  filter_upwards [right, t.eventually near] with y hy k
  rw [hy] at k
  exact congrArg e k.symm

end Slice
end OAI.NumberTheory.Langlands.LatticeModifications.Rep
