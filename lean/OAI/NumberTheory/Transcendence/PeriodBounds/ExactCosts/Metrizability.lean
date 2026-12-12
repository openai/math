module

public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Motion
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.Scale

/-!
## Metrizability on the price spaces

For the movement argument we adapt OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Motion
and OAI.NumberTheory.Transcendence.PadicSchanuel.ThermalPrice.Motion, removing an embedding requirement in the latter.
-/

@[expose] public section
noncomputable section

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts

open Tensor Tensor.Flat Filter Topology
open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice

open TopologicalSpace

local instance (S X : Type) [Countable S] [Finite X] : Countable (Layout S X) := by
  let miss (L : Layout S X) (x y : X) := {s : S | ¬ L.rel s x y}
  have finite L x y : (miss L x y).Finite := L.finite_supp.subset (fun _ h => ⟨x,y,h⟩)
  let idx L x y := (finite L x y).toFinset
  suffices Function.Injective idx from this.countable
  intro L M h
  ext s x y
  have h' := congrArg (fun t => s ∈ t x y) h
  apply not_iff_not.mp
  simpa [idx, miss] using h'

/-- Countable probes suffice to separate tensors with mobility & coefficient
continuity, ensuring second countability in the pointwise topology. -/
lemma probes {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {F : Type} [NormedField F] [SeparableSpace F]
    (P : T → ∀ {X : Type} [Finite X] [Nonempty X], Layout Plane X → (X → F) → ℝ)
    (hctrl : ∀ {X : Type} [Finite X] [Nonempty X] t (L : Layout Plane X) f (d : ℝ),
      (∀ s, dist s (f s) ≤ d) → ∀ y : X → F,
      |Real.log (P t (L.map f) y) - Real.log (P t L y)| ≤ d * bits X * Real.log 2)
    (hpos : ∀ {X : Type} [Finite X] [Nonempty X] t L {y : X → F}, y ≠ 0 → 0 < P t L y)
    (hzero : ∀ {X : Type} [Finite X] [Nonempty X] t (L : Layout Plane X), P t L 0 = 0)
    (hcont : ∀ {X : Type} [Finite X] [Nonempty X] t (L : Layout Plane X), Continuous (P t L))
    (hcomap : ∀ {X Y : Type} [Finite X] [Nonempty X] [Finite Y] [Nonempty Y] t
      (L : Layout Plane X) (e : Y ≃ X) y, P t (L.comap e) (y ∘ e) = P t L y)
    (hext : ∀ t u, (∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) y,
      P t L y = P u L y) → t = u)
    (heval : ∀ {X : Type} [Finite X] [Nonempty X] (L : Layout Plane X) y,
      Continuous fun t => P t L y) :
    SecondCountableTopology T := by
  let v := denseSeq Plane
  have step (n : ℕ) (s : Plane) : ∃ z, dist s (v z) < 1/((n:ℝ)+1) :=
    (denseRange_denseSeq _).exists_dist_lt s (by positivity)
  choose f hf using step
  have approx {X : Type} [Finite X] [Nonempty X] t (L : Layout Plane X) y :
      Tendsto (fun n => P t ((L.map (f n)).map v) y) atTop (𝓝 (P t L y)) := by
    by_cases h : y = 0
    · simp [h,hzero]
    simp only [← Layout.map_comp]
    suffices Tendsto (fun n => Real.log (P t (L.map (v ∘ f n)) y)) atTop
        (𝓝 (Real.log (P t L y))) by
      simpa only [Real.exp_log (hpos t _ h)] using this.rexp
    refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg)
      (fun n => (Real.dist_eq _ _).trans_le (hctrl t L (v ∘ f n) _ (fun s => (hf n s).le) y)) ?_)
    simpa using (((tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).mul_const (bits X)).mul_const
      (Real.log 2))
  let probe t (n : ℕ) (L : Layout ℕ (Fin (n+1))) (k : ℕ) :=
    P t (L.map v) (denseSeq (Fin (n+1) → F) k)
  have c : Continuous probe :=
    continuous_pi fun _ => continuous_pi fun _ => continuous_pi fun _ => heval _ _
  suffices Function.Injective probe from
    (c.isClosedEmbedding this).isEmbedding.isInducing.secondCountableTopology
  intro t u h
  refine hext t u ?_
  intro X _ _ L y
  obtain ⟨_ | n, ⟨e⟩⟩ := Finite.exists_equiv_fin X
  · exact Fin.elim0 (e (Classical.arbitrary X))
  rw [← hcomap t L e.symm, ← hcomap u L e.symm]
  refine tendsto_nhds_unique_of_eventuallyEq (approx ..) (approx ..) (.of_forall fun k => ?_)
  exact congrFun ((denseRange_denseSeq _).equalizer (hcont ..) (hcont ..)
    (congrFun (congrFun h n) ((L.comap e.symm).map (f k)))) _

scoped instance thermalSecond (t : ℝ) :
    SecondCountableTopology (Thermal t) := by
  apply probes (F := ℂ) (fun P => P.ρ) _
    (fun P L => P.pos L) (fun P => P.zero) (fun P => P.continuous)
    (fun P => P.comap) (fun _ _ => Thermal.ext) (fun L => Thermal.continuous_iff.mp continuous_id L)
  intro X _ _ P L f d h y
  simpa [Thermal.log] using P.log_motion L f id (d := d)
    (fun s _ => dist_comm (f s) s ▸ h s) y

section
variable {F : Type} [Field F] {S X : Type} [Finite X] [Nonempty X] {t : ℝ}

lemma batchMotion [DecidableEq X] (L : Layout S X) (f g : S → Plane) {d : ℝ}
    (h : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d) :
    OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.TensorSupplyBound ((L.map f).prod (L.map g)) (vec (1 : Matrix X X F)) (d * bits X) := by
  let b := L.finite_supp.toFinset
  let (s : S) : Fintype (L.Leg s) := Fintype.ofFinite _
  let W : Wires Plane := .mk (↥b) (f ∘ Subtype.val) (g ∘ Subtype.val) (fun s => L.Leg s.val)
  let N := (L.map f).prod (L.map g)
  refine ⟨insert 0 N.finite_supp.toFinset, Finset.insert_nonempty .., ?_, d * bits X, Unit, inferInstance,
    fun _ => vec 1, fun _ => W, ?_, ?_, fun _ => ⟨?_,?_⟩⟩
  · simp [N]
  · simp [bits]
  · simp
  · have : ∑ s : ↥b, bits (L.Leg s) = bits X := by
      rw [← leg_bits L, ← Finset.sum_attach b (fun s => bits (L.Leg s)), Finset.attach_eq_univ]
    rw [← this, Finset.mul_sum]
    change ∑ s : ↥b, dist (f s) (g s) * bits (L.Leg s) ≤ _
    exact Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_right
      (h s.1 (L.finite_supp.mem_toFinset.mp s.2)) (bits_nonneg _)
  · let j (p : X × X) : W.Index := fun s => (L.coord s.val p.1, L.coord s.val p.2)
    rw [show vec (1 : Matrix X X F) = fun p => W.tensor F (j p) by
      ext ⟨x,y⟩
      change (if x = y then (1 : F) else 0) = ∏ s : ↥b, wire _ F (L.coord s x,L.coord s y)
      split_ifs with h
      · subst x; simp [wire]
      · obtain ⟨s,hne⟩ := Function.ne_iff.mp
          ((L.legEquivOn b (by simp [b])).injective.ne h)
        exact (Finset.prod_eq_zero (Finset.mem_univ s) (ite_eq_right hne)).symm]
    exact Layout.res_pull _ (fun s _ _ h i =>
      ⟨fun he => (L.at_coord i.val) _ _ (h.1 i.val he.symm),
       fun he => (L.at_coord i.val) _ _ (h.2 i.val he.symm)⟩)

lemma logMotionₚ [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F] (P : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice F t) (L : Layout S X) (f g : S → Plane) {d : ℝ}
    (h : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d) (x : X → F) :
    |P.log (L.map f) x - P.log (L.map g) x| ≤ d * bits X * Real.log 2 := by
  classical
  cases nonempty_fintype X
  have step (f g : S → Plane) (h : ∀ s ∈ L.supp, dist (f s) (g s) ≤ d)
      {y : X → F} (hy : y ≠ 0) :
      P.log (L.map f) y - P.log (L.map g) y ≤ d * bits X * Real.log 2 := by
    rw [sub_le_iff_le_add, ← Real.exp_le_exp, Real.exp_add, P.exp_log _ hy, P.exp_log _ hy,
      mul_comm (_ * bits X), ← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
    simpa using P.batch (batchMotion L f g h) y
  have h' := fun s a => (dist_comm ..).trans_le (h s a)
  by_cases hx : x = 0
  · simpa [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log, OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.zero,hx] using
      (abs_nonneg _).trans (abs_sub_le_iff.mpr ⟨step _ _ h one_ne_zero, step _ _ h' one_ne_zero⟩)
  exact abs_sub_le_iff.mpr ⟨step _ _ h hx, step _ _ h' hx⟩

end

scoped instance thermalₚSecond (F : Type) [NormedField F] [SeparableSpace F]
    [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue F] [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue.IsNorm F] (t : ℝ) :
    SecondCountableTopology (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice F t) := by
  apply probes (F := F) (fun P => P.ρ) _
    (fun P L => P.pos L) (fun P => P.zero) (fun P => P.continuous)
    (fun P => P.comap) (fun _ _ => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.ext) (fun L => OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.continuous_const_ρ t L)
  intro X _ _ P L f d h y
  simpa [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.NonarchimedeanPrice.log] using logMotionₚ P L f id (d := d)
    (fun s _ => dist_comm (f s) s ▸ h s) y

end OAI.NumberTheory.Transcendence.PeriodBounds.ExactCosts
