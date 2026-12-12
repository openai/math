module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.RowMaps
public import OAI.NumberTheory.Transcendence.Schanuel.Circuit.CenterMap
public import OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.Interpolation
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ActionLaws
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Interpolation
import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Growth

/-!
# Construction of palettes

`exists_rowMaps` supplies the palette with its tail-control law,
on the balanced component of an appropriately equipped system
of wires.

This last step adds the W-center compatibility (a submean
inequality allows integrating our asymptotic order comparisons),
the shear estimate (first on bounded strips, then by clipping),
and the passage to the balanced component (packing and testing by
squared distances).
-/

noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open Circuit Presentation ShiftedLattice Filter

universe u

variable {ι : Type} {w : ThermalScale ι}
variable {A M : ThermalReg w} {J : Type}

open CAT LatticeAction MatrixIso ProjectionLaws MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ## Integrating the comparisons -/

private theorem below_wCenter {Y : Type*} [Lattice Y] [Book Y] [MetricSpace Y]
    [Priced Y] [WSpace Y] [WOrder Y]
    (u v : ℝ → C(Circle, Y))
    (h : ∀ z, Below (fun r => u r z) (fun r => v r z))
    (hu : ∀ z, Antitone (fun r => u r z))
    (hv : ∀ z, Monotone (fun r => v r z)) :
    Below (fun r => wCenter (u r)) (fun r => wCenter (v r)) := by
  let G r z := gap (u r z) (v r z)
  have hG (r) : Continuous (G r) :=
    continuous_gap_comp (u r).continuous (v r).continuous
  unfold Below
  refine squeeze_zero (fun _ => gap_nonneg ..) (fun r => gap_wCenter_le (u r) (v r)) ?_
  rw [← integral_zero (α := Circle) (μ := circleMeasure) ℝ]
  apply tendsto_integral_filter_of_dominated_convergence (G 0)
  · exact .of_forall fun r => (loop_integrable (hG r)).aestronglyMeasurable
  · filter_upwards [eventually_ge_atTop 0] with r hr
    refine .of_forall fun z => ?_
    rw [Real.norm_of_nonneg (gap_nonneg ..)]
    exact (gap_mono_left (hu z hr) _).trans (gap_anti_right _ (hv z hr))
  · exact loop_integrable (hG 0)
  · exact .of_forall h

section Raw

variable {X : ThermalReg w → Type u}
  [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  [∀ A, MetricSpace (X A)] [Anchor X]

section

variable [Gallery X] [LatticeAction X]
variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]
variable [∀ A, CompleteSpace (X A)]
variable [∀ A, WSpace (X A)] [∀ A, WOrder (X A)] [PreservesInterpolation X]

private theorem blend_wCenter [Finite J] (p : Panel M J)
    (u : J → C(Circle, X A)) (v : C(Circle, X (M ◇ A)))
    (h : ∀ z, p.blend (fun j => u j z) = v z) :
    p.blend (fun j => wCenter (u j)) = wCenter v := by
  have loop (z) : p.RowInterpolation (fun j => u j z) (v z) := by
    rw [← h]
    exact p.paint_blend _
  let wash j r : C(Circle, X (M ◇ A)) :=
    ⟨_, (isometry_pack_left (p.tone X j r)).continuous.comp (u j).continuous⟩
  have c j r :
      p.tone X j r ⊠ wCenter (u j) = wCenter (wash j r) := by
    rw [← wCenter_const (p.tone X j r)]
    exact PreservesInterpolation.wMap_pack.map _ _ _ (fun _ => rfl)
  have hm j z : Monotone (fun r => wash j r z) :=
    fun _ _ e => le_pack (p.tone_mono X j e) le_rfl
  symm
  apply Panel.RowInterpolation.eq
  constructor
  · intro j
    simp only [c]
    exact below_wCenter _ _ (fun z => (loop z).low j)
      (fun z _ _ e => hm j z (neg_le_neg e)) (fun _ => monotone_const)
  · intro j
    simp only [c]
    exact below_wCenter _ _ (fun z => (loop z).high j)
      (fun _ => antitone_const) (hm j)

variable (X)

/-- Complete palette before centering. -/
private def rawRowMaps : RowMaps (basePt (X := X)) where
  paint {M A J} _ p x := (⟨p⟩ : Panel M J).blend x
  dist_paint_sq p x y := by
    rw [Panel.blend_dist_sq]
    exact Panel.tendsto _ (fun j => dist (x j) (y j) ^ 2)
  paint_const _ _ := Panel.blend_const _ _
  paint_comp _ _ _ := Panel.blend_comp _ _ _
  paint_pack _ _ _ := Panel.blend_pack _ _ _
  paint_paint _ _ _ := Panel.blend_blend _ _ _
  run_perm_paint _ e _ := Panel.run_perm_blend _ _ e
  run_block_paint p f g hg x := by
    rw [Panel.run_blend _ _ g (fun j => SG.lift (f j))]
    · simp only [SG.act_lift]
    · filter_upwards [hg] with i hi
      intro a b
      rw [hi, rowBlockDiagonal_apply, Matrix.kronecker_apply, SG.mat_lift,
        Matrix.one_apply]
      split_ifs with e
      · rw [one_mul, e]
      · rw [zero_mul]
  dist_dial_paint_sq _ s _ hg _ := by
    rw [Panel.dist_blend_dial _ _ s _ hg]
    exact Panel.tendsto _ (fun j => s j ^ 2)
  paint_wCenter _ _ _ h := blend_wCenter _ _ _ h

end

/-! ## Shear estimate -/

private def pairPanel (w : ThermalScale ι) : Panel (double w) (Fin 2) :=
  ⟨fun _ k => k⟩

private def shearMat (w : ThermalScale ι) (i : ι) (u : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; fac w i u, 1]

private theorem shearMat_bound {u : ℝ} (hu : u ≤ 0) :
    Bound w (fun i => shearMat w i u) 0 := by
  let L : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 1, 0]
  have e (i) : shearMat w i u = 1 + fac w i u • L := by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [shearMat, L]
  simp only [e]
  refine (bound_const w 1).add ?_
  exact ((bound_rate w u).smul (bound_const w L)).mono (by simpa)

private theorem shearMat_dial (i : ι) (u : ℝ) (s : Fin 2 → ℝ) (c : ℝ) :
    let d := Matrix.diagonal (fun k => fac w i (s k - c))
    shearMat w i u * d = d * shearMat w i (u + s 0 - s 1) := by
  dsimp only
  ext a b
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  fin_cases a <;> fin_cases b <;> simp [shearMat]
  rw [← fac_add, ← fac_add]
  congr 1
  ring

variable [Gallery X] [LatticeAction X]

private theorem cheap_fixed
    {t : ℝ} (ht : 0 ≤ t) (g : double w ⇝ double w)
    (hg : ∀ᶠ i in w.U, g.mat i = shearMat w i (-t)) (j : Fin 2) :
    run g ((pairPanel w).tone X j (-t)) = (pairPanel w).tone X j (-t) := by
  let p := pairPanel w
  let s := Panel.off j (-t)
  let d := (p.keys s).d
  have bound : -t + s 0 - s 1 ≤ 0 := by
    simp only [s, Panel.off]
    split_ifs <;> linarith
  change run g (shift (run d _) _) = shift (run d _) _
  rw [run_shift]
  congr 1
  apply run_injective (invG d)
  rw [run_inv, ← run_seq d, ← run_seq]
  apply run_base_of_tight
  rw [← bound_zero_iff_tight]
  refine (shearMat_bound bound).congr ?_
  filter_upwards [hg] with i hi
  have h : g.mat i * d.mat i = d.mat i * shearMat w i (-t + s 0 - s 1) := by
    rw [hi]
    exact shearMat_dial i (-t) s (p.avg s)
  change _ = (((d ⨟ g) ⨟ invG d).mat i)
  rw [mat_seq, mat_seq, h, ← Matrix.mul_assoc, mat_invG, d.backward,
    Matrix.one_mul]

variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]
variable [∀ A, CompleteSpace (X A)]
variable [∀ A, WSpace (X A)] [∀ A, WOrder (X A)] [PreservesInterpolation X]

private theorem fixed_of_strip {t : ℝ} (ht : 0 ≤ t)
    (g : double w ⇝ double w)
    (hg : ∀ᶠ i in w.U, g.mat i = shearMat w i (-t))
    {x y : X A} (h : Strip x y t) :
    run (g ⨷ idG) ((rawRowMaps X).paste x y) =
      (rawRowMaps X).paste x y := by
  let z j := (pairPanel w).tone X j (-t)
  have join : z 0 ⊠ x ⊔ z 1 ⊠ y = (rawRowMaps X).paste x y := by
    change _ = (pairPanel w).blend ![x, y]
    apply Panel.RowInterpolation.eq
    apply Panel.paint_of_join _ ht
    · intro j k
      fin_cases j <;> fin_cases k
      · exact .refl x ht
      · exact h
      · exact h.symm
      · exact .refl y ht
    · intro j
      fin_cases j
      · exact le_sup_left
      · exact le_sup_right
    · intro a ha
      exact sup_le (ha 0) (ha 1)
  have f j : run g (z j) = z j := cheap_fixed ht g hg j
  rw [← join, run_sup, run_par, run_par, f, f, run_id, run_id]

private theorem rawTailed :
    (rawRowMaps X).Tailed (fun x y t => dist x (clip x y t)) where
  shear {A} x y {t} ht g hg := by
    let c := clip x y t
    let p := (rawRowMaps X).paste x y
    let q := (rawRowMaps X).paste c y
    let d := g ⨷ (idG : A ⇝ A)
    have hfix : run d q = q :=
      fixed_of_strip ht g hg (clip_strip _ _ ht)
    have hd : dist p q ≤ dist x c := by
      simpa [dist_nonneg] using (rawRowMaps X).dist_paste_le x y c y
    refine (dist_triangle4 p q (run d q) _).trans ?_
    rw [dist_run, hfix, dist_self, add_zero, two_mul, dist_comm q]
    exact add_le_add hd hd

end Raw

/-! ## Passage to the balanced component -/

section

open CoreState

variable {X : ThermalReg w → Type u} [Wires X] [∀ A, MetricSpace (X A)]
  [∀ A, WSpace (X A)] [∀ A, Space (X A)] [IsometricGates X] [Anchor X]

variable (P : RowMaps (basePt (X := X)))

private theorem balanced_paint [Finite J] (p : ∀ i, M i → J)
    (x y : J → X A) (h : ∀ j, Circuit.Balanced (x j) (y j)) :
    Circuit.Balanced (P.paint p x) (P.paint p y) := by
  let a := P.paint p x
  let b := P.paint p y
  have sq : dist (P.paint p x ⊠ a) (P.paint p y ⊠ b) ^ 2 =
      dist (P.paint p x) (P.paint p y) ^ 2 + dist a b ^ 2 := by
    rw [← dist_run assocG, ← P.paint_pack, ← P.paint_pack]
    refine tendsto_nhds_unique (P.dist_paint_sq _ _ _) ?_
    refine ((P.dist_paint_sq p x y).add_const (dist a b ^ 2)).congr fun i => ?_
    simp only [(h _).sq_pack_left, Finset.expect_add_distrib]
    simp
  rw [Circuit.Balanced, two_mul]
  exact sq

private theorem core_paint [Finite J] (p : ∀ i, M i → J)
    (x : J → CoreState X A) :
    Circuit.Balanced (basePt _) (P.paint p (fun j => (x j).val)) := by
  rw [Anchor.base_pair, ← P.paint_const p]
  exact balanced_paint P _ _ _ fun j => (x j).balanced

variable [PreservesInterpolation X]

private def centeredRowMaps : RowMaps (origin X) where
  paint p x := ⟨_, core_paint P p x⟩
  dist_paint_sq p x y :=
    P.dist_paint_sq p (fun j => (x j).val) (fun j => (y j).val)
  paint_const p x :=
    val_injective (P.paint_const p x.val)
  paint_comp p f x :=
    val_injective (P.paint_comp p f (fun j => (x j).val))
  paint_pack p x y :=
    val_injective (P.paint_pack p (fun j => (x j).val) y.val)
  paint_paint p q x :=
    val_injective (P.paint_paint p q (fun j k => (x j k).val))
  run_perm_paint p e x :=
    val_injective (P.run_perm_paint p e (fun j => (x j).val))
  run_block_paint p f g hg x :=
    val_injective (P.run_block_paint p f g hg (fun j => (x j).val))
  dist_dial_paint_sq p s g hg x :=
    P.dist_dial_paint_sq p s g hg (fun j => (x j).val)
  paint_wCenter p u v hv :=
    val_injective (P.paint_wCenter p
      (fun j => loopVal (u j)) (loopVal v)
      (fun z => congrArg val (hv z)))

private theorem val_paste (x y : CoreState X A) :
    ((centeredRowMaps P).paste x y).val = P.paste x.val y.val :=
  P.paint_two (fun i => (![x, y] i).val)

private theorem centeredTailed {fee : ∀ {A}, X A → X A → ℝ → ℝ}
    (h : P.Tailed fee) :
    (centeredRowMaps P).Tailed (fun x y => fee x.val y.val) where
  shear {A} x y {t} ht g hg := by
    rw [← dist_val, val_run, val_paste]
    exact h.shear x.val y.val ht g hg

end

variable (X : ThermalReg w → Type u)
  [Wires X] [∀ A, Lattice (X A)] [∀ A, Book (X A)]
  [∀ A, MetricSpace (X A)] [Anchor X]
variable [Gallery X] [LatticeAction X]
variable [∀ A, Priced (X A)] [∀ A, CAT.Space (X A)] [IsometricGates X]
variable [∀ A, CompleteSpace (X A)]
variable [∀ A, WSpace (X A)] [∀ A, WOrder (X A)] [PreservesInterpolation X]

/-- Construction of palettes with tail control (fee by clipping
in the ambient space of states). -/
public theorem exists_rowMaps :
    ∃ P : RowMaps (CoreState.origin X),
      P.Tailed (fun x y t => dist x.val (clip x.val y.val t)) :=
  ⟨_, centeredTailed (rawRowMaps X) rawTailed⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage
