module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.MatrixIso
public import OAI.Analysis.MatrixNorm.BlockDiagonal
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Interpolation

@[expose] public noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage

open OAI.Analysis.MatrixNorm

open CAT Circuit Presentation Filter
open scoped Topology BigOperators Kronecker

universe u

variable {ι : Type} {w : ThermalScale ι} {X : ThermalReg w → Type u}

variable [Wires X] [∀ A, MetricSpace (X A)] [∀ A, WSpace (X A)]

/-- Facilities for painting states. We name `cold` (a family of reference
states) to state the rule for painting one color everywhere. -/
structure RowMaps (cold : ∀ A, X A) where
  paint {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (x : J → X A) : X (M ◇ A)
  dist_paint_sq {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (x y : J → X A) :
    Tendsto (fun i => 𝔼 k, dist (x (p i k)) (y (p i k)) ^ 2)
      w.U (𝓝 (dist (paint p x) (paint p y) ^ 2))
  paint_const {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (x : X A) :
    paint p (fun _ => x) = cold M ⊠ x
  paint_comp {M A : ThermalReg w} {J K : Type} [Finite J] [Finite K]
    (p : ∀ i, M i → J) (f : J → K) (x : K → X A) :
    paint p (fun j => x (f j)) = paint (M := M) (fun i k => f (p i k)) x
  paint_pack {M A B : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (x : J → X A) (y : X B) :
    paint p (fun j => x j ⊠ y) = run assocG (paint p x ⊠ y)
  paint_paint {M N A : ThermalReg w} {J K : Type} [Finite J] [Finite K]
    (p : ∀ i, M i → J) (q : ∀ i, N i → K) (x : J → K → X A) :
    paint p (fun j => paint q (x j)) =
      run assocG (paint (M := M ◇ N) (fun i k => (p i k.1, q i k.2)) (fun j => x j.1 j.2))
  run_perm_paint {M N A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (e : ∀ i, M i ≃ N i) (x : J → X A) :
    run ((MatrixIso.perm e : M ⇝ N) ⨷ idG) (paint p x) =
      paint (M := N) (fun i k => p i ((e i).symm k)) x
  run_block_paint {M A B : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (f : J → (A ⇝ B)) (g : M ◇ A ⇝ M ◇ B)
    (hg : ∀ᶠ i in w.U, g.mat i = rowBlockDiagonal (fun k => (f (p i k)).mat i))
    (x : J → X A) :
    run g (paint p x) = paint p (fun j => run (f j) (x j))
  dist_dial_paint_sq {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (s : J → ℝ) (g : M ⇝ M)
    (hg : ∀ᶠ i in w.U,
      g.mat i = MatrixIso.expDiag w.temp M (fun i k => s (p i k)) i)
    (x : J → X A) :
    Tendsto (fun i => 𝔼 k, s (p i k) ^ 2)
      w.U (𝓝 (dist (paint p x) (run (g ⨷ idG) (paint p x)) ^ 2))
  paint_wCenter {M A : ThermalReg w} {J : Type} [Finite J]
    (p : ∀ i, M i → J) (u : J → C(Circle, X A)) (v : C(Circle, X (M ◇ A)))
    (hv : ∀ z, paint p (fun j => u j z) = v z) :
    paint p (fun j => wCenter (u j)) = wCenter v

namespace RowMaps

variable {cold : ∀ A, X A} (P : RowMaps cold)
variable {M N A B : ThermalReg w} {J K : Type} [Finite J] [Finite K]

theorem dist_paint_sq_cmp (p : ∀ i, M i → J) (x : J → X A)
    (q : ∀ i, M i → K) (y : K → X A) :
    Tendsto (fun i => 𝔼 k, dist (x (p i k)) (y (q i k)) ^ 2)
      w.U (𝓝 (dist (P.paint p x) (P.paint q y) ^ 2)) := by
  let pq (i) (k : M i) := (p i k, q i k)
  simpa only [P.paint_comp pq Prod.fst x, P.paint_comp pq Prod.snd y] using
    P.dist_paint_sq pq (fun j => x j.1) (fun j => y j.2)

theorem dist_paint_le_of_eventually (p : ∀ i, M i → J) (x : J → X A)
    (q : ∀ i, M i → K) (y : K → X A)
    {r : ℝ} (h : ∀ᶠ i in w.U, ∀ k, dist (x (p i k)) (y (q i k)) ≤ r) :
    dist (P.paint p x) (P.paint q y) ≤ r := by
  obtain ⟨i, hi⟩ := h.exists
  have hr : 0 ≤ r := dist_nonneg.trans (hi (Classical.arbitrary _))
  apply le_of_sq_le_sq _ hr
  refine le_of_tendsto (P.dist_paint_sq_cmp p x q y) ?_
  filter_upwards [h] with i hi
  exact Finset.expect_le Finset.univ_nonempty fun k _ =>
    pow_le_pow_left₀ dist_nonneg (hi k) _

theorem paint_congr (p : ∀ i, M i → J) (x : J → X A)
    (q : ∀ i, M i → K) (y : K → X A)
    (h : ∀ᶠ i in w.U, ∀ k, x (p i k) = y (q i k)) :
    P.paint p x = P.paint q y :=
  dist_le_zero.mp (P.dist_paint_le_of_eventually p x q y
    (h.mono fun _ hi k => dist_le_zero.mpr (hi k)))

theorem dist_paint_le (p : ∀ i, M i → J) (x y : J → X A)
    {r : ℝ} (h : ∀ j, dist (x j) (y j) ≤ r) :
    dist (P.paint p x) (P.paint p y) ≤ r :=
  P.dist_paint_le_of_eventually p x p y (.of_forall fun _ _ => h _)

theorem lipschitz_paint {J : Type} [Fintype J] (p : ∀ i, M i → J) :
    LipschitzWith 1 (P.paint (A := A) p) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul]
  exact P.dist_paint_le p x y (dist_le_pi_dist x y)

theorem continuous_paint (p : ∀ i, M i → J) :
    Continuous (P.paint (A := A) p) := by
  let := Fintype.ofFinite J
  exact (P.lipschitz_paint p).continuous

theorem run_paint (p : ∀ i, M i → J) (f : A ⇝ B) (x : J → X A) :
    run (idG ⨷ f) (P.paint p x) = P.paint p (fun j => run f (x j)) :=
  P.run_block_paint p (fun _ => f) _
    (.of_forall fun i => (rowBlockDiagonal_const (f.mat i)).symm) x

/-- Transpose rows and columns in iterated painting. -/
theorem run_swap_paint (p : ∀ i, M i → J) (q : ∀ i, N i → K)
    (x : J → K → X A) :
    run (invG assocG ⨟ swapG ⨷ idG ⨟ assocG) (P.paint p (fun j => P.paint q (x j))) =
      P.paint q (fun k => P.paint p (fun j => x j k)) := by
  let pq (i) (j : (M ◇ N) i) := (p i j.1, q i j.2)
  let e (i) : (M ◇ N) i ≃ (N ◇ M) i := .prodComm ..
  rw [P.paint_paint, run_seq, run_inv, run_seq, P.paint_paint q p (fun k j => x j k)]
  apply congrArg (run assocG)
  refine (P.run_perm_paint pq e (fun j => x j.1 j.2)).trans ?_
  exact P.paint_congr _ _ _ _ (.of_forall fun _ _ => rfl)

/-- Apply the row map pointwise to a family of loops. -/
def loop (p : ∀ i, M i → J)
    (u : J → C(Circle, X A)) : C(Circle, X (M ◇ A)) :=
  ⟨fun z => P.paint p (fun j => u j z),
   (P.continuous_paint p).comp (continuous_pi fun j => (u j).continuous)⟩

theorem wCenter_loop (p : ∀ i, M i → J)
    (u : J → C(Circle, X A)) :
    wCenter (P.loop p u) = P.paint p (fun j => wCenter (u j)) :=
  (P.paint_wCenter p u _ (fun _ => rfl)).symm

end RowMaps

/-- Two-row mode register. -/
abbrev double (w : ThermalScale ι) : ThermalReg w := .const _ (Fin 2)

namespace RowMaps

variable {cold : ∀ A, X A} (P : RowMaps cold)
variable {M A B : ThermalReg w} {J : Type} [Finite J]

/-- Place one state below the other on an equal pair of row slots. -/
def paste (x y : X A) : X (double w ◇ A) :=
  P.paint (M := double w) (J := Fin 2) (fun _ k => k) ![x, y]

theorem paste_self (x : X A) :
    P.paste x x = cold (double w) ⊠ x := by
  rw [paste, show ![x, x] = fun _ => x from funext fun i => by fin_cases i <;> rfl]
  exact P.paint_const ..

theorem dist_paste_sq (x y x' y' : X A) :
    dist (P.paste x y) (P.paste x' y') ^ 2 = (dist x x' ^ 2 + dist y y' ^ 2) / 2 := by
  unfold paste
  refine tendsto_nhds_unique (P.dist_paint_sq _ _ _) ?_
  refine tendsto_const_nhds.congr' (.of_forall fun i => ?_)
  change _ = 𝔼 k : Fin 2, _
  simp [Finset.expect, Fin.sum_univ_two, NNRat.smul_def]
  ring

theorem paint_two (x : Fin 2 → X A) :
    P.paint (M := double w) (J := Fin 2) (fun _ k => k) x =
      P.paste (x 0) (x 1) := by
  rw [paste]; exact congrArg _ (funext fun i => by fin_cases i <;> rfl)

theorem dist_paste_le (x y x' y' : X A) :
    dist (P.paste x y) (P.paste x' y') ≤ max (dist x x') (dist y y') := by
  refine P.dist_paint_le _ _ _ (fun j => ?_)
  fin_cases j
  · exact le_max_left ..
  · exact le_max_right ..

theorem lipschitz_paste :
    LipschitzWith 1 (Function.uncurry (P.paste (A := A))) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [NNReal.coe_one, one_mul, Prod.dist_eq]
  exact P.dist_paste_le ..

theorem wMap_paste : WMap₂ (P.paste (A := A)) where
  continuous := P.lipschitz_paste.continuous
  map u v w' h := by
    let uv := ![u, v]
    refine (P.paint_two (fun i => wCenter (uv i))).symm.trans
      (P.paint_wCenter _ uv _ fun z => ?_)
    rw [P.paint_two]
    exact h z

theorem paste_pack (x y : X A) (z : X B) :
    P.paste (x ⊠ z) (y ⊠ z) = run assocG (P.paste x y ⊠ z) :=
  (P.paint_two (fun i => (![x, y] i) ⊠ z)).symm.trans (P.paint_pack _ ![x, y] z)

theorem run_paste (x y : X A) (f : A ⇝ B) :
    run (idG ⨷ f) (P.paste x y) = P.paste (run f x) (run f y) :=
  (P.run_paint ..).trans (P.paint_two _)

theorem run_swap_paste_paint (p : ∀ i, M i → J) (x y : J → X A) :
    run (invG assocG ⨟ swapG ⨷ idG ⨟ assocG) (P.paste (P.paint p x) (P.paint p y)) =
      P.paint p (fun j => P.paste (x j) (y j)) := by
  refine (congrArg (run _) (P.paint_two (fun k => P.paint p (![x, y] k))).symm).trans ?_
  rw [P.run_swap_paint]
  exact congrArg (P.paint p) (funext fun _ => P.paint_two _)

theorem run_swap_paste (x₀ x₁ y₀ y₁ : X A) :
    run (invG assocG ⨟ swapG ⨷ idG ⨟ assocG) (P.paste (P.paste x₀ x₁) (P.paste y₀ y₁)) =
      P.paste (P.paste x₀ y₀) (P.paste x₁ y₁) :=
  (P.run_swap_paste_paint ..).trans (P.paint_two _)

theorem run_rev_paste (x y : X A) :
    run (MatrixIso.perm (fun _ => (Equiv.swap 0 1 : Equiv.Perm (Fin 2))) ⨷ idG)
      (P.paste x y) = P.paste y x :=
  (P.run_perm_paint ..).trans
    (P.paint_congr _ _ _ _ (.of_forall fun _ (k : Fin 2) => by fin_cases k <;> simp))

theorem run_block_paste (x y : X A) (f g : A ⇝ B)
    (d : double w ◇ A ⇝ double w ◇ B)
    (hd : ∀ᶠ i in w.U, d.mat i = rowBlockDiagonal ![f.mat i, g.mat i]) :
    run d (P.paste x y) = P.paste (run f x) (run g y) := by
  refine (P.run_block_paint _ ![f, g] d ?_ _).trans (P.paint_two _)
  filter_upwards [hd] with i hi
  refine hi.trans (congrArg rowBlockDiagonal (funext fun (k : Fin 2) => ?_))
  fin_cases k <;> rfl

/-- Compatibility with a tail bound. Diagonal boosts price mode changes;
this estimate is instead for a mode shear connecting *distinct* states.
With scalar shear coefficient `exp (-t/λ)`, the symmetric tail fee at
strike `t ≥ 0` governs displacement. -/
structure Tailed (fee : ∀ {A}, X A → X A → ℝ → ℝ) : Prop where
  shear {A : ThermalReg w} (x y : X A) {t : ℝ} (ht : 0 ≤ t)
    (g : double w ⇝ double w)
    (hg : ∀ᶠ i in w.U, g.mat i = !![1, 0; (Real.exp (-t / w.temp i) : ℂ), 1]) :
    dist (P.paste x y) (run (g ⨷ idG) (P.paste x y)) ≤ 2 * fee x y t

end RowMaps
end OAI.NumberTheory.Transcendence.Schanuel.Leakage
