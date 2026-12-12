module

import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.PermutationTrace
public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Sampling

/-!
# Heating statistics on rows

Raw temperatures b ≤ l ≤ t: bottom b, raise to t on the read-out
part and to l on the rest. A statistic needs no alphabet structure on
its target. Exact formulas for nested statistics; displacement corollary.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration

open OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

variable [Digit] {ι : Type} {w : ValuedScale ι}
  {E : Safe w → Type*} [Wires E] [∀ X, MetricSpace (E X)] [IsometricGates E] [Nice E]
  (R : TemperatureCalibration E) (P : Sites w)

def read {X Y : Type} [Alphabet X] (f : X → Y) (b l t : ℝ) : E (P.row X) :=
  R.sample (book P f) b l t

lemma dist_read_read_sq {X Y Z : Type} [Alphabet X] {f : X → Y} {g : X → Z}
    (h : Refines f g)
    {b l t l' t' : ℝ} (hl : b ≤ l) (ht : l ≤ t) (hl' : b ≤ l') (ht' : l' ≤ t') :
    dist (R.read P f b l t) (R.read P g b l' t') ^ 2 =
      P.v / 2 * ((t - t') ^ 2 * shannon g +
      (t - l') ^ 2 * (shannon f - shannon g) +
      (l - l') ^ 2 * (width X - shannon f)) :=
  R.dist_code (code_book _ _).recipe (code_book _ _).recipe h hl ht hl' ht'

lemma read_diag {X Y : Type} [Alphabet X] (f : X → Y)
    {b t : ℝ} (ht : b ≤ t) :
    R.read P f b t t = R.heat (P.row X) b t :=
  R.sample_diag (code_book _ _).rate ht

lemma read_pair {X Y Z W : Type} [Alphabet X] [Alphabet Z] (f : X → Y) (g : Z → W)
    {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) :
    R.read P (Prod.map f g) b l t =
      run (P.zip X Z) (R.read P f b l t ⊠ R.read P g b l t) :=
  (R.canonical ((code_book P f).prod (code_book P g)).recipe hl ht).symm.trans
    (R.sample_prod (code_book _ _).rate (code_book _ _).rate hl ht)

lemma run_read {X Y Z : Type} [Alphabet X] [Alphabet Y] (e : X ≃ Y) (f : X → Z)
    {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) :
    run (P.embed e) (R.read P f b l t) = R.read P (f ∘ e.symm) b l t :=
  (R.sample_run P (book P f) (rowMap P.length e) ..).trans
    (R.canonical ((code_book P f).pre e.symm).recipe hl ht)

lemma invariant {X Y : Type} [Alphabet X] (f : X → Y)
    (e : ∀ i, P.row X i ≃ P.row X i)
    (he : ∀ i (x y : P.row X i),
        (∀ j, f (x j) = f (y j)) → ∀ j, f (e i x j) = f (e i y j))
    {b l t : ℝ} (hl : b ≤ l) (ht : l ≤ t) :
    run (AdmissibleGate.perm (X := P.row X) (Y := P.row X) e) (R.read P f b l t) = R.read P f b l t :=
  (R.sample_run P (book P f) e ..).trans
    (R.canonical ((code_book P f).renamed e (fun i x y h =>
      funext (he i x y (congrFun h)))).recipe hl ht)

variable {X Y Z : Type} [Alphabet X] {b l s t : ℝ}

lemma dist_read_sq (f : X → Y) (hl : b ≤ l) (hs : l ≤ s) (ht : l ≤ t) :
    dist (R.read P f b l s) (R.read P f b l t) ^ 2 =
      P.v / 2 * ((s - t) ^ 2 * shannon f) := by
  rw [R.dist_read_read_sq P (.refl f) hl hs hl ht]
  ring

lemma dist_read_ghz_sq (f : X → Y) (hl : b ≤ l) (ht : l ≤ t) (hs : b ≤ s) :
    dist (R.read P f b l t) (R.heat (P.row X) b s) ^ 2 =
      P.v / 2 * ((t - s) ^ 2 * shannon f + (l - s) ^ 2 * (width X - shannon f)) := by
  rw [← R.read_diag P f hs, R.dist_read_read_sq P (.refl f) hl ht hs le_rfl]
  ring

lemma dist_read_of_refines {f : X → Y} {g : X → Z} (h : Refines f g) (hl : b ≤ l) (ht : l ≤ t) :
    dist (R.read P f b l t) (R.read P g b l t) ^ 2 =
      P.v / 2 * ((t - l) ^ 2 * (shannon f - shannon g)) := by
  rw [R.dist_read_read_sq P h hl ht hl ht]
  ring

lemma read_id (X : Type) [Alphabet X] (hl : b ≤ l) (ht : l ≤ t) :
    R.read P (@id X) b l t = R.heat (P.row X) b t := by
  apply dist_eq_zero.mp; apply sq_eq_zero_iff.mp
  rw [R.dist_read_ghz_sq P _ hl ht (hl.trans ht), shannon_id]
  ring

lemma read_const (X : Type) [Alphabet X] (y : Y) (hl : b ≤ l) (ht : l ≤ t) :
    R.read P (fun _ : X => y) b l t = R.heat (P.row X) b l := by
  apply dist_eq_zero.mp; apply sq_eq_zero_iff.mp
  rw [R.dist_read_ghz_sq P _ hl ht hl, shannon_const]
  ring

lemma read_eq {f : X → Y} {g : X → Z} (h : Refines f g) (k : Refines g f)
    (hl : b ≤ l) (ht : l ≤ t) :
    R.read P f b l t = R.read P g b l t := by
  apply dist_eq_zero.mp; apply sq_eq_zero_iff.mp
  rw [R.dist_read_of_refines P h hl ht, shannon_eq h k, sub_self, mul_zero, mul_zero]

lemma read_snd (X Y : Type) [Alphabet X] [Alphabet Y] (hl : b ≤ l) (ht : l ≤ t) :
    R.read P (Prod.snd : X × Y → Y) b l t = run (P.zip X Y) (R.heat (P.row X) b l ⊠ R.heat (P.row Y) b t) := by
  rw [← R.read_const P X () hl ht, ← R.read_id P Y hl ht, ← R.read_pair P _ _ hl ht]
  exact R.read_eq P (fun _ _ h => Prod.ext rfl h) (fun _ _ h => congrArg (Prod.snd (α := Unit)) h) hl ht

/-- A displacement bound by conditional data. If feeding `δ` along with `f` recovers
`f ∘ e`, the joint readout is near both the original and transported reading. -/
lemma dist_run_read_sq_le (e : Equiv.Perm X) (f : X → Y) (δ : X → Z)
    (hδ : Refines (fun x => (f x, δ x)) (f ∘ e))
    (hl : b ≤ l) (ht : l ≤ t) :
    dist (R.read P f b l t) (run (P.embed e) (R.read P f b l t)) ^ 2 ≤
      P.v / 2 * 4 * (t - l) ^ 2 * shannon δ := by
  have he := R.run_read P e (f ∘ e) hl ht
  rw [show (f ∘ e) ∘ e.symm = f by ext; simp] at he
  nth_rw 1 [← he]
  rw [dist_run]
  let q := R.read P (fun x => (f x, δ x)) b l t
  have step (x y : E (P.row X)) :
      dist x y ^ 2 ≤ 2 * (dist q x ^ 2 + dist q y ^ 2) :=
    (pow_le_pow_left₀ dist_nonneg (dist_triangle_left _ _ q) 2).trans (by
      linarith only [sq_nonneg (dist q x - dist q y)])
  apply le_trans (step _ _)
  unfold q
  have he' : shannon (f ∘ e) = shannon f := shannon_equiv e f
  rw [R.dist_read_of_refines P hδ hl ht,
    R.dist_read_of_refines P .fst hl ht, he']
  linarith only [mul_le_mul_of_nonneg_left (shannon_pair_le f δ) (mul_nonneg P.v_nonneg (sq_nonneg (t - l)))]

include R in
/-- A split-state displacement bound as in the broadcast construction in PeriodRelations. -/
lemma dist_run_split_sq_le [Alphabet Y] [AddGroup Y] (e : Equiv.Perm (X × Y))
    (hl : b ≤ l) (ht : l ≤ t) :
    dist (run (P.zip X Y) (R.heat (P.row X) b l ⊠ R.heat (P.row Y) b t))
      (run (P.embed e) (run (P.zip X Y) (R.heat (P.row X) b l ⊠ R.heat (P.row Y) b t))) ^ 2 ≤
      P.v / 2 * 4 * (t - l) ^ 2 * width ↥(Set.range fun p => (e p).2 - p.2) := by
  let δ (p : X × Y) := (e p).2 - p.2
  have hδ : Refines (fun p => (p.2, δ p)) (Prod.snd ∘ e) := by
    intro x y h
    change (e x).2 = (e y).2
    have h' := congrArg (fun p => p.2 + p.1) h
    simpa only [δ, sub_add_cancel] using h'
  rw [← R.read_snd P X Y hl ht]
  apply (R.dist_run_read_sq_le P e Prod.snd δ hδ hl ht).trans
  rw [width, Nat.card_coe_set_eq]
  exact mul_le_mul_of_nonneg_left (shannon_le_range δ) (by have := P.v_nonneg; positivity)

open Filter Compression

/-- Reading compatible with embedding a product of two copies onto
a doubled string (any position permutation). -/
lemma read_double (Q : Sites w) (f : X → Y)
    (d : ∀ i, Fin (P.length i) ⊕ Fin (P.length i) ≃ Fin (Q.length i))
    (hl : b ≤ l) (ht : l ≤ t) :
    run (AdmissibleGate.perm (X := P.row X ◇ P.row X) (Y := Q.row X) (fun i =>
      (Equiv.sumArrowEquivProdArrow _ _ X).symm.trans (Equiv.arrowCongr (d i) (.refl _))))
      (R.read P f b l t ⊠ R.read P f b l t) = R.read Q f b l t := by
  let z := Prod.map f f
  let e (i) : P.row (X × X) i ≃ Q.row X i :=
    (rowZip P.length X X i).symm.trans
      ((Equiv.sumArrowEquivProdArrow _ _ X).symm.trans (Equiv.arrowCongr (d i) (.refl _)))
  let c := book P z
  let c' : Cuts Q.scale X := fun i => (c i).pre (e i).symm
  have hz := code_book P z
  have ref (i) : Refines (words z (P.length i)) (words f (Q.length i) ∘ e i) := by
    intro x y h
    funext j
    change f (Sum.elim (fun k => (x k).1) (fun k => (x k).2) ((d i).symm j)) =
      f (Sum.elim (fun k => (y k).1) (fun k => (y k).2) ((d i).symm j))
    cases (d i).symm j with
    | inl k => exact congrArg Prod.fst (congrFun h k)
    | inr k => exact congrArg Prod.snd (congrFun h k)

  have hc : Code c' f := by
    constructor
    · have hr := Tendsto.div_const hz.rate 2
      rw [show shannon z = shannon f + shannon f from shannon_prod _ _, add_self_div_two] at hr
      refine hr.congr fun i => ?_
      have len := Fintype.card_congr (d i)
      rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, ← mul_two] at len
      change _ / (P.length i : ℝ) / 2 = _ / (Q.length i : ℝ)
      rw [← len, Nat.cast_mul, Nat.cast_ofNat]
      change width (c i).K / _ / _ = width (c i).K / _
      ring
    · refine squeeze_zero (fun _ => Cut.error_nonneg _ _) (fun i => ?_) hz.error
      refine le_trans ?_ ((c i).error_pre (Y := Word X (Q.length i)) (e i).symm _).le
      refine (c' i).error_mono (fun x y h => ?_)
      exact (congrArg (words f _) ((e i).apply_symm_apply x)).symm.trans
        ((ref i h).trans (congrArg (words f _) ((e i).apply_symm_apply y)))
  let g := AdmissibleGate.perm (X := P.row (X × X)) (Y := Q.row X) e
  have h : run g (R.read P (Prod.map f f) b l t) = R.read Q f b l t :=
    (R.sample_run Q c e ..).trans (R.canonical hc.recipe hl ht)
  rw [R.read_pair P _ _ hl ht, ← run_seq] at h
  refine Eq.trans ?_ h
  apply congrArg (fun gate => run gate _)
  unfold g
  hatch!
  intro i x
  rfl

end OAI.NumberTheory.Transcendence.PeriodBounds.TemperatureCalibration
