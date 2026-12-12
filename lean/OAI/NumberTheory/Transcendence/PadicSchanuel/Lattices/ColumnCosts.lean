module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.ValuedPresentations
public import OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.MatrixNorm
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.GeneratorVolume
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost

open OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.UltrametricAbsoluteValue
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights
variable [HasFullValueGroup]

/-!
# Cost bounds for column operations

Composition is subadditive by tensor contraction. For sums, the bound uses the
diameter of the wall segment and a term proportional to the temperature.
Separating summands by tags incurs no cost.

Nonarchimedean analogue of
`OAI.NumberTheory.Transcendence.Schanuel.Presentation.ColumnCost`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open Tensor Matrix Classical
open scoped Kronecker

namespace ValuedColumnCost

variable {t a b : ℝ} {m n k : PortLayout} {E : Matrix n.port m.port ℂ}

lemma mono (h : ValuedColumnCost t m n E a) (ht : 0 < t) (he : a ≤ b) : ValuedColumnCost t m n E b :=
  ⟨h.nonneg.trans he,h.tp.mono he,h.op.mono (by gcongr)⟩

lemma norm_le (h : ValuedColumnCost t m n E a) : matrixMaxNorm E ≤ Real.exp (a / t) :=
  (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff ..).mp h.op

lemma tpBank (h : ValuedColumnCost t m n E a) : TP (n.bank.prod m.bank) (ThermalPrice.vec E) a := h.tp

lemma zero (t : ℝ) (m n : PortLayout) : ValuedColumnCost t m n 0 0 where
  nonneg := le_rfl
  tp := TP.zero _ _
  op := by simp [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff]

lemma of_pure (t : ℝ) (ho : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound E 1) (hp : (n.bank.prod m.bank).Pure (ThermalPrice.vec E)) :
    ValuedColumnCost t m n E 0 :=
  ⟨le_rfl,hp.tp,by simpa using ho⟩

lemma one (t : ℝ) (m : PortLayout) [DecidableEq m.port] : ValuedColumnCost t m m 1 0 := by
  apply of_pure _ OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.one
  unfold ThermalPrice.vec
  simp only [one_apply]
  exact Layout.pure_eq (m.bank.local_fst m.bank) (m.bank.local_snd m.bank)

lemma atom (t y : ℝ) {X Y : Type} [Fintype X] [Nonempty X]
    [Fintype Y] [Nonempty Y] {E : Matrix Y X ℂ} (he : matrixMaxNorm E ≤ 1) :
    ValuedColumnCost t (.atom y X) (.atom y Y) E 0 := by
  apply of_pure _ ((OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff E _).mpr he)
  rw [PortLayout.atom_bank, PortLayout.atom_bank]
  apply Layout.At.pure (s := wall y)
  exact fun _ _ h => congrArg _ (Prod.ext (h.1 rfl) (h.2 rfl))

lemma smul (h : ValuedColumnCost t m n E a) {c : ℂ} (hc : ν c ≤ 1) : ValuedColumnCost t m n (c • E) a where
  nonneg := h.nonneg
  tp := h.tp.smul c
  op := by
    rw [OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.entrywiseNormBound_iff, matrixMaxNorm_smul]
    exact (mul_le_of_le_one_left (matrixMaxNorm_nonneg _) hc).trans h.norm_le

lemma neg (h : ValuedColumnCost t m n E a) : ValuedColumnCost t m n (-E) a := by
  simpa using h.smul (c := -1) (by simp)

lemma transpose (h : ValuedColumnCost t m n E a) : ValuedColumnCost t n m Eᵀ a where
  nonneg := h.nonneg
  tp := h.tp.pull (f := Prod.swap) (fun _ _ _ h => ⟨h.2,h.1⟩)
  op := h.op.transpose

lemma mul {F : Matrix m.port k.port ℂ} (h : ValuedColumnCost t m n E a) (g : ValuedColumnCost t k m F b) :
    ValuedColumnCost t k n (E * F) (a + b) where
  nonneg := add_nonneg h.nonneg g.nonneg
  tp := by
    let L := (n.bank.prod k.bank).prod m.bank
    have he : L.Local (n.bank.prod m.bank) (fun p => (p.1.1,p.2)) :=
      fun _ _ _ h => ⟨h.1.1,h.2⟩
    have hf : L.Local (m.bank.prod k.bank) (fun p => (p.2,p.1.2)) :=
      fun _ _ _ h => ⟨h.2,h.1.2⟩
    exact ((h.tpBank.pull he).mul (g.tpBank.pull hf)).contract
  op := by
    rw [add_div, Real.exp_add]
    exact h.op.mul g.op

lemma sum' {I : Type} [Fintype I] [Nonempty I] {F : I → Matrix n.port m.port ℂ} {r : ℝ}
    (ht : 0 < t) (htr : t ≤ r) (hr : 2 * max n.rad m.rad ≤ r)
    (h : ∀ i, ValuedColumnCost t m n (F i) a) : ValuedColumnCost t m n (∑ i, F i) (a + r * bits I) where
  nonneg := add_nonneg (h Classical.ofNonempty).nonneg
    (mul_nonneg (ht.le.trans htr) (bits_nonneg _))
  tp := (TP.sum ((n.pairWidth m).mono hr) (fun i => (h i).tpBank)).congr
    (fun _ => (Matrix.sum_apply ..).symm)
  op := (OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.sum_same _ (Real.exp_pos _).le (fun i _ => (h i).op)).mono (by
    gcongr
    exact le_add_of_nonneg_right (mul_nonneg (ht.le.trans htr) (bits_nonneg _)))

lemma sum {I : Type} [Fintype I] [Nonempty I] {F : I → Matrix n.port m.port ℂ}
    (ht : 0 < t) (h : ∀ i, ValuedColumnCost t m n (F i) a) :
    ValuedColumnCost t m n (∑ i, F i) (a + (2 * max m.rad n.rad + t) * bits I) := by
  have hr : 0 ≤ max m.rad n.rad := le_max_of_le_left m.rad_nonneg
  exact sum' ht (le_add_of_nonneg_left (by positivity))
    (by rw [max_comm]; exact le_add_of_nonneg_right ht.le) h

lemma add {F : Matrix n.port m.port ℂ}
    (h : ValuedColumnCost t m n E a) (g : ValuedColumnCost t m n F b) (ht : 0 < t) :
    ValuedColumnCost t m n (E + F) (max a b + (2 * max m.rad n.rad + t)) := by
  have k : ∀ i : Bool, ValuedColumnCost t m n (bif i then E else F) (max a b)
    | false => g.mono ht (le_max_right ..)
    | true => h.mono ht (le_max_left ..)
  simpa using sum ht k

end ValuedColumnCost

lemma probe_opₚ {X Y : Type} (f : X → Y) : OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound (probe f) 1 :=
  OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights.EntrywiseNormBound.one.submatrix _ _

lemma ValuedColumnCost.probe (t : ℝ) {m n : PortLayout} {f : m.port → n.port}
    (hl : m.net.Local n.net f) :
    ValuedColumnCost t n m (probe f) 0 :=
  .of_pure t (probe_opₚ f) (probe_pure (hl.map wall))

variable {I : Type} [Fintype I] [Nonempty I]

lemma ValuedColumnCost.tagOut (t : ℝ) (m : I → PortLayout) (i : I) :
    ValuedColumnCost t (PortLayout.sigma m) (m i) (PortLayout.tagOut m i) 0 :=
  .probe t (PortLayout.tag_local m i)

lemma ValuedColumnCost.tagIn (t : ℝ) (m : I → PortLayout) (i : I) :
    ValuedColumnCost t (m i) (PortLayout.sigma m) (PortLayout.tagIn m i) 0 :=
  (tagOut ..).transpose

open Filter
variable {ι : Type} {W : ValuedEnvironment ι} {d : Bulk ι} {X Y Z : Frame ι}

lemma ValuedEnvironment.mild_t (W : ValuedEnvironment ι) : W.Mild (fun i => W.t i / W.eps i) :=
  (W.mild_const 1).of_le fun i => (div_le_one (W.eps_pos i)).mpr (W.t_le i)

namespace ValuedPresentation

variable {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {r : ValuedPresentation W d Z}
  {M M' : Mats Y X} {N : Mats Z Y} {T : Mats Z X}

private lemma lit_comp_proof (h : q.Lit r N) (g : p.Lit q M) :
    p.Lit r (fun i => N i * M i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨fun i => a i + b i, by simpa [add_div] using ha.add hb, ?_⟩
  filter_upwards [h,g]
  rintro i ⟨E,hE,h⟩ ⟨F,hF,g⟩
  exact ⟨_,hE.mul hF,h.mul g⟩

private lemma lit_add_proof (h : p.Lit q M) (g : p.Lit q M') :
    p.Lit q (fun i => M i + M' i) := by
  obtain ⟨a,ha,h⟩ := h
  obtain ⟨b,hb,g⟩ := g
  refine ⟨fun i => max (a i) (b i) +
    (2 * max (p.pp i).portLayout.rad (q.pp i).portLayout.rad + W.t i), ?_, ?_⟩
  · simp only [add_div, mul_div_assoc, ← max_div_div_right (W.eps_pos _).le]
    exact (ha.max hb).add (((p.rad.max q.rad).const_mul (by norm_num)).add W.mild_t)
  · filter_upwards [h,g]
    rintro i ⟨E,hE,h⟩ ⟨F,hF,g⟩
    exact ⟨_,hE.add hF (W.t_pos i),h.add g⟩

lemma lit_sum_fst (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    (p.sum q).Lit p (fun _ => fromCols 1 0) :=
  lit_of_cost_zero fun i => ⟨_,
    ValuedColumnCost.tagOut _ ((p.pp i).pairLayout (q.pp i)) false, PP.sum_fst ..⟩

lemma lit_sum_snd (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    (p.sum q).Lit q (fun _ => fromCols 0 1) :=
  lit_of_cost_zero fun i => ⟨_,
    ValuedColumnCost.tagOut _ ((p.pp i).pairLayout (q.pp i)) true, PP.sum_snd ..⟩

lemma lit_sum_inl (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    p.Lit (p.sum q) (fun _ => fromRows 1 0) :=
  lit_of_cost_zero fun i => ⟨_,
    ValuedColumnCost.tagIn _ ((p.pp i).pairLayout (q.pp i)) false, PP.sum_inl ..⟩

lemma lit_sum_inr (p : ValuedPresentation W d X) (q : ValuedPresentation W d Y) :
    q.Lit (p.sum q) (fun _ => fromRows 0 1) :=
  lit_of_cost_zero fun i => ⟨_,
    ValuedColumnCost.tagIn _ ((p.pp i).pairLayout (q.pp i)) true, PP.sum_inr ..⟩

private lemma lit_rows_proof :
    p.Lit (q.sum r) (fun i => fromRows (M i) (T i)) ↔ p.Lit q M ∧ p.Lit r T := by
  constructor
  · intro h
    exact ⟨by simpa [fromCols_mul_fromRows] using lit_comp_proof (lit_sum_fst q r) h,
           by simpa [fromCols_mul_fromRows] using lit_comp_proof (lit_sum_snd q r) h⟩
  · rintro ⟨h,g⟩
    refine (lit_add_proof (lit_comp_proof (lit_sum_inl q r) h)
      (lit_comp_proof (lit_sum_inr q r) g)).congr (.of_forall fun i => ?_)
    ext (_|_) <;> simp [fromRows_mul]

private lemma lit_cols_proof :
    (p.sum q).Lit r (fun i => fromCols (T i) (N i)) ↔ p.Lit r T ∧ q.Lit r N := by
  constructor
  · intro h
    exact ⟨by simpa [fromCols_mul_fromRows] using lit_comp_proof h (lit_sum_inl p q),
           by simpa [fromCols_mul_fromRows] using lit_comp_proof h (lit_sum_inr p q)⟩
  · rintro ⟨h,g⟩
    refine (lit_add_proof (lit_comp_proof h (lit_sum_fst p q))
      (lit_comp_proof g (lit_sum_snd p q))).congr (.of_forall fun i => ?_)
    ext x (_|_) <;> simp [mul_fromCols]

end ValuedPresentation

theorem ValuedArrowLaws.sound : ValuedArrowLaws where
  identity _ _ := ValuedColumnCost.one ..
  laws := {
    zero _ _ := ValuedPresentation.lit_of_cost_zero fun _ => ⟨_,ValuedColumnCost.zero ..,PP.action_zero ..⟩
    scalar _ _ hc := ValuedPresentation.lit_of_cost_zero fun i =>
      ⟨_,(ValuedColumnCost.one ..).smul (hc i),(PP.action_one _).smul _⟩
    comp := ValuedPresentation.lit_comp_proof
    rows := ValuedPresentation.lit_rows_proof
    cols := ValuedPresentation.lit_cols_proof }

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
