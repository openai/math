module

public import OAI.NumberTheory.Transcendence.Schanuel.Return.Registers
public import OAI.NumberTheory.Transcendence.Schanuel.Return.Action
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Grading

/-!
# Joint fixed points of rotations

A rotation acts simultaneously on two copies of the register. We define
metric fixed points for a family of such actions at a given bit width.
Eligibility requires the seed and its high-bit restriction to be fixed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Return

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β : Type}

/-- Constant permutation script. -/
def RotationTree.const (g : GaussianGL) : RotationTree ι GaussianGL :=
  .brush fun _ => .const g

/-- Script class including two particular constant scripts ensuring phase
invariance and splitting. -/
structure Charged (s : RotationTree ι GaussianGL → Prop) : Prop where
  imag_ok : s (.const (phase imag imag))
  reflect_ok : s (.const (phase (-1) 1))

variable {B : ScaledFamily ι} {n : ι → ℕ} [Finite α]

def paintRaw (p : RotationTree ι GaussianGL)
    (x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))) : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α)) :=
  p.applyRaw (fun i => rotorAdd (n i) α) x

theorem paintRaw_apply (p : RotationTree ι GaussianGL)
    (x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))) (i : ι) :
    paintRaw p x i = p.run i (fun g => Circuit.run (rotorAct (n i) α g)) (x i) := rfl

variable [StateSpace.Facts]

/-- Macroscopic script action. -/
def paint (p : RotationTree ι GaussianGL) (x : Register B n (α ⊕ α)) : Register B n (α ⊕ α) :=
  p.applyObj (fun i => rotorAdd (n i) α) x

/-- Metric fixedness (not a priori order fixedness!). -/
def MetricFixed (s : RotationTree ι GaussianGL → Prop) (x : Register B n (α ⊕ α)) : Prop :=
  ∀ p, s p → (paint p x).sq x = 0

/-- Growth bound on the permutations occurring at script leaves. -/
def BoundedGaussianGL (M : DigitScale ι) (g : ι → GaussianGL) : Prop :=
  M.Wide (matrixGerm M.U (fun i => (g i).1.map GaussianInt.toComplex)) ∧
  M.Wide (matrixGerm M.U (fun i => (g i)⁻¹.val.map GaussianInt.toComplex))

/-- Script eligible if rotations satisfy growth bounds and seed dimer is
metrically fixed both at full width and on high bits. -/
structure Eligible (M : DigitScale ι) (m : ι → ℕ)
    (seed : FullRegister M (Unit ⊕ Unit)) (p : RotationTree ι GaussianGL) : Prop where
  wide : p.Limited (BoundedGaussianGL M)
  full : (paint p seed).sq seed = 0
  high : (paint p (Register.highBits m seed)).sq (Register.highBits m seed) = 0

theorem fast_seed (M : DigitScale ι) (m : ι → ℕ)
    (seed : FullRegister M (Unit ⊕ Unit)) : MetricFixed (Eligible M m seed) seed :=
  fun _ h => h.full

theorem fast_seed_high (M : DigitScale ι) (m : ι → ℕ)
    (seed : FullRegister M (Unit ⊕ Unit)) :
    MetricFixed (Eligible M m seed) (Register.highBits m seed) :=
  fun _ h => h.high

/-- Invariance under i, as a macroscopic arrow. -/
def ImaginaryInvariant (x : Register B n α) : Prop :=
  LimitState.Map (fun i => ComplexDigits.slotG (n i) α imag) x x

theorem paint_represents (p : RotationTree ι GaussianGL)
    {a : Register B n (α ⊕ α)} {x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))} (h : x.Represents a) :
    (paintRaw p x).Represents (paint p a) :=
  p.represents_apply _ h

variable (p : RotationTree ι GaussianGL)

theorem length_paint (x : Register B n (α ⊕ α)) : (paint p x).length = x.length :=
  p.length_applyObj ..

theorem D_paint (x y : Register B n (α ⊕ α)) : (paint p x).D (paint p y) ≤ x.D y :=
  p.D_applyObj ..

theorem paint_mono : Monotone (paint (α := α) (B := B) (n := n) p) :=
  p.applyObj_mono _

theorem paint_anchor (t : ℝ) :
    paint p (LimitState.anchor B (fun i => ComplexDigits (n i) (α ⊕ α)) t) = LimitState.anchor B _ t :=
  p.applyObj_anchor ..

theorem paint_band {l u : ℝ} {x : Register B n (α ⊕ α)} (h : LimitState.Band l u x) :
    LimitState.Band l u (paint p x) :=
  p.applyObj_band _ h

theorem paint_shift (x : Register B n (α ⊕ α)) (t : ℝ) :
    paint p (x.shift t) = (paint p x).shift t :=
  p.applyObj_shift ..

variable [Finite β]

theorem paint_map {m : ι → ℕ} {x : Register B n (α ⊕ α)} {y : Register B m (β ⊕ β)}
    {f : ∀ i, ComplexDigits (n i) (α ⊕ α) → ComplexDigits (m i) (β ⊕ β)}
    (h : ∀ᶠ i in B.U, ∀ g a, f i (rotorAct _ _ g a) = rotorAct _ _ g (f i a))
    (hf : LimitState.Map f x y) :
    LimitState.Map f (paint p x) (paint p y) :=
  p.map_applyObj _ _ h hf

theorem paint_highBits {m : ι → ℕ} (h : m ≤ n) (x : Register B n (α ⊕ α)) :
    Register.highBits m (paint p x) ≤ paint p (Register.highBits m x) :=
  (Register.highBits_le h).mpr <|
    paint_map p (.of_forall fun i g _ => rotorAct_map (Bits.high (h i)) g _) (Register.map_high h x)

theorem paint_lowBits {m : ι → ℕ} (h : m ≤ n) (x : Register B n (α ⊕ α)) :
    paint p (Register.lowBits m x) ≤ Register.lowBits m (paint p x) :=
  (Register.le_lowBits h).mpr <|
    paint_map p (.of_forall fun i g _ => rotorAct_map (Bits.low (h i)).toAddMonoidHom g _)
      (Register.map_low h x)

theorem RotationTree.applyObj_relabel {Γ : Type} {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, AddCommGroup (Y i)]
    [∀ i, Alphabet (X i)] [∀ i, Alphabet (Y i)]
    (p : RotationTree ι Γ) (r : ∀ i, Γ → X i ≃+ X i) (s : ∀ i, Γ → Y i ≃+ Y i)
    (e : ∀ i, X i ≃+ Y i) (h : ∀ i g a, e i (r i g a) = s i g (e i a))
    (x : LimitState B X) :
    p.applyObj s (LimitState.relabel (fun i => (e i).toEquiv) x) =
      LimitState.relabel (fun i => (e i).toEquiv) (p.applyObj r x) :=
  (p.represents_apply s (x.represents.run e)).unique ((p.represents_apply r x.represents).run e)
    (funext fun i => p.applyStateSpace_run i _ _ (e i).toEquiv (h i) _)

theorem paint_relabel {m : ι → ℕ} (e : ∀ i, ComplexDigits (n i) (α ⊕ α) ≃+ ComplexDigits (m i) (β ⊕ β))
    (h : ∀ i g a, e i (rotorAct _ _ g a) = rotorAct _ _ g (e i a))
    (x : Register B n (α ⊕ α)) :
    paint p (LimitState.relabel (fun i => (e i).toEquiv) x) =
      LimitState.relabel (fun i => (e i).toEquiv) (paint p x) :=
  p.applyObj_relabel _ _ e h x

theorem paint_reindex (e : α ≃ β) (x : Register B n (α ⊕ α)) :
    paint p (Register.reindex (e.sumCongr e) x) = Register.reindex (e.sumCongr e) (paint p x) :=
  paint_relabel _ _ (fun _ _ => rotorAct_reindex _ e) _

/-- Pairing twin states horizontally (i.e. pairing then reshuffling).
For products this will equal the pair of pairs. -/
def braid (x : Register B n (α ⊕ α)) (y : Register B n (β ⊕ β)) :
    Register B n ((α ⊕ β) ⊕ α ⊕ β) :=
  Register.reindex (Twin.shuffle ..) (Register.pair x y)

theorem braid_rel (x : Register B n (α ⊕ α)) (y : Register B n (β ⊕ β)) :
    braid x y =
      LimitState.relabel (fun _ => (Twin.binary ..).toEquiv) (x.pack y) :=
  (LimitState.relabel_trans (.addEquiv _) (.addEquiv _) _).symm

theorem paint_braid (x : Register B n (α ⊕ α)) (y : Register B n (β ⊕ β)) :
    paint p (braid x y) = braid (paint p x) (paint p y) := by
  rw [braid_rel, braid_rel]
  unfold paint
  rw [← RotationTree.applyObj_pack]
  exact p.applyObj_relabel _ _ _ (fun _ g a => Twin.binary_rotor g a.1 a.2) _

omit [StateSpace.Facts] in
theorem paintRaw_const (g : GaussianGL) (x : StateFamily B (fun i => ComplexDigits (n i) (α ⊕ α))) :
    paintRaw (.const g) x = StateFamily.run (fun i => rotorAct (n i) α g) x := by
  funext i
  rw [paintRaw_apply, RotationTree.const, RotationTree.run, BoundaryRotation.const_run]
  rfl

theorem paint_const (g : GaussianGL) (x : Register B n (α ⊕ α)) :
    paint (.const g) x =
      LimitState.relabel (fun i => rotorAct (n i) α g) x :=
  (paint_represents (.const g) x.represents).unique (x.represents.run (fun i => rotorAdd (n i) α g))
    (paintRaw_const ..)

/-- Phase rotation (Gaussian unit) of one tray. -/
def dye (u : GaussianIntˣ) (x : Register B n α) : Register B n α :=
  LimitState.relabel (fun _ => (ComplexDigits.slotPhase _ _ u).toEquiv) x

theorem dye_eq (u : GaussianIntˣ) (x : Register B n α) :
    dye u x = x ↔ LimitState.Map (fun i => ComplexDigits.slotG (n i) α u) x x :=
  ⟨fun h => (LimitState.le_relabel (.addEquiv _)).mp h.ge,
    fun h => LimitState.relabel_eq_of_length (.addEquiv _) h le_rfl⟩

theorem dye_imag (x : Register B n α) : dye imag x = x ↔ ImaginaryInvariant x := dye_eq ..

theorem dye_one (x : Register B n α) : dye 1 x = x := by
  exact (dye_eq ..).mpr ((LimitState.map_id_iff.mpr le_rfl).congr_eventually
    (.of_forall fun _ _ => (ComplexDigits.slotG_one _).symm))

theorem dye_neg_one (x : Register B n α) : dye (-1) x = x := by
  exact (dye_eq ..).mpr ((LimitState.map_neg_self x).congr_eventually
    (.of_forall fun _ _ => (ComplexDigits.slotPhase_neg_one _).symm))

theorem paint_phase (u v : GaussianIntˣ) (x y : Register B n α) :
    paint (.const (phase u v)) (Register.pair x y) = Register.pair (dye u x) (dye v y) := by
  rw [paint_const]
  simp_rw [← rotorAdd_toEquiv]
  unfold Register.pair dye
  rw [← LimitState.relabel_prod (.addEquiv _) (.addEquiv _),
    ← LimitState.relabel_trans (.addEquiv _) (.addEquiv (fun _ => rotorAdd _ _ _)),
    ← LimitState.relabel_trans (.prod (.addEquiv _) (.addEquiv _)) (.addEquiv _)]
  congr 1
  funext i
  ext z : 1
  exact (ComplexDigits.binary ..).eq_symm_apply.mpr (by
    change ComplexDigits.binary _ _ _ (rotorAct _ _ (phase u v) ((ComplexDigits.binary ..).symm z)) = _
    rw [binary_phase, AddEquiv.apply_symm_apply]
    rfl)

open Matrix in
theorem arrow_scalarG [DecidableEq α] (g : GaussianInt) (x y : Register B n α) :
    Register.Arrow (constGerm B.U (GaussianInt.toComplex g) • (1 : Matrix α α (UltraGerm B.U ℂ))) x y ↔
      LimitState.Map (fun i => ComplexDigits.slotG (n i) α g) y x := by
  let := Fintype.ofFinite α
  let z := (scalar α g).map GaussianInt.toComplex
  have e : matrixGerm B.U (fun _ => zᵀ) =
      constGerm B.U (GaussianInt.toComplex g) • (1 : Matrix α α (UltraGerm B.U ℂ)) := by
    rw [matrixGerm_const]
    ext i j
    by_cases h : i = j
    · subst j; simp [z, scalar_apply]
    · simp [z, scalar_apply, h]
  rw [← e, Register.arrow_flicker]
  congr! 3
  funext a
  simp only [transpose_transpose, z, ComplexDigits.round_Gaussian, ComplexDigits.actG_scalar_eq]

theorem imaginaryInvariant_iff [DecidableEq α] (x : Register B n α) :
    ImaginaryInvariant x ↔ Register.Arrow (constGerm B.U Complex.I • (1 : Matrix α α (UltraGerm B.U ℂ))) x x := by
  have e : GaussianInt.toComplex imag = Complex.I := by apply Complex.ext <;> simp [imag]
  rw [← e, arrow_scalarG]
  rfl

variable {M : DigitScale ι} {m : ι → ℕ}

theorem imaginaryInvariant_maxwell {x : Register M.toScaledFamily n α} (h : Register.Maxwell M x) :
    ImaginaryInvariant x := by
  classical
  exact (imaginaryInvariant_iff _).mpr (h _ (M.K.log.sub_const _))

theorem highBits_fixed (h : m ≤ n) {x : Register B n (α ⊕ α)} (hx : paint p x = x) :
    paint p (Register.highBits m x) = Register.highBits m x := by
  have hh := paint_highBits p h x
  rw [hx] at hh
  exact (LimitState.eq_of_length_le hh (length_paint ..).le).symm

theorem lowBits_fixed (h : m ≤ n) {x : Register B n (α ⊕ α)} (hx : paint p x = x) :
    paint p (Register.lowBits m x) = Register.lowBits m x := by
  have hh := paint_lowBits p h x
  rw [hx] at hh
  exact LimitState.eq_of_length_le hh (length_paint ..).ge

omit [StateSpace.Facts] in
theorem BoundedGaussianGL.const (M : DigitScale ι) (g : GaussianGL) : BoundedGaussianGL M (fun _ => g) :=
  ⟨LogScale.All.constGerm _, LogScale.All.constGerm _⟩

theorem eligible_fixed {seed : FullRegister M (Unit ⊕ Unit)} (h : m ≤ M.width)
    (hw : p.Limited (BoundedGaussianGL M)) (he : paint p seed = seed) :
    Eligible M m seed p where
  wide := hw
  full := by rw [he, ← LimitState.sq_rep]; simp [StateFamily.sq]
  high := by rw [highBits_fixed _ h he, ← LimitState.sq_rep]; simp [StateFamily.sq]

theorem charged_eligible (h : m ≤ M.width) {x y : FullRegister M Unit}
    (hx : ImaginaryInvariant x) (hy : ImaginaryInvariant y) :
    Charged (Eligible M m (Register.pair x y)) := by
  constructor
  · exact eligible_fixed _ h (RotationTree.limited_brush.mpr fun _ => BoundedGaussianGL.const ..)
      (by rw [paint_phase, (dye_imag _).mpr hx, (dye_imag _).mpr hy])
  · exact eligible_fixed _ h (RotationTree.limited_brush.mpr fun _ => BoundedGaussianGL.const ..)
      (by rw [paint_phase, dye_neg_one, dye_one])

end OAI.NumberTheory.Transcendence.Schanuel.Return
