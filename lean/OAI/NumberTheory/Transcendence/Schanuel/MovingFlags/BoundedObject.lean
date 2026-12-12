module

public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Fitting
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Operations
public import OAI.NumberTheory.Transcendence.Schanuel.Register.Products

/-!
# The lattice of bounded states

States bounded between levels zero and one form a modular lattice with a length valuation.
Matrix images and preimages define a rank adjunction. `MatrixLaws` records how these maps
interact with composition, conjugation and scalar multiplication.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

open Filter Matrix Growth
open scoped Alphabet

variable [StateSpace.Facts] {ι : Type} {M : DigitScale ι}

structure BoundedObject (M : DigitScale ι) (I : Type) [Fintype I] [DecidableEq I] where
  val : FullRegister M I
  band : val.Band 0 1

variable {I J L : Type} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]

namespace BoundedObject

lemma ext {x y : BoundedObject M I} (h : x.val = y.val) : x = y := by
  cases x; cases y; cases h; rfl

instance : LE (BoundedObject M I) := ⟨fun x y => x.val ≤ y.val⟩
instance : LT (BoundedObject M I) := ⟨fun x y => x.val < y.val⟩
instance : Max (BoundedObject M I) := ⟨fun x y => ⟨_, x.band.sup y.band⟩⟩
instance : Min (BoundedObject M I) := ⟨fun x y => ⟨_, x.band.inf y.band⟩⟩

instance : Lattice (BoundedObject M I) :=
  Function.Injective.lattice val (@ext _ _ _ _ _ _) Iff.rfl
    Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsModularLattice (BoundedObject M I) where
  sup_inf_le_assoc_of_le {_} b {_} h := IsModularLattice.sup_inf_le_assoc_of_le b.val h

lemma sup_val (x y : BoundedObject M I) : (x ⊔ y).val = x.val ⊔ y.val := rfl

lemma inf_val (x y : BoundedObject M I) : (x ⊓ y).val = x.val ⊓ y.val := rfl

def score : Score (BoundedObject M I) (RealGerm M.U) where
  length x := x.val.length
  strict := fun _ _ h => LimitState.length_strictMono h
  valn x y := (add_comm ..).trans (LimitState.valuation x.val y.val)

lemma length_val (x : BoundedObject M I) : x.val.length = score.length x := rfl

lemma D_val (x y : BoundedObject M I) : x.val.D y.val = score.D x y :=
  LimitState.D_via_sup x.val y.val

class MatrixBounds (M : DigitScale ι) : Prop where
  q_quasi {I J : Type} [Finite I] [Finite J] (g : Matrix J I (UltraGerm M.U ℂ)) :
    M.toScale.QuasiAdditive (Register.q M.width g)
  lineup_band {I : Type} [Fintype I] [DecidableEq I] (x : I → BoundedObject M Unit) :
    (Register.lineup (fun i => (x i).val)).Band 0 1

section Basic
variable [MatrixBounds M]

def lineup (x : I → BoundedObject M Unit) : BoundedObject M I :=
  ⟨_, MatrixBounds.lineup_band x⟩

def repeatAt (x : BoundedObject M Unit) (I : Type) [Fintype I] [DecidableEq I] : BoundedObject M I :=
  lineup (fun _ => x)

omit [MatrixBounds M] in
def bar (x : BoundedObject M I) : BoundedObject M I :=
  ⟨_, Register.band_conj x.band⟩

private lemma rank {B : ScaledFamily ι} {X Y : ι → Type}
    [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    [∀ i, AddCommGroup (Y i)] [∀ i, Alphabet (Y i)]
    {f : ∀ i, Y i → X i} (hf : B.QuasiAdditive f) {x : LimitState B X} {y : LimitState B Y}
    (hx : x.Band 0 1) (hy : y.Band 0 1) :
    (LimitState.back f 0 x).D y = x.D (LimitState.forward f 1 y) :=
  le_antisymm
    ((LimitState.D_anti_right ((LimitState.map_forward hf 1 y).back_le hy.lower) _).trans (LimitState.D_back hf ..))
    ((LimitState.D_mono_left ((LimitState.map_back hf 0 x).le_forward hx.upper) _).trans (LimitState.D_forward hf ..))

def wire (M : DigitScale ι) [MatrixBounds M] (g : Matrix J I (UltraGerm M.U ℂ)) :
    RankAdjunction (score (M := M) (I := I)) (score (I := J) (M := M)) where
  push x := ⟨Register.push g x.val, x.band.back (MatrixBounds.q_quasi g)⟩
  pull y := ⟨Register.pull g y.val, y.band.forward (MatrixBounds.q_quasi g)⟩
  rank x y := by
    rw [← D_val, ← D_val]
    exact rank (MatrixBounds.q_quasi g) x.band y.band

def shaft (M : DigitScale ι) [MatrixBounds M] (I : Type) [Fintype I] [DecidableEq I] (z : UltraGerm M.U ℂ) :
    RankAdjunction (score (M := M) (I := I)) (score (I := I) (M := M)) :=
  wire M (z • 1)

/-- Maxwell axiom on a single panel. -/
def Maxwell (x : BoundedObject M I) : Prop :=
  ∀ z : UltraGerm M.U ℂ, M.K.log.Sub z → (shaft M I z).push x ≤ x

lemma wire_le {g : Matrix J I (UltraGerm M.U ℂ)} {x : BoundedObject M I} {y : BoundedObject M J} :
    (wire M g).push x ≤ y ↔ Register.Arrow g x.val y.val :=
  (LimitState.back_le (MatrixBounds.q_quasi g)).trans (and_iff_right y.band.lower)

lemma maxwell_iff {x : BoundedObject M I} : x.Maxwell ↔ Register.Maxwell M x.val :=
  by rw [Register.maxwell_iff]; exact forall₂_congr (fun _ _ => wire_le)

lemma wire_push_val (g : Matrix J I (UltraGerm M.U ℂ)) (x : BoundedObject M I) :
    ((wire M g).push x).val = Register.push g x.val := rfl

lemma wire_pull_val (g : Matrix J I (UltraGerm M.U ℂ)) (y : BoundedObject M J) :
    ((wire M g).pull y).val = Register.pull g y.val := rfl

omit [MatrixBounds M] in
lemma bar_val (x : BoundedObject M I) : x.bar.val = Register.conj x.val := rfl

lemma lineup_val (x : I → BoundedObject M Unit) :
    (lineup x).val = Register.lineup fun i => (x i).val := rfl

end Basic

lemma bar_bar (x : BoundedObject M I) : x.bar.bar = x :=
  ext (Register.conj_conj _)

lemma bar_length (x : BoundedObject M I) : score.length x.bar = score.length x :=
  Register.length_conj x.val

lemma bar_mono {x y : BoundedObject M I} (h : x ≤ y) : x.bar ≤ y.bar :=
  Register.conj_mono (show x.val ≤ y.val from h)

lemma bar_sup (x y : BoundedObject M I) : (x ⊔ y).bar = x.bar ⊔ y.bar :=
  ext (Register.conj_sup x.val y.val)

lemma bar_inf (x y : BoundedObject M I) : (x ⊓ y).bar = x.bar ⊓ y.bar :=
  ext (Register.conj_inf x.val y.val)

lemma bar_le {x y : BoundedObject M I} : x.bar ≤ y ↔ x ≤ y.bar :=
  Register.conj_le_iff

/-- Real entries. -/
def RealEntries {I J : Type} {u : Ultrafilter ι} (g : Matrix J I (UltraGerm u ℂ)) : Prop :=
  ∀ j i, ∃ f : ι → ℝ, g j i = seqGerm u (fun k => (f k : ℂ))

class MatrixLaws (M : DigitScale ι) : Prop extends MatrixBounds M where
  wire_one {I : Type} [Fintype I] [DecidableEq I] : wire M (1 : Matrix I I _) = RankAdjunction.one _
  wire_mul {I J L : Type}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] [Fintype L] [DecidableEq L]
    {g : Matrix L J (UltraGerm M.U ℂ)} {h : Matrix J I (UltraGerm M.U ℂ)}
    (hg : M.Small g) (hh : M.Small h) :
    wire M (g*h) = (wire M g).comp (wire M h)
  wire_lineup {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {g : Matrix J I (UltraGerm M.U ℂ)} {x : I → BoundedObject M Unit} {y : J → BoundedObject M Unit}
    (h : ∀ i j, (shaft M Unit (g j i)).push (x i) ≤ y j) :
    (wire M g).push (lineup x) ≤ lineup y
  shaft_lineup {I : Type} [Fintype I] [DecidableEq I]
    (z : UltraGerm M.U ℂ) (x : I → BoundedObject M Unit) :
    (shaft M I z).push (lineup x) = lineup (fun i => (shaft M Unit z).push (x i))
  lineup_mono {I : Type} [Fintype I] [DecidableEq I] : Monotone (lineup (M := M) (I := I))
  lineup_length {I : Type} [Fintype I] [DecidableEq I] (x : I → BoundedObject M Unit) :
    score.length (lineup x) = ∑ i, score.length (x i)
  lineup_sup {I : Type} [Fintype I] [DecidableEq I] (x y : I → BoundedObject M Unit) :
    lineup x ⊔ lineup y = lineup fun i => x i ⊔ y i
  lineup_inf {I : Type} [Fintype I] [DecidableEq I] (x y : I → BoundedObject M Unit) :
    lineup x ⊓ lineup y = lineup fun i => x i ⊓ y i
  marker_lineup {I : Type} [Fintype I] [DecidableEq I] (x : BoundedObject M Unit)
    (hx : x.val = FullRegister.marker M Unit) :
    (repeatAt x I).val = FullRegister.marker M I
  bar_lineup {I : Type} [Fintype I] [DecidableEq I] (x : I → BoundedObject M Unit) :
    (lineup x).bar = lineup (fun i => (x i).bar)
  maxwell_bar {I : Type} [Fintype I] [DecidableEq I] {x : BoundedObject M I} : x.Maxwell → x.bar.Maxwell
  bar_push {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {g : Matrix J I (UltraGerm M.U ℂ)} (hg : RealEntries g) (x : BoundedObject M I) :
    (wire M g).push x.bar = ((wire M g).push x).bar
  tight_kill {x y : BoundedObject M Unit} (hx : FullRegister.Tight x.val) (hy : FullRegister.Tight y.val)
    {z : UltraGerm M.U ℂ} (hz : M.K.Tiny z) : (shaft M Unit z).push x ≤ y

omit [StateSpace.Facts] in
lemma shaft_small (I : Type) [DecidableEq I] {z : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) :
    M.Small (z • (1 : Matrix I I (UltraGerm M.U ℂ))) := by
  intro i j
  rw [Matrix.smul_apply, smul_eq_mul]
  exact hz.mul (LogScale.All.sub_one i j)

open MatrixLaws

variable [MatrixLaws M]
variable {g : Matrix J I (UltraGerm M.U ℂ)}

lemma shaft_one : shaft M I 1 = RankAdjunction.one _ := by
  rw [shaft, one_smul, wire_one]

lemma shaft_mul {z t : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) (ht : M.K.log.Sub t) :
    shaft M I (z*t) = (shaft M I z).comp (shaft M I t) := by
  unfold shaft
  rw [← wire_mul (shaft_small _ hz) (shaft_small _ ht), Matrix.smul_mul, Matrix.one_mul,
    smul_smul]

lemma shaft_wire {z : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) (hg : M.Small g) :
    (shaft M J z).comp (wire M g) = (wire M g).comp (shaft M I z) := by
  unfold shaft
  rw [← wire_mul (shaft_small _ hz) hg, ← wire_mul hg (shaft_small _ hz),
    Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul, Matrix.mul_one]

lemma pull_bar (hg : RealEntries g) (y : BoundedObject M J) :
    (wire M g).pull y.bar = ((wire M g).pull y).bar :=
  le_antisymm
    (bar_le.mp ((wire M g).adj.mp (by
      rw [bar_push hg, bar_le]
      exact (wire M g).counit _)))
    ((wire M g).adj.mp (by
      rw [bar_push hg]
      exact bar_mono ((wire M g).counit _)))

lemma repeat_mono {x y : BoundedObject M Unit} (h : x ≤ y) :
    x.repeatAt I ≤ y.repeatAt I :=
  lineup_mono (fun _ => h)

lemma repeat_bar (x : BoundedObject M Unit) :
    (x.repeatAt I).bar = x.bar.repeatAt I :=
  bar_lineup _

lemma axes_repeat {p b i j : BoundedObject M Unit} (a : Axes p b i j) :
    Axes (p.repeatAt I) (b.repeatAt I) (i.repeatAt I) (j.repeatAt I) :=
  ⟨by unfold repeatAt; rw [lineup_inf, ← a.inf],
   by unfold repeatAt; rw [lineup_sup, ← a.sup]⟩

lemma reaches_repeat {p i : BoundedObject M Unit} {z : UltraGerm M.U ℂ}
    (h : (shaft M Unit z).Reaches p i) :
    (shaft M I z).Reaches (p.repeatAt I) (i.repeatAt I) where
  low := by
    unfold repeatAt
    rw [shaft_lineup]
    exact lineup_mono (fun _ => h.low)
  sweeps := by
    unfold repeatAt
    rw [shaft_lineup, lineup_sup]
    simp_rw [h.sweeps]

namespace Maxwell

variable {x x' : BoundedObject M I} {y : BoundedObject M J}

lemma sup (hx : x.Maxwell) (hx' : x'.Maxwell) : (x ⊔ x').Maxwell := by
  intro z hz
  rw [RankAdjunction.push_sup]
  exact sup_le_sup (hx z hz) (hx' z hz)

lemma inf (hx : x.Maxwell) (hx' : x'.Maxwell) : (x ⊓ x').Maxwell := by
  intro z hz
  exact le_inf (((shaft M I z).push_mono inf_le_left).trans (hx z hz))
    (((shaft M I z).push_mono inf_le_right).trans (hx' z hz))

lemma push (hx : x.Maxwell) (hg : M.Small g) : ((wire M g).push x).Maxwell := by
  intro z hz
  rw [← RankAdjunction.comp_push, shaft_wire hz hg, RankAdjunction.comp_push]
  exact (wire M g).push_mono (hx z hz)

lemma pull (hy : y.Maxwell) (hg : M.Small g) : ((wire M g).pull y).Maxwell := by
  intro z hz
  rw [RankAdjunction.adj, ← RankAdjunction.comp_pull, ← shaft_wire hz hg, RankAdjunction.comp_pull]
  exact (wire M g).pull_mono ((shaft M J z).adj.mp (hy z hz))

lemma lineup {x : I → BoundedObject M Unit} (hx : ∀ i, (x i).Maxwell) : (lineup x).Maxwell := by
  intro z hz
  rw [shaft_lineup]
  exact lineup_mono (fun i => hx i z hz)

lemma monotone_factor (hx : x.Maxwell) {z t : UltraGerm M.U ℂ}
    (hz : M.K.log.Sub z) (ht : M.K.log.Sub t) :
    (shaft M I (t*z)).push x ≤ (shaft M I z).push x := by
  rw [mul_comm, shaft_mul hz ht, RankAdjunction.comp_push]
  exact (shaft M I z).push_mono (hx t ht)

lemma anti_factor (hx : x.Maxwell) {z t : UltraGerm M.U ℂ}
    (hz : M.K.log.Sub z) (ht : M.K.log.Sub t) :
    (shaft M I z).pull x ≤ (shaft M I (t*z)).pull x := by
  rw [shaft_mul ht hz, RankAdjunction.comp_pull]
  exact (shaft M I z).pull_mono ((shaft M I t).adj.mp (hx t ht))

variable {x : BoundedObject M Unit}

lemma repeat_push_le (hx : x.Maxwell) (hg : M.Small g) :
    (wire M g).push (x.repeatAt I) ≤ x.repeatAt J :=
  wire_lineup (fun i j => hx _ (hg j i))

end Maxwell

/-- Wire matrix with a small section. -/
structure Onto (g : Matrix J I (UltraGerm M.U ℂ)) : Prop where
  small : M.Small g
  split : ∃ f : Matrix I J (UltraGerm M.U ℂ), M.Small f ∧ g * f = 1

/-- Wire matrix with a small retraction. -/
structure Into (g : Matrix J I (UltraGerm M.U ℂ)) : Prop where
  small : M.Small g
  split : ∃ f : Matrix I J (UltraGerm M.U ℂ), M.Small f ∧ f * g = 1

lemma Onto.repeat_push (h : Onto g) {x : BoundedObject M Unit} (hx : x.Maxwell) :
    (wire M g).push (x.repeatAt I) = x.repeatAt J := by
  refine (hx.repeat_push_le h.small).antisymm ?_
  obtain ⟨f,hf,e⟩ := h.split
  have z := (wire M g).push_mono (hx.repeat_push_le hf)
  rwa [← RankAdjunction.comp_push, ← wire_mul h.small hf, e, wire_one, RankAdjunction.one_push] at z

lemma Into.repeat_pull (h : Into g) {x : BoundedObject M Unit} (hx : x.Maxwell) :
    (wire M g).pull (x.repeatAt J) = x.repeatAt I := by
  refine le_antisymm ?_ ((wire M g).adj.mp (hx.repeat_push_le h.small))
  obtain ⟨f,hf,e⟩ := h.split
  have z := (wire M g).pull_mono ((wire M f).adj.mp (hx.repeat_push_le hf))
  rwa [← RankAdjunction.comp_pull, ← wire_mul hf h.small, e, wire_one, RankAdjunction.one_pull] at z

omit [MatrixLaws M] in
lemma realized_D {x y : BoundedObject M I} {c : ℝ} (h : score.D x y ≤ algebraMap ℝ _ c) :
    algebraMap ℝ _ (score.D x y).toReal = score.D x y := by
  have hn : algebraMap ℝ _ 0 ≤ score.D x y := by
    rw [map_zero, ← D_val]
    exact LimitState.D_nonneg ..
  rw [← D_val] at *
  unfold LimitState.D at *
  rw [← LimitState.defect_rep] at *
  exact (trim_bounded hn h).symm

end BoundedObject

end OAI.NumberTheory.Transcendence.Schanuel.MovingFlags
