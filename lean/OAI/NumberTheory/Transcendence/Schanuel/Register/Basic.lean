module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Coordinates
public import OAI.NumberTheory.Transcendence.Schanuel.Growth.Lattice
public import OAI.NumberTheory.Transcendence.Schanuel.MovingFlags.Germ
public import OAI.Analysis.MatrixNorm.InversePair

/-!
# Digital registers: matrices

Root of macro calculus of digital registers for Schanuel.
-/

@[expose] public section
noncomputable section
open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

open OAI.Analysis.MatrixNorm

open Growth MovingFlags Filter
open scoped Alphabet Matrix

/-! ## Scales -/

/-- Macro scale for the digital calculus: `k=K.height ≥ 2` tends to infinity,
`r=log k`; recalling Growth normalization, quantities are divided by `r`
(hence multiplied by `weight = r⁻¹`). Also `N/k` tends to infinity. -/
structure DigitScale (ι : Type) extends ScaledFamily ι where
  K : LogScale U
  two_le : ∀ i, 2 ≤ K.height i
  weight_eq : ∀ i, weight i = (K.log.height i)⁻¹
  N : ι → ℕ
  deep : ∀ c : ℝ, ∀ᶠ i in U, c * K.height i ≤ N i

variable {ι α β γ : Type}

namespace DigitScale

variable (M : DigitScale ι)

abbrev k : ι → ℝ := M.K.height

abbrev r : ι → ℝ := M.K.log.height

def width (i : ι) : ℕ := M.N i + M.N i

lemma k_pos (i) : 0 < M.k i := lt_of_lt_of_le (by norm_num) (M.two_le i)

lemma r_pos (i) : 0 < M.r i := Real.log_pos (lt_of_lt_of_le (by norm_num) (M.two_le i))

lemma weight_pos (i) : 0 < M.weight i := M.weight_eq i ▸ inv_pos.mpr (M.r_pos i)

lemma weight_mul_r (i) : M.weight i * M.r i = 1 :=
  M.weight_eq i ▸ inv_mul_cancel₀ (M.r_pos i).ne'

open Topology

lemma weight_tendsto : Tendsto M.weight M.U (𝓝 0) := by
  rw [funext M.weight_eq]
  exact tendsto_inv_atTop_zero.comp M.K.log.grows

lemma eval_r : M.eval M.r = 1 := by
  rw [← map_one (algebraMap ℝ (RealGerm M.U)), Scale.eval_tendsto_iff]
  simp_rw [weight_mul_r]
  exact tendsto_const_nhds

lemma eval_const (c : ℝ) : M.eval (fun _ => c) = 0 := by
  rw [Scale.eval_eq_zero_iff]
  simpa using M.weight_tendsto.mul_const c

def abyss : LogScale M.U where
  height i := M.N i
  grows := tendsto_atTop_mono' _ (by simpa [EventuallyLE] using M.deep 1) M.K.grows

lemma N_tendsto : Tendsto M.N M.U atTop :=
  tendsto_natCast_atTop_iff.mp M.abyss.grows

lemma width_tendsto : Tendsto M.width M.U atTop :=
  tendsto_atTop_mono (fun _ => Nat.le_add_right ..) M.N_tendsto

variable {F : Type*} [Norm F]

/-- `k^o(1)` -/
abbrev Small : Matrix α β (UltraGerm M.U F) → Prop := M.K.log.All .sub

/-- `exp(O(k))` -/
abbrev Slim : Matrix α β (UltraGerm M.U F) → Prop := M.K.All .mild

/-- `exp(o(N))` -/
abbrev Wide : Matrix α β (UltraGerm M.U F) → Prop := M.abyss.All .sub

lemma sep (c : ℝ) : ∀ᶠ i in M.U, c * M.r i ≤ M.k i := by
  have t : Tendsto (fun i ↦ (c * M.r i) / M.k i) M.U (𝓝 0) :=
    (((Real.isLittleO_log_id_atTop.const_mul_left c).tendsto_div_nhds_zero).comp M.K.grows)
  filter_upwards [t.eventually (ge_mem_nhds one_pos)] with i hi
  exact (div_le_one (M.k_pos i)).mp hi

lemma r_le_k (i) : M.r i ≤ M.k i :=
  (Real.log_le_sub_one_of_pos (M.k_pos i)).trans (sub_le_self _ zero_le_one)

lemma deep_log (c : ℝ) : ∀ᶠ i in M.U, c * M.r i ≤ M.N i := by
  filter_upwards [M.sep c, M.deep 1] with i hi hk
  rw [one_mul] at hk
  exact hi.trans hk

variable {M} {g : Matrix α β (UltraGerm M.U F)}

lemma Small.slim (h : M.Small g) : M.Slim g :=
  fun i j ↦ ((h i j).toMild.stepUp M.sep).toMild

lemma Slim.wide (h : M.Slim g) : M.Wide g :=
  fun i j ↦ (h i j).stepUp M.deep

lemma Small.wide (h : M.Small g) : M.Wide g := h.slim.wide

end DigitScale

/-! ## Registers -/

/-- A macroscopic object on a tuple of complex digits with complex slots indexed by α and n digits. -/
abbrev Register [StateSpace.Facts] (B : ScaledFamily ι) (n : ι → ℕ) (α : Type) [Finite α] :=
  LimitState B (fun i ↦ ComplexDigits (n i) α)

/-- A full-width register on M. -/
abbrev FullRegister [StateSpace.Facts] (M : DigitScale ι) (α : Type) [Finite α] :=
  Register M.toScaledFamily M.width α

namespace Register

variable {u : Ultrafilter ι}

/-- Rounded action on complex digit tuples. **Transpose**: g operates in the wire direction;
q operates in the label direction. -/
def q [Finite β] (n : ι → ℕ) (g : Matrix β α (UltraGerm u ℂ)) (i : ι) :
    ComplexDigits (n i) β → ComplexDigits (n i) α :=
  letI := Fintype.ofFinite β
  ComplexDigits.round ((matrixGerm_surjective u g).choose i)ᵀ

lemma q_flicker [Finite α] [Fintype β] (u : Ultrafilter ι) (n : ι → ℕ)
    (g : ι → Matrix β α ℂ) :
    ∀ᶠ i in u, q n (matrixGerm u g) i = ComplexDigits.round (g i)ᵀ := by
  filter_upwards [matrixGerm_eq.mp (matrixGerm_surjective u (matrixGerm u g)).choose_spec] with i hi
  unfold q
  rw [hi]
  rw [Subsingleton.elim (Fintype.ofFinite β) (inferInstance : Fintype β)]

lemma q_zero [Finite α] [Finite β] (u : Ultrafilter ι) (n : ι → ℕ) :
    ∀ᶠ i in u, q n (0 : Matrix β α (UltraGerm u ℂ)) i = fun _ => 0 := by
  let := Fintype.ofFinite β
  rw [← matrixGerm_zero]
  filter_upwards [q_flicker u n (fun _ => (0 : Matrix β α ℂ))] with i hi
  rw [hi]; funext; simp

lemma q_one [Finite α] [DecidableEq α] (u : Ultrafilter ι) (n : ι → ℕ) :
    ∀ᶠ i in u, q n (1 : Matrix α α (UltraGerm u ℂ)) i = id := by
  let := Fintype.ofFinite α
  rw [← matrixGerm_one]
  filter_upwards [q_flicker u n (fun _ => (1 : Matrix α α ℂ))] with i hi
  rw [hi]; funext; simp

variable [StateSpace.Facts] {B : ScaledFamily ι} {n : ι → ℕ} [Finite α]

section

variable [Finite β]

/-- Matrix arrow on registers, in wire direction: for identity this is ≤. -/
def Arrow (g : Matrix β α (UltraGerm B.U ℂ)) (x : Register B n α) (y : Register B n β) : Prop :=
  LimitState.Map (q n g) y x

variable {x x' : Register B n α} {y y' : Register B n β} {g : Matrix β α (UltraGerm B.U ℂ)}

lemma Arrow.map (h : Arrow g x y) : LimitState.Map (q n g) y x := h

lemma Arrow.weaken (h : Arrow g x y) (hx : x' ≤ x) (hy : y ≤ y') :
    Arrow g x' y' :=
  h.map.weaken hy hx

lemma Arrow.inf (h : Arrow g x y) (h' : Arrow g x' y') :
    Arrow g (x ⊓ x') (y ⊓ y') :=
  h.map.inf h'.map

lemma Arrow.sup (h : Arrow g x y) (h' : Arrow g x' y') :
    Arrow g (x ⊔ x') (y ⊔ y') :=
  h.map.sup h'.map

lemma Arrow.shift (h : Arrow g x y) (s : ℝ) :
    Arrow g (x.shift s) (y.shift s) :=
  h.map.shift _

lemma Arrow.geo (h : Arrow g x y) (h' : Arrow g x' y') (t) :
    Arrow g (x.geo x' t) (y.geo y' t) :=
  h.map.geo h'.map _

@[simp] lemma Arrow.zero (x : Register B n α) (y : Register B n β) : Arrow 0 x y :=
  (LimitState.Map.zero y x).congr_eventually ((q_zero ..).mono fun _ h => congrFun h.symm)

@[simp] lemma arrow_one [DecidableEq α] : Arrow 1 x x' ↔ x ≤ x' :=
  by rw [← LimitState.map_id_iff]; exact LimitState.map_near (.of_eventually ((q_one ..).mono fun _ h => congrFun h))

lemma Arrow.one [DecidableEq α] (x : Register B n α) : Arrow 1 x x := arrow_one.mpr le_rfl

end

lemma arrow_flicker [Fintype β] (g : ι → Matrix β α ℂ) (x : Register B n α) (y : Register B n β) :
    Arrow (matrixGerm B.U g) x y ↔ LimitState.Map (fun i ↦ ComplexDigits.round (g i)ᵀ) y x :=
  LimitState.map_near (.of_eventually ((q_flicker ..).mono fun _ h => congrFun h))

/-! ### Maxwell condition -/

/-- A register is (macroscopically) Maxwell if all k^o(1) complex scalars act. -/
def Maxwell (M : DigitScale ι) (x : Register M.toScaledFamily n α) : Prop :=
  ∀ (z : UltraGerm M.U ℂ), M.K.log.Sub z → ∀ [DecidableEq α],
    Arrow (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x x

variable {M : DigitScale ι} {x x' : Register M.toScaledFamily n α}

lemma maxwell_iff [d : DecidableEq α] :
    Maxwell M x ↔ ∀ z : UltraGerm M.U ℂ, M.K.log.Sub z →
      Arrow (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x x := by
  refine ⟨fun h z hz => h z hz, fun h z hz inst => ?_⟩
  have : inst = d := Subsingleton.elim ..
  subst inst
  exact h z hz

lemma Maxwell.inf (h : Maxwell M x) (h' : Maxwell M x') : Maxwell M (x ⊓ x') :=
  fun z hz _ ↦ (h z hz).inf (h' z hz)

lemma Maxwell.sup (h : Maxwell M x) (h' : Maxwell M x') : Maxwell M (x ⊔ x') :=
  fun z hz _ ↦ (h z hz).sup (h' z hz)

lemma Maxwell.shift (h : Maxwell M x) (s : ℝ) : Maxwell M (x.shift s) :=
  fun z hz _ ↦ (h z hz).shift _

lemma Maxwell.geo (h : Maxwell M x) (h' : Maxwell M x') (t) :
    Maxwell M (x.geo x' t) :=
  fun z hz _ ↦ (h z hz).geo (h' z hz) _

end Register

/-! ## Slicing complex digits -/

namespace Line

variable {n : ℕ}

def place (a m : ℕ) (x : Line n) : Line m :=
  (Bits.place a m x.1, Bits.place a m x.2)

lemma place_apply (a m) (x : Line n) :
    place a m x = (Bits.place a m x.1, Bits.place a m x.2) := rfl

lemma cut_place {a m} (h : a + n ≤ m) (x : Line n) :
    cut a n (place a m x) = x :=
  Prod.ext (Bits.cut_place h _) (Bits.cut_place h _)

end Line

namespace ComplexDigits

variable {n : ℕ}

/-- Like cut, but start bits can vary by slot. -/
def slice (s : α → ℕ) (m : ℕ) (x : ComplexDigits n α) : ComplexDigits m α :=
  fun a => Line.cut (s a) m (x a)

/-- Insert bits (truncating if necessary), at slot-varying starts. -/
def injectAt (s : α → ℕ) (m : ℕ) (x : ComplexDigits n α) : ComplexDigits m α :=
  fun a => Line.place (s a) m (x a)

def place (a m : ℕ) (x : ComplexDigits n α) : ComplexDigits m α :=
  injectAt (fun _ => a) m x

lemma slice_const (a m) (x : ComplexDigits n α) :
    slice (fun _ => a) m x = cut a m x := rfl

lemma place_apply (a m) (x : ComplexDigits n α) (i) :
    place a m x i = Line.place a m (x i) := rfl

lemma slice_apply (s m) (x : ComplexDigits n α) (i) :
    slice s m x i = Line.cut (s i) m (x i) := rfl

lemma injectAt_apply (s m) (x : ComplexDigits n α) (i) :
    injectAt s m x i = Line.place (s i) m (x i) := rfl

lemma slice_injectAt {s : α → ℕ} {m} (h : ∀ i, s i + n ≤ m) (x : ComplexDigits n α) :
    slice s n (injectAt s m x) = x :=
  funext fun i => Line.cut_place (h i) _

lemma cut_place {a m} (h : a + n ≤ m) (x : ComplexDigits n α) :
    cut a n (place a m x) = x :=
  slice_injectAt (s := fun _ => a) (fun _ => h) _

lemma slice_slice (s t : α → ℕ) {m p} (x : ComplexDigits n α) (h : ∀ i, t i + p ≤ m) :
    slice t p (slice s m x) = slice (s + t) p x :=
  funext fun i => Prod.ext (Bits.cut_cut _ _ _ (h i)) (Bits.cut_cut _ _ _ (h i))

end ComplexDigits

end OAI.NumberTheory.Transcendence.Schanuel
