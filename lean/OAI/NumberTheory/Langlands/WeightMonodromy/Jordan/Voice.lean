module

public import Mathlib.Topology.MetricSpace.Ultra.Pi

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Script
public import OAI.NumberTheory.Langlands.WeightMonodromy.Rows.Shifts.JordanShifts
public import OAI.ArithmeticGeometry.Langlands.Codec.Digits
public import OAI.ArithmeticGeometry.Langlands.WordFrame

/-!
# One local place in the experiment

A voice consists of integral rows and columns, marked out with
coordinates in which the tiny inertia augmentation is a coordinate
subspace. Its *wind* is the induced operator at the chosen Weil
element, shifting the projected rows.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open ArithmeticGeometry.Langlands LinearAlgebra.Langlands

open scoped Classical

section Cut

variable {ι : Type} [Fintype ι]

def active (v : Finset ι) : Finset ι := vᶜ

theorem mem_active {v : Finset ι} {i} : i ∈ active v ↔ i ∉ v := Finset.mem_compl

variable {R : Type} [CommRing R]

def cut (v : Finset ι) : (ι → R) →ₗ[R] (v → R) :=
  LinearMap.pi fun i ↦ LinearMap.proj i.val

def pad (v : Finset ι) : (v → R) →ₗ[R] (ι → R) :=
  dotAdj (cut v)

variable (v : Finset ι)

omit [Fintype ι] in
theorem cut_apply (x : ι → R) (i) : cut v x i = x i := rfl

theorem pad_dot (x : v → R) (y) : pad v x ⬝ᵥ y = x ⬝ᵥ cut v y := dotAdj_dot ..

theorem pad_apply (x : v → R) (i) :
    pad v x i = if h : i ∈ v then x ⟨i,h⟩ else 0 := by
  rw [pad, dotAdj_apply]
  split
  · next h =>
      rw [show cut v (Pi.basisFun R ι i) = Pi.basisFun R v ⟨i,h⟩ from ?_, basisFun_dot]
      funext j
      simp [cut_apply, Pi.basisFun_apply, Pi.single_apply, Subtype.ext_iff]
  · next h =>
      rw [show cut v (Pi.basisFun R ι i) = 0 from ?_, zero_dotProduct]
      funext j
      have ne : j.val ≠ i := fun e ↦ h (e ▸ j.property)
      simp [cut_apply, Pi.basisFun_apply, ne]

theorem cut_pad (x : v → R) : cut v (pad v x) = x := by
  funext i; simp [cut_apply, pad_apply]

theorem split_pad (x : ι → R) :
    pad v (cut v x) + pad (active v) (cut (active v) x) = x := by
  funext i
  by_cases h : i ∈ v <;> simp [pad_apply, mem_active, h, cut_apply]

theorem active_pad (x : v → R) : cut (active v) (pad v x) = 0 := by
  funext i
  simp [cut_apply, pad_apply, mem_active.mp i.property]

variable {K : Type} [NormedField K]

theorem norm_cut (x : ι → K) : ‖cut v x‖ ≤ ‖x‖ :=
  (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i ↦ norm_le_pi_norm x i.val

theorem norm_pad [IsUltrametricDist K] (x : v → K) : ‖pad v x‖ = ‖x‖ :=
  le_antisymm (norm_dotAdj_le _ (norm_cut v) _)
    (by simpa only [cut_pad] using norm_cut v (pad v x))

end Cut

open NumberField

variable {G E K L ι : Type} [Group G] [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  [NontriviallyNormedField L] [LocalFld L] [IsUltrametricDist L]
  [Fintype ι]

variable {S : Script G E}

def grain (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
    (d : ℕ) : ℝ := (((resChar K).val : ℝ) ^ d)⁻¹

theorem grain_le {d k : ℕ} (h : k ≤ d) : grain K d ≤ grain K k := by
  have g := resChar_real_gt K
  exact inv_anti₀ (pow_pos (lt_trans zero_lt_one g) _) (pow_le_pow_right₀ g.le h)

structure Voice (S : Script G E) (K ι : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] [Fintype ι] where
  c : Codec E K
  row : G → ι → K
  col : G → ι → K
  v : Finset ι
  wind : Rows.Shifts G K (active v)

namespace Voice

variable (V : Voice S K ι)

def diff (g : G) (i : S.I) : V.v → K :=
  cut _ (V.row (i.val*g)) - cut _ (V.row g)

structure Good : Prop where
  norm_row (g) : ‖V.row g‖ = 1
  norm_col (g) : ‖V.col g‖ = 1
  span_row : Submodule.span K (Set.range V.row) = ⊤
  span_col : Submodule.span K (Set.range V.col) = ⊤
  tick {g h t} : S.tick (g*h⁻¹) t → V.c.emb t = V.row g ⬝ᵥ V.col h
  col_close {d g h} : S.near d g h → ‖V.col g - V.col h‖ ≤ grain K d
  row_left {d g h} : S.near d g h → ∀ a, ‖V.row (a*g) - V.row (a*h)‖ ≤ grain K d
  span_diff : Submodule.span K (Set.range (Function.uncurry V.diff)) = ⊤
  transport (g) : ∃ T : Module.End K (V.v → K), (∀ x, ‖T x‖ = ‖x‖) ∧
    ∀ i, T (V.diff 1 i) = V.diff g i
  shifts : V.wind.Good
  cut_row (g) : cut _ (V.row g) = V.wind.row g
  wind_g : V.wind.g = S.w
  primitive (g) : ‖V.wind.row g‖ = 1
  invariant {i} : i ∈ S.I → ∀ g, V.wind.row (i*g) = V.wind.row g

end Voice

theorem ultr_sub {A : Type*} [NormedAddCommGroup A] [IsUltrametricDist A] {x y : A} {r}
    (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) : ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le hx (by rwa [norm_neg]))

namespace Voice.Good

open Word

variable {V : Voice S K ι} (hv : V.Good)
include hv

theorem row_close {d g h} (s : S.near d g h) : ‖V.row g - V.row h‖ ≤ grain K d := by
  simpa using hv.row_left s 1

theorem wind_close {d g h} (s : S.near d g h) : ‖V.wind.row g - V.wind.row h‖ ≤ grain K d := by
  rw [← hv.cut_row, ← hv.cut_row, ← map_sub]
  exact (norm_cut ..).trans (hv.row_close s)

theorem norm_diff (g i) : ‖V.diff g i‖ ≤ 1 :=
  ultr_sub ((norm_cut ..).trans (hv.norm_row _).le) ((norm_cut ..).trans (hv.norm_row _).le)

theorem diff_close {d g h} (s : S.near d g h) (i) : ‖V.diff g i - V.diff h i‖ ≤ grain K d := by
  rw [Voice.diff, Voice.diff, sub_sub_sub_comm, ← map_sub, ← map_sub]
  exact ultr_sub ((norm_cut ..).trans (hv.row_left s _)) ((norm_cut ..).trans (hv.row_close s))

variable {b : Board} {Q : Show G b} {n slots coarse fine t : ℕ} {cap : ℝ}
  (play : Q.Plays S n slots coarse fine cap)

include play

theorem row_red (le : t ≤ fine) {h} {x : b.H h} {g g'}
    (hg : Q.hi x g) (hg' : Q.hi x g') :
    redVec t (V.row g) = redVec t (V.row g') :=
  ((redVec_self (hv.norm_row _).le).eq_iff (redVec_self (hv.norm_row _).le)).mpr
    ((hv.row_close (play.hi_near hg hg')).trans (grain_le le))

theorem col_red (le : t ≤ fine) {l} {x : b.L l} {g g'}
    (hg : Q.lo x g) (hg' : Q.lo x g') :
    redVec t (V.col g) = redVec t (V.col g') :=
  ((redVec_self (hv.norm_col _).le).eq_iff (redVec_self (hv.norm_col _).le)).mpr
    ((hv.col_close (play.lo_near hg hg')).trans (grain_le le))

theorem orbit_close {h} {o : b.O h} {g g'}
    (hg : Q.atOrbit o g) (hg' : Q.atOrbit o g') :
    ‖V.wind.row g - V.wind.row g'‖ ≤ grain K fine := by
  obtain ⟨x,rfl,hg⟩ := hg
  obtain ⟨i,hi,hi'⟩ := play.orbit x hg'
  simpa only [hv.invariant hi] using hv.wind_close (play.hi_near hg hi')

end Voice.Good

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
