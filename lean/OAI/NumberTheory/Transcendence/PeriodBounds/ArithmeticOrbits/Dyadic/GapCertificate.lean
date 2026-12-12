module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Certificates
public import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.HeightBounds
public import OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitCodePair
import all OAI.NumberTheory.Transcendence.IteratedPeriods.OrbitSeparation
public import Mathlib.Topology.LocallyConstant.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Block
import OAI.NumberTheory.Transcendence.Shared.PadicMod


noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.InsertionMatch

open OAI.NumberTheory.Transcendence.IteratedPeriods OrbitBounds
open Filter Set Matrix

variable {I : Type} [DecidableEq I] [Fintype I]

section

local notation "Z" => ℤ_[2]
local notation "F" => ℚ_[2]

variable {Γ : Subgroup (GL I Z)} {v : I → Z}

theorem scaled_mem_orbitSpan {W : Summand I} {d : ℤ}
    (mem : OrbitBounds.orbit Γ v ⊆ W.over Z) (hh : OrbitIndexBound W v Γ d)
    {z} (hz : z ∈ W.over Z) :
    (d : Z) • z ∈ Submodule.span Z (OrbitBounds.orbit Γ v) := by
  obtain ⟨g, hg⟩ := hh
  let c := W.coord.map (Int.castRingHom Z)
  let i := W.incl.map (Int.castRingHom Z)
  let y := of fun j => (g j).val.val *ᵥ v
  have ym (j) : y j ∈ OrbitBounds.orbit Γ v := ⟨g j, rfl⟩
  have ic {x} (hx : x ∈ W.over Z) : i *ᵥ c *ᵥ x = x := by
    simp only [i, c, ← mv_eq_mulVec, mv_intCast]
    exact W.mem_iff_incl.mp hx
  let M := of fun j => c *ᵥ y j
  have bound : Mᵀ.det ∣ (d : Z) := by
    rw [det_transpose]
    exact hg
  have range : LinearMap.range (i * Mᵀ).mulVecLin ≤ Submodule.span Z (OrbitBounds.orbit Γ v) := by
    rw [range_mulVecLin]
    refine Submodule.span_mono ?_
    rintro _ ⟨j, rfl⟩
    change i *ᵥ c *ᵥ y j ∈ _
    rw [ic (mem (ym j))]
    exact ym j
  obtain ⟨r, hr⟩ := bound
  rw [hr, mul_comm, mul_smul]
  refine Submodule.smul_mem _ _ (range ⟨Mᵀ.adjugate *ᵥ c *ᵥ z, ?_⟩)
  rw [mulVecLin_apply, ← mulVec_mulVec, mulVec_mulVec _ Mᵀ, mul_adjugate,
    smul_mulVec, one_mulVec, mulVec_smul, ic hz]

-- Move from Z to F.
@[expose] public def orbitF (Γ : Subgroup (GL I Z)) (v : I → Z) : Set (I → F) :=
  (fun x j => (x j : F)) '' OrbitBounds.orbit Γ v

def seedMatrix (W : Summand I) (d : ℤ) : Matrix I I ℤ :=
  of fun i j => if j ∈ W.s then d * W.B.val i j else 0

theorem seeds_aux {W : Summand I} {d : ℤ} (hd : d ≠ 0)
    (mem : OrbitBounds.orbit Γ v ⊆ W.over Z) (hh : OrbitIndexBound W v Γ d) :
    let A : I → I → F := fun j i => seedMatrix W d i j
    (∀ j, A j ∈ Submodule.span Z (orbitF Γ v)) ∧
      Submodule.span F (range A) = Submodule.span F (orbitF Γ v) := by
  intro A
  have scale (j : W.s) : A j = (d : F) • (W.incl.map (Int.castRingHom F)).col j := by
    ext i
    simp [A, seedMatrix, Summand.incl, j.prop]
  have small (j) : A j ∈ Submodule.span Z (orbitF Γ v) := by
    by_cases hj : j ∈ W.s
    case neg =>
      rw [show A j = 0 from funext fun _ => by simp [A, seedMatrix, hj]]
      exact Submodule.zero_mem _
    let s : W.s := ⟨j, hj⟩
    rw [scale s]
    let L : (I → Z) →ₗ[Z] (I → F) := LinearMap.compLeft (Algebra.linearMap Z F) I
    rw [show orbitF Γ v = L '' OrbitBounds.orbit Γ v from rfl, ← Submodule.map_span]
    refine ⟨_, scaled_mem_orbitSpan mem hh (W.col_mem_over s), ?_⟩
    ext i
    simp [L]
  refine ⟨small, le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.span_le_restrictScalars Z F _ (small j)
  refine le_trans (b := W.over F) ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact W.map_mem_over (algebraMap Z F) (mem hx)
  rw [W.over_eq_span, Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  apply (Submodule.smul_mem_iff _ (show (d : F) ≠ 0 by exact_mod_cast hd)).mp
  rw [← scale]
  exact Submodule.subset_span ⟨_, rfl⟩

section

variable {Ω : Type} {l : Filter Ω} {k : Ω → ℝ} [Grows l k]

public lemma qpow {A : Type*} [SeminormedRing A] {x : Ω → A}
    (hx : Quiet l k x) (m : ℕ) :
    Quiet l k (fun n => x n ^ m) := by
  induction m with
  | zero => simpa using Quiet.const (l := l) (k := k) (1 : A)
  | succ m ih => simp_rw [pow_succ]; exact ih.mul hx

open OAI.NumberTheory.Transcendence.PeriodRelations.Orbit

lemma spanCap_small (N : ℕ) (a b : Ω → ℕ)
    (h : Quiet l k (fun n => (2 : ℤ) ^ (a n + b n))) :
    Quiet l k (fun n => (spanCap N (2 ^ a n) : ℤ)) := by
  -- adapt from subpower_spanCap
  have ha : Quiet l k (fun n => (2 : ℤ) ^ a n) := by
    refine h.mono (.of_forall fun n => ?_)
    rw [norm_pow, norm_pow]
    exact pow_le_pow_right₀ (by norm_num [Int.norm_eq_abs]) (Nat.le_add_right ..)
  have hx := ha.add (Quiet.const (1 : ℤ))
  simp only [spanCap, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]
  exact (((Quiet.const _).mul hx).add
    ((Quiet.const _).mul (qpow ((Quiet.const _).mul hx) N))).add (Quiet.const _)

/-- Comb from a gap. -/
public theorem seeds
    {Γ : Ω → Subgroup (GL I Z)} {v : Ω → I → Z} {a b : Ω → ℕ}
    (small : Quiet l k (fun n => (2 : ℤ) ^ (a n + b n)))
    (h : ∀ᶠ n in l, Separated (OrbitBounds.orbit (Γ n) (v n)) (a n) (b n) ∧
      b n * Fintype.card I < a n + b n) :
    Comb l k (fun n => orbitF (Γ n) (v n)) := by
  have : Nonempty (Summand I) := ⟨.empty I⟩
  choose! W hW using fun n => exists_summand_of_separated (Γ := Γ n) (v := v n) (a := a n) (b := b n)
  let d (n) := ((2 : ℤ) ^ (a n + b n)) ^ (W n).s.card
  refine ⟨fun n => seedMatrix (W n) (d n), ?_, ?_⟩
  · have sd : Quiet l k d := by
      refine (qpow small (Fintype.card I)).mono (.of_forall fun n => ?_)
      unfold d
      rw [norm_pow, norm_pow ((2:ℤ) ^ _)]
      exact pow_le_pow_right₀ (by
        rw [norm_pow]; exact one_le_pow₀ (by norm_num [Int.norm_eq_abs]))
        (Finset.card_le_univ _)
    intro i j
    refine (sd.mul (spanCap_small (Fintype.card I) a b small)).mono ?_
    filter_upwards [h] with n hn
    by_cases hj : j ∈ (W n).s
    · rw [seedMatrix, of_apply, ite_eq_left hj, norm_mul, norm_mul]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      rw [Int.norm_natCast, int_norm_eq_natAbs, Nat.cast_le]
      exact (hW n hn.1 hn.2).1.fwd i j
    · rw [seedMatrix, of_apply, ite_eq_right hj, norm_zero]; exact norm_nonneg _
  · filter_upwards [h] with n hn
    obtain ⟨-, mem, har⟩ := hW n hn.1 hn.2
    exact seeds_aux (by unfold d; positivity) mem har

end
end

local notation "J" => (I × I)
local notation "Z" => ℤ_[2]

open Groups
open scoped Kronecker

@[expose] public def board : GL I Z →* GL J Z :=
  glTens.comp ((1 : GL I Z →* GL I Z).prod glDual)

@[expose] public def dot : J → Z :=
  fun ij => (1 : Matrix I I Z) ij.1 ij.2

lemma dualTensorRep_on_identity (g : GL I Z) (i j : I) :
    ((board g).val *ᵥ dot) (i, j) = g⁻¹.val i j := by
  change (((1 : Matrix I I Z) ⊗ₖ g⁻¹.valᵀ) *ᵥ dot) (i, j) = _
  simp [dot, mulVec, dotProduct, Fintype.sum_prod_type, one_apply]

lemma continuous_dualTensorRep : Continuous (board (I := I)) :=
  continuous_glTens.comp (continuous_const.prodMk continuous_glDual)

/-- Table of matrices (read in the field). -/
@[expose] public def grain (Γ : Subgroup (GL I Z)) : Set (J → ℚ_[2]) :=
  range fun g : Γ => fun ij => g.val.val ij.1 ij.2

lemma orbit_dualTensorRep (Γ : Subgroup (GL I Z)) :
    orbitF (Γ.map board) dot = grain Γ := by
  ext v
  constructor
  · rintro ⟨-, ⟨⟨-, g, hg, rfl⟩, rfl⟩, rfl⟩
    exact ⟨⟨_, Γ.inv_mem hg⟩, funext fun _ => (congrArg _ (dualTensorRep_on_identity ..)).symm⟩
  · rintro ⟨g, rfl⟩
    refine ⟨_, ⟨⟨_, g.val⁻¹, Γ.inv_mem g.prop, rfl⟩, rfl⟩, ?_⟩
    funext ⟨i, j⟩
    apply congrArg ((↑) : Z → ℚ_[2])
    exact (dualTensorRep_on_identity ..).trans (by rw [inv_inv])

variable (I) in
public abbrev Ink (r : ℕ) := I × I → ZMod (2 ^ r)

omit [DecidableEq I] in
public lemma card_residueArrays (r : ℕ) :
    Nat.card (Ink I r) = 2 ^ (r * Fintype.card J) := by
  rw [Ink, Nat.card_fun, Nat.card_zmod, pow_mul, Nat.card_eq_fintype_card]

/-- A request on a chosen group of returns. -/
public structure Card (Γ : Subgroup (GL I Z)) where
  r : ℕ
  color : Γ → Ink I r
  stable {g h} : color g = color h → ∀ k, color (k*g) = color (k*h)
  lc : IsLocallyConstant color
  spot : Γ
  P : Matrix J J Z
  q : J → Z

variable {Γ : Subgroup (GL I Z)}

public structure Win (C T : ℕ) (A : Card Γ) : Prop where
  launch (g : Γ) (hg : A.color g = A.color 1) :
    ∃ x : J → ℤ, (∀ j, 2 ^ (C * A.r) * (x j).natAbs ≤ 2 ^ (T * A.r)) ∧
      let h := PadicInt.toZModPow (p := 2) (T * A.r + A.r)
      h ∘ ((Int.cast ∘ x) ᵥ* ((board g).val * A.P)) = h ∘ ((2 ^ (T * A.r) : Z) • A.q)
  receives (g : Γ) (hg : A.color g = A.color A.spot) :
    HasUnitFactorization dot A.P A.q (board g)

def blank (Γ : Subgroup (GL I Z)) (r : ℕ) : Card Γ where
  r := r
  color := fun _ => 0
  stable _ _ := rfl
  lc := IsLocallyConstant.const _
  spot := 1
  P := 0
  q := 0

lemma exists_matrixCode {C M r T : ℕ} (hc : 1 ≤ C) (ht : M + C ≤ T)
    {V : OrbitCodePair J r} (hV : V.IsValid C M (Γ.map board) dot) :
    ∃ A : Card Γ, A.r = r ∧ Win C T A := by
  have mem (g : Γ) : board g ∈ Γ.map board := ⟨g, g.prop, rfl⟩
  obtain ⟨s, hs, target⟩ := hV.target
  let f (g : Γ) : Ink I r := V.f (board g)
  have stable {g h} : f g = f h → ∀ k, f (k*g) = f (k*h) := by
    intro e k
    simpa [f] using hV.code.stable _ (mem g) _ (mem h) e _ (mem k)
  have lc : IsLocallyConstant f := by
    -- Reduction is locally constant; use matrix continuity here.
    -- Cf. OAI.NumberTheory.Transcendence MarkedSystems.TorsorFrame (not importing that closure).
    obtain ⟨n, level⟩ := hV.code.level
    have cg : Continuous (fun g : Γ => g.val) := continuous_subtype_val
    have cb := (continuous_dualTensorRep (I := I)).comp cg
    have val := Units.continuous_val.comp cb
    have c := val.matrix_map (PadicInt.continuous_toZModPow n)
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun g => ?_
    exact (c.continuousAt.eventually (by simp [nhds_discrete]; rfl : ∀ᶠ x in nhds _, x = _)).mono
      fun h e => level _ (mem h) _ (mem g) (Units.ext e)
  refine ⟨⟨r, f, stable, lc, ⟨s, hs⟩, V.P, V.q⟩, rfl, ⟨fun g hg => ?_, fun g hg => ?_⟩⟩
  · have hg : V.f (board g) = V.f 1 := by simpa [f] using show f g = f 1 from hg
    let b := T*r+r-C*r
    have eq : T*r+r = b+C*r := (Nat.sub_add_cancel ((Nat.mul_le_mul_right r
      ((Nat.le_add_left ..).trans ht)).trans (Nat.le_add_right ..))).symm
    have bd := Nat.mul_le_mul_right r ht
    rw [Nat.add_mul] at bd
    have cr : r ≤ C*r := Nat.le_mul_of_pos_left r hc
    obtain ⟨x, hx, e⟩ := hV.smallRow _ (mem g) hg b (T*r) (by omega) (by omega) eq.le
    refine ⟨x, fun j => ?_, e⟩
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2^r by positivity)
    change 2 ^ r * (2 ^ (C*r) * _) ≤ _ * 2 ^ (T*r)
    rw [mul_left_comm, mul_comm (2^r) (2^(T*r)), ← pow_add, eq, pow_add]
    exact (Nat.mul_le_mul_left _ (hx j)).trans_eq (Nat.mul_comm ..)
  · exact hV.unitFactorization _ (mem g) (target ▸ (show V.f (board g) = V.f (board s) from hg))

variable (I) in
@[expose] public def horizon (C : ℕ) : ℕ :=
  2 * (C * Fintype.card (I × I) + C) + C

/-- To comb the table of matrices, it suffices to rule out
a win (on an ultrafilter) for cards at any sufficiently
large paces r. Parameter settings: take C large enough,
then band length T*r+r with T past the horizon. -/
public theorem byCards {Γ : ℕ → Subgroup (GL I Z)}
    {k : ℕ → ℝ} (hk : Tendsto k atTop atTop)
    {base : ℕ → ℝ} (small : Quiet atTop k base)
    {C T : ℕ} (hc : 1 ≤ C) (ht : horizon I C ≤ T)
    (block : ∀ (u : Ultrafilter ℕ), (u : Filter ℕ) ≤ atTop →
      ∀ A : ∀ n, Card (Γ n),
        (∀ n, 1 ≤ (A n).r) → (∀ n, base n ≤ (2 : ℝ) ^ (A n).r) →
        (∀ᶠ n in u, Win C T (A n)) → False) :
    Comb atTop k (fun n => grain (Γ n)) := by
  have : Grows atTop k := ⟨hk⟩
  let a := C * Fintype.card J
  choose b hb lo using fun n => exists_nat_pow_near (le_max_right (base n) 1)
    (show (1:ℝ) < 2 by norm_num)
  let r n := b n + 1
  have q : Quiet atTop k (fun n => (2:ℤ) ^ r n) := by
    refine ((small.max (Quiet.const 1)).mul (Quiet.const 2)).mono (.of_forall fun n => ?_)
    rw [norm_pow, show ‖(2:ℤ)‖ = 2 by norm_num [Int.norm_eq_abs], pow_succ]
    exact (mul_le_mul_of_nonneg_right (hb n) (by norm_num)).trans (le_abs_self _)
  simp_rw [← orbit_dualTensorRep]
  apply seeds (a := fun n => a * r n) (b := fun n => C * r n)
  · simpa only [← pow_mul, mul_comm _ (a+C), add_mul] using qpow q (a+C)
  refine Eventually.and ?_ (.of_forall fun n => ?_)
  · apply mem_iff_ultrafilter.mpr
    intro u hu
    let clear n := Separated (OrbitBounds.orbit ((Γ n).map board) dot) (a*r n) (C*r n)
    by_contra bad
    have offer (n) : ∃ A : Card (Γ n), r n ≤ A.r ∧ (¬ clear n → Win C T A) := by
      by_cases e : clear n
      · exact ⟨blank _ (r n), le_rfl, fun h => (h e).elim⟩
      obtain ⟨R, ge, V, good⟩ := exists_orbitCodePair_of_not_separated (show 1 ≤ r n by simp [r]) (by omega : 0 < a+C) e
      obtain ⟨A, e, w⟩ := exists_matrixCode hc ht good
      exact ⟨A, ge.trans_eq e.symm, fun _ => w⟩
    choose A ge win using offer
    have ev : ∀ᶠ n in u, ¬ clear n := Ultrafilter.compl_mem_iff_notMem.mpr bad
    refine block u hu A (fun n => (ge n).trans' (by simp [r])) (fun n => ?_) (ev.mono win)
    exact (le_max_left _ 1).trans ((lo n).le.trans (pow_le_pow_right₀ (by norm_num) (ge n)))
  · have pos : 0 < C * r n := Nat.mul_pos hc (by simp [r])
    rw [mul_right_comm]
    exact Nat.lt_add_of_pos_right pos

end OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.InsertionMatch
