module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward.PacketOrbit
public import OAI.NumberTheory.Langlands.SatakeEq.HasWindows.Windows

import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Liouville.System
import OAI.NumberTheory.Langlands.FRep.Continuous

/-! Finite packet orbit from first-trace equations. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward

open SatakeEq Module

variable {G : Type*} [Group G] {n : ℕ}
    {R : FRep ℂ (Fin n → G)} {h : Times n → R} {J : Type}

open scoped FourierTransform
open Liouville

local notation "E" => EuclideanSpace ℝ (Fin n)

private def times (x : E) : Times n := fun i ↦ .ofAdd (x i)

private lemma continuous_times : Continuous (times (n := n)) :=
  continuous_pi fun i ↦ continuous_ofAdd.comp (by fun_prop)

private lemma times_add (x y : E) : times (x+y) = times x * times y := rfl

private lemma onto : Function.Surjective (times (n := n)) :=
  fun t ↦ ⟨WithLp.toLp 2 (fun i ↦ (t i).toAdd), rfl⟩

private def coord (b : Basis J ℂ R) (h : Times n → R) (j : J) (x : E) :=
  b.coord j (h (times x))

private lemma coord_diff (b : Basis J ℂ R) (h : Times n → R) (j : J) (s : E) (d : ℕ) :
    coord b (((act R (tIncl (times s)) - 1)^d) h) j =
      (diff s)^[d] (coord b h j) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ', End.mul_apply, Function.iterate_succ_apply', ← ih]
    ext x
    simp [coord, act_time, diff, times_add]

@[expose] def PacketGrowth (R : FRep ℂ (Fin n → G)) (h : Times n → R) (d : ℕ) : Prop :=
  ∀ ℓ : Dual ℂ R, ∃ C : ℝ, 0 ≤ C ∧
    ∀ t, ‖ℓ (h t)‖ ≤ C * (1 + ∑ i, |(t i).toAdd|) ^ d

private lemma coord_growth (b : Basis J ℂ R) (reg : Regular R h)
    {d : ℕ} (hg : PacketGrowth R h d) (j : J) :
    Growth (coord b h j) d := by
  obtain ⟨C,hC,hb⟩ := hg (b.coord j)
  refine ⟨(reg (b.coord j)).comp continuous_times, C * (1+n)^d, by positivity,
    fun x ↦ (hb (times x)).trans ?_⟩
  rw [mul_assoc, ← mul_pow]
  gcongr
  calc
    _ ≤ 1 + ∑ _i : Fin n, ‖x‖ :=
      add_le_add le_rfl (Finset.sum_le_sum fun i _ ↦ PiLp.norm_apply_le x i)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      nlinarith [norm_nonneg x]

private lemma coord_vanish (b : Basis J ℂ R) (d : ℕ)
    (hvan : ∀ j, ∀ s : E, (diff s)^[d] (coord b h j) = 0)
    (t : Times n) : ((act R (tIncl t) - 1)^d) h = 0 := by
  obtain ⟨s,rfl⟩ := onto t
  funext u
  obtain ⟨x,rfl⟩ := onto u
  apply b.repr.injective
  simp only [Pi.zero_apply, map_zero]
  ext j
  exact congr_fun ((coord_diff b h j s d).trans (hvan j s)) x

private def shifts (s : Multiplicative ℝ) : Option (Fin n) → E
  | none => 0
  | some i => PiLp.single 2 i s.toAdd

private lemma times_shifts (s : Multiplicative ℝ) (i : Fin n) :
    times (shifts s (some i)) = Pi.mulSingle i s := by
  ext j
  by_cases h : j = i <;> simp [times, shifts, h]

private def waves (ξ : E) : Multiplicative ℝ →ₜ* (Fin n → Circle) where
  toFun s i := 𝐞 (s.toAdd * ξ i)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp [add_mul, AddChar.map_add_eq_mul]
  continuous_toFun := continuous_pi fun _ ↦
    Real.continuous_fourierChar.comp (continuous_toAdd.mul continuous_const)

private lemma wave_eq (ξ : E) (s : Multiplicative ℝ) (i : Fin n) :
    𝐞 (inner ℝ ξ (shifts s (some i))) = waves ξ s i := by
  suffices inner ℝ ξ (shifts s (some i)) = s.toAdd * ξ i from congrArg 𝐞 this
  simpa [shifts, EuclideanSpace.single] using EuclideanSpace.inner_single_right i s.toAdd ξ

private lemma waves_ne (ξ : E) (hξ : ξ ≠ 0) :
    ∃ s, ∑ i, (waves ξ s i : ℂ) ≠ n := by
  obtain ⟨i,hi⟩ : ∃ i, ξ i ≠ 0 := by
    by_contra! h
    exact hξ (by ext; apply h)
  let s := Multiplicative.ofAdd ((1/2 : ℝ) / ξ i)
  have hs : (waves ξ s i : ℂ) = -1 := by
    change (𝐞 ((1/2 : ℝ) / ξ i * ξ i) : ℂ) = -1
    rw [div_mul_cancel₀ _ hi, Real.fourierChar_apply,
      show 2 * Real.pi * (1/2) = Real.pi by ring, Complex.exp_pi_mul_I]
  have hlt : (∑ i, (waves ξ s i : ℂ)).re < (n : ℂ).re := by
    rw [Complex.re_sum]
    calc
      _ < ∑ _ : Fin n, (1 : ℝ) :=
        Finset.sum_lt_sum (fun j _ ↦ (Complex.re_le_norm _).trans (by simp))
          ⟨i, Finset.mem_univ _, by rw [hs]; norm_num⟩
      _ = _ := by simp
  exact ⟨s, ne_of_apply_ne _ hlt.ne⟩

variable [Fintype J] [DecidableEq J]

private def mats (b : Basis J ℂ R) (c : G → ℂ) (k : G) : Option (Fin n) → Matrix J J ℂ
  | none => (-c k) • 1
  | some i => LinearMap.toMatrix b b (R.ρ (Pi.mulSingle i k))

private lemma solves (b : Basis J ℂ R) (c : G → ℂ) (z : Multiplicative ℝ × G)
    (hz : ∑ i, act R (Pi.mulSingle i z) h = c z.2 • h) :
    Solves (coord b h) (shifts z.1) (mats b c z.2) := by
  intro x j
  let ℓ := b.coord j
  have pos (i : Fin n) :
      ∑ l, mats b c z.2 (some i) j l * coord b h l (x + shifts z.1 (some i)) =
        ℓ (act R (Pi.mulSingle i z) h (times x)) := by
    rw [act_apply, kPart_mulSingle, tPart_mulSingle, ← times_shifts, ← times_add]
    exact congr_fun (LinearMap.toMatrix_mulVec_repr b b (R.ρ (Pi.mulSingle i z.2))
      (h (times (x + shifts z.1 (some i))))) j
  rw [Fintype.sum_option]
  simp_rw [pos]
  rw [← map_sum, ← Finset.sum_apply, hz, Pi.smul_apply, map_smul]
  simp [mats, shifts, coord, Matrix.one_apply, ℓ]

private def symb (b : Basis J ℂ R) (c : G → ℂ) (p : (Fin n → Circle) × G) :=
  (-c p.2) • (1 : Matrix J J ℂ) + ∑ i, (p.1 i : ℂ) • mats b c p.2 (some i)

private lemma symbol_eq (b : Basis J ℂ R) (c : G → ℂ) (z : Multiplicative ℝ × G) (ξ : E) :
    symbol (shifts z.1) (mats b c z.2) ξ = symb b c (waves ξ z.1, z.2) := by
  rw [symbol, Fintype.sum_option]
  simp only [wave_eq]
  simp [symb, mats, shifts]

private lemma symb_ne (b : Basis J ℂ R) (c : G → ℂ) (hn : c 1 = n)
    (ξ : E) (hξ : ξ ≠ 0) :
    ∃ s, (symb b c (waves ξ s, 1)).det ≠ 0 := by
  obtain ⟨s,hs⟩ := waves_ne ξ hξ
  refine ⟨s, ?_⟩
  have one (i : Fin n) : mats b c 1 (some i) = 1 := by simp [mats]
  simp only [symb, hn, one, ← Finset.sum_smul, ← add_smul, Matrix.det_smul, Matrix.det_one,
    mul_one]
  exact pow_ne_zero _ (by rwa [add_comm, ← sub_eq_add_neg, sub_ne_zero])

variable [TopologicalSpace G]

private lemma continuous_symb (hr : R.IsContinuous) (b : Basis J ℂ R) {c : G → ℂ}
    (hc : Continuous c) : Continuous (symb b c) := by
  refine ((hc.comp continuous_snd).neg.smul continuous_const).add
    (continuous_finsetSum _ fun i _ ↦ ?_)
  have hcoe : Continuous (fun z : Circle ↦ (z : ℂ)) := by fun_prop
  exact (hcoe.comp ((continuous_apply i).comp continuous_fst)).smul
    ((hr.matrix b).comp ((continuous_mulSingle i).comp continuous_snd))

variable [IsTopologicalGroup G] [CompactSpace G]

/-- Window density excludes every nonzero frequency. -/
private lemma separates (hr : R.IsContinuous) (b : Basis J ℂ R) (c : G → ℂ)
    (hc : Continuous c) (hn : c 1 = n) {S : Set (Multiplicative ℝ × G)}
    (hs : HasWindows S)
    (eq : ∀ z ∈ S, ∑ i, act R (Pi.mulSingle i z) h = c z.2 • h) :
    Separates (Option (Fin n)) (coord b h) := by
  intro ξ hξ
  obtain ⟨s,hne⟩ := symb_ne b c hn ξ hξ
  let p := (waves ξ).prodMap (ContinuousMonoidHom.id G)
  have hmem := hs.dense_in_image p _ isCompact_univ (Set.subset_univ _)
    (Set.mem_range_self (s, 1))
  have ho : IsOpen {u | (symb b c u).det ≠ 0} :=
    (isClosed_eq (continuous_symb hr b hc).matrix_det continuous_const).isOpen_compl
  obtain ⟨_,hu,z,hz,rfl⟩ := mem_closure_iff.mp hmem _ ho hne
  refine ⟨_,_, solves b c z (eq z hz), ?_⟩
  rw [symbol_eq]
  exact hu

theorem Regular.finiteOrbit_first (hr : R.IsContinuous) (reg : Regular R h)
    {d : ℕ} (hg : PacketGrowth R h d)
    (c : G → ℂ) (hc : Continuous c) (hn : c 1 = n)
    {S : Set (Multiplicative ℝ × G)} (hs : HasWindows S)
    (eq : ∀ z ∈ S, ∑ i, act R (Pi.mulSingle i z) h = c z.2 • h) :
    FiniteOrbit (act R) h Set.univ := by
  let b := finBasis ℂ R
  have sep := separates hr b c hc hn hs eq
  exact reg.finiteOrbit_of_diff hr (d+1)
    (coord_vanish b _ (sep.vanish (coord_growth b reg hg)))

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Forward
