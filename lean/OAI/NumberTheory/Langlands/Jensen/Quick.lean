module

public import OAI.NumberTheory.Langlands.Jensen.DebtBasic
import OAI.NumberTheory.Langlands.BLine.LineBasic

/-! # A global control condition for debt -/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Jensen

open Filter Topology BLine
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

variable {J : Type*}

/-- Oscillation profile controlled globally, small on cofinite branches. -/
structure Quick (F : Filter J) (U : Set (BLine K)) (r : J → K → K → ℝ) : Prop where
  bound : ∃ M, ∀ᶠ j in F, ∀ z, pt z ∈ U → ∀ y, pt y ∈ U → r j y z ≤ M
  equi (z) : pt z ∈ U → ∀ ε : ℝ, 0 < ε → ∀ᶠ d in buds z, ∀ᶠ j in F,
    ∀ᶠ y in d.fronds, pt y ∈ U → r j y z ≤ ε

variable {F : Filter J} {U : Set (BLine K)} {r s : J → K → K → ℝ}

theorem Quick.spry {X : J → Type*} [∀ j, Dist (X j)] {x : ∀ j, K → X j}
    (h : Quick F U (fun j z y => dist (x j z) (x j y))) (ho : IsOpen U) :
    Spry F U x where
  bound _ hp := ⟨_,ho.mem_nhds hp,h.bound⟩
  equi z hz ε hε := by
    have k : ∀ᶠ y in 𝓝 z, pt y ∈ U := continuous_pt.continuousAt (ho.mem_nhds hz)
    exact ((h.equi z hz ε hε).and (buds_fronds k)).mono fun _ ⟨e,m⟩ =>
      e.mono fun _ k => (k.and m).mono fun _ ⟨k,m⟩ => k m

theorem Quick.mono (h : Quick F U r)
    (k : ∀ᶠ j in F, ∀ z, pt z ∈ U → ∀ y, pt y ∈ U → s j y z ≤ r j y z) :
    Quick F U s where
  bound :=
    let ⟨M,h⟩ := h.bound
    ⟨M,(k.and h).mono fun _ ⟨k,h⟩ _ hz _ hy => (k _ hz _ hy).trans (h _ hz _ hy)⟩
  equi z hz ε hε := (h.equi z hz ε hε).mono fun _ e =>
    (k.and e).mono fun _ ⟨k,e⟩ => e.mono fun _ h hy => (k _ hz _ hy).trans (h hy)

theorem Quick.comp (h : Quick F U r) {I : Type*} {F' : Filter I} {j} (hj : Tendsto j F' F) :
    Quick F' U (fun i => r (j i)) where
  bound := let ⟨M,h⟩ := h.bound; ⟨M,hj.eventually h⟩
  equi z hz ε hε := (h.equi z hz ε hε).mono fun _ e => hj.eventually e

theorem Quick.of_sq (h : Quick F U (fun j y z => (r j y z)^2)) : Quick F U r where
  bound :=
    let ⟨M,h⟩ := h.bound
    ⟨M+1, h.mono fun _ h _ hz _ hy => by nlinarith [h _ hz _ hy]⟩
  equi z hz ε hε := (h.equi z hz (ε^2) (by positivity)).mono fun _ e =>
    e.mono fun _ e => e.mono fun _ h hy => le_of_sq_le_sq (h hy) hε.le

theorem Quick.mul (h : Quick F U r) {w : J → ℝ}
    (hn : ∀ᶠ j in F, 0 ≤ w j) (hb : ∃ M, ∀ᶠ j in F, w j ≤ M) :
    Quick F U (fun j y z => w j * r j y z) := by
  obtain ⟨M,hM⟩ := hb
  constructor
  · obtain ⟨N,hN⟩ := h.bound
    refine ⟨M*|N|, ?_⟩
    filter_upwards [hn,hM,hN] with j a b c z hz y hy
    exact mul_le_mul_of_nonneg_left ((c z hz y hy).trans (le_abs_self _)) a |>.trans
      (mul_le_mul_of_nonneg_right b (abs_nonneg _))
  intro z hz ε hε
  have hm : 0 < |M|+1 := by positivity
  filter_upwards [h.equi z hz (ε/(|M|+1)) (by positivity)] with d e
  filter_upwards [e,hn,hM] with j k a b
  filter_upwards [k] with y ky hy
  calc w j * _ ≤ w j * (ε/(|M|+1)) := mul_le_mul_of_nonneg_left (ky hy) a
       _ ≤ (|M|+1) * (ε/(|M|+1)) := by
         gcongr
         exact b.trans ((le_abs_self M).trans (by linarith))
       _ = ε := mul_div_cancel₀ _ hm.ne'

theorem Quick.mul_lim (h : Quick F U r) {w : J → ℝ}
    (hn : ∀ᶠ j in F, 0 ≤ w j) {c} (ht : Tendsto w F (𝓝 c)) :
    Quick F U (fun j y z => w j * r j y z) :=
  h.mul hn ⟨c+1, ht (ge_mem_nhds (by linarith))⟩

end OAI.NumberTheory.Langlands.Jensen
