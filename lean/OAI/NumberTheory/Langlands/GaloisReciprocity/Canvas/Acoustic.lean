module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas.Song
public import OAI.NumberTheory.Langlands.TimeGroup.LogTail
public import OAI.NumberTheory.Langlands.LieQuotient.Quotient
import OAI.NumberTheory.Langlands.QuotientSeparation
import OAI.NumberTheory.Langlands.LieAlg.LieExp
import OAI.NumberTheory.Langlands.LieInstance

/-!
# Basic stage hearing a Song with Lipschitz control

Elementary power amplification suffices for the estimates.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas

open Real
variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]

open TimeGroup Filter _root_.Topology

def near (q : LieQuotient K) (r : ℝ) (z z' : TimeGroup K) : Prop :=
  TimeGroup.map q.proj (z⁻¹*z') ∈ expBox r

omit [GalCompact K] in
lemma near.time {q : LieQuotient K} {r : ℝ} {z z'} (h : near q r z z') :
    |z'.1.toAdd - z.1.toAdd| ≤ r := by
  rw [sub_eq_neg_add]
  exact h.1

variable (S : Song K) (q : LieQuotient K)

/-- Basic stage q0 carries mask, phase character, and all ray coordinates.
Lipschitz in its exponential boxes. -/
structure Heard : Prop where
  mask : q.kernel ≤ S.H
  phase (x : S.H) : x.val ∈ q.kernel → S.M.c x = 1
  coord (C : Score S) {x y} : q.proj x = q.proj y → C.V.v x = C.V.v y
  lipschitz (C : Score S) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ B : ℝ, 0 ≤ B ∧
      ∀ r : ℝ, 0 < r → r ≤ δ → ∀ {z z' : TimeGroup K}, near q r z z' →
        ‖C.V.v z'.2 - C.V.v z.2‖ ≤ B*r ∧
        ∀ g, g⁻¹*z.2 ∈ S.H → g⁻¹*z'.2 ∈ S.H → ∀ i,
          ‖S.phase g z'.2 ^ S.freq i - S.phase g z.2 ^ S.freq i‖ ≤ B*r

private lemma amplify {R : Type} [NormedRing R] [NormedSpace ℝ R] (x : R)
    (n : ℕ) (h : ∀ i ≤ n, ‖x^i - 1‖ ≤ 1/2) : n*‖x-1‖ ≤ 1 := by
  have e : n • (x-1) = (x^n-1) - ∑ i ∈ Finset.range n, (x^i-1)*(x-1) := by
    clear h
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, pow_succ, succ_nsmul, ih]
      noncomm_ring
  have : (n : ℝ)*‖x-1‖ ≤ 1/2 + n*(1/2*‖x-1‖) := by
    have f : ‖n • (x-1)‖ = n*‖x-1‖ := by
      rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]; simp
    rw [← f, e]
    refine (norm_sub_le ..).trans (add_le_add (h _ le_rfl) ?_)
    refine (norm_sum_le_of_le _ (n := fun _ => 1/2 * ‖x-1‖) (fun i hi => ?_)).trans ?_
    · exact (norm_mul_le ..).trans (mul_le_mul_of_nonneg_right (h _
        (Finset.mem_range.mp hi).le) (norm_nonneg _))
    · simp
  linarith

private lemma sharpen {R : Type} [NormedRing R] [NormedSpace ℝ R]
    {r δ : ℝ} (hr : 0 ≤ r) (hd : 0 < δ) (hle : r ≤ δ/2) (x : R)
    (h : ∀ n : ℕ, (n : ℝ)*r ≤ δ → ‖x^n-1‖ ≤ 1/2) :
    ‖x-1‖ ≤ 2/δ * r := by
  by_contra! hf
  have hp : 0 < ‖x-1‖ := (by positivity : 0 ≤ 2/δ*r).trans_lt hf
  let n := ⌊1/‖x-1‖⌋₊+1
  have hnr : (n : ℝ)*r ≤ δ := by
    have : (n : ℝ) ≤ 1/‖x-1‖ + 1 := by
      dsimp [n]; push_cast
      gcongr
      exact Nat.floor_le (by positivity)
    refine (mul_le_mul_of_nonneg_right this hr).trans ?_
    rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
    rw [div_mul_eq_mul_div, div_lt_iff₀ hd] at hf
    have : r/‖x-1‖ ≤ δ/2 := by
      rw [div_le_iff₀ hp]; linarith
    linarith
  have := amplify x n (fun i hi => h i ((mul_le_mul_of_nonneg_right
    (by exact_mod_cast hi : (i : ℝ) ≤ n) hr).trans hnr))
  apply (div_lt_iff₀ hp |>.mp (_ : 1/‖x-1‖ < (n : ℝ))).not_ge this
  simpa [n] using Nat.lt_floor_add_one (1/‖x-1‖)

open scoped Matrix.Norms.Operator

private def Mild (g : K) : Prop :=
  ‖S.τ.ρ g - 1‖ ≤ 1/2 ∧
  ∃ h : g ∈ S.H, ‖S.M.c ⟨g, h⟩ - 1‖ ≤ 1/2 ∧
    ∀ i, ‖S.M.c ⟨g, h⟩ ^ S.freq i - 1‖ ≤ 1/2

private lemma mild : ∀ᶠ g in 𝓝 (1 : K), Mild S g := by
  apply Eventually.and
  · have h : Continuous (fun g => ‖S.τ.ρ g - 1‖) :=
      (S.τ.continuous_ρ.sub continuous_const).norm
    exact (h.tendsto 1).eventually (ge_mem_nhds (by simp))
  · have ho : IsOpenMap (Subtype.val : S.H → K) :=
      (galMask K S.M.S).isOpen'.isOpenMap_subtype_val
    have h : ∀ᶠ x : S.H in 𝓝 1, ‖S.M.c x - 1‖ ≤ 1/2 ∧
        ∀ i, ‖S.M.c x ^ S.freq i - 1‖ ≤ 1/2 := by
      apply Eventually.and
      · exact ((S.M.c.continuous.sub continuous_const).norm.tendsto 1).eventually
          (ge_mem_nhds (by simp))
      · rw [eventually_all]
        intro i
        have hc : Continuous (fun x => S.M.c x ^ S.freq i) :=
          S.M.c.continuous.zpow₀ _ (fun x => Or.inl (norm_ne_zero_iff.mp
            (by change ‖S.M.c x‖ ≠ 0; rw [S.M.norm]; exact one_ne_zero)))
        exact ((hc.sub continuous_const).norm.tendsto 1).eventually
            (ge_mem_nhds (by simp))
    refine mem_of_superset (ho.image_mem_nhds h) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.2, hx⟩

private def MildAt (δ : ℝ) : Prop :=
  ∀ X : LieAlg q.G, ‖X‖ ≤ δ → ∀ g : K, q.proj g = LieAlg.exp X → Mild S g

private lemma mild_basis : ∃ q : LieQuotient K, ∃ δ : ℝ, 0 < δ ∧ MildAt S q δ := by
  obtain ⟨q, V, ho, hv, h⟩ := LieQuotient.basis (mild S)
  rw [map_one] at hv
  obtain ⟨δ, hd, hδ⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (LieAlg.tendsto_exp_zero (ho.mem_nhds hv))
  refine ⟨q, δ, hd, fun X hX g hg => h ?_⟩
  show q.proj g ∈ V
  rw [hg]; exact hδ (by simpa using hX)

variable {S q}

private lemma sharp {δ : ℝ} (hd : 0 < δ) (hq : MildAt S q δ)
    {r : ℝ} (hle : r ≤ δ/2) {X : LieAlg q.G} (hX : ‖X‖ ≤ r)
    {g : K} (hg : q.proj g = LieAlg.exp X) :
    ‖S.τ.ρ g - 1‖ ≤ 2/δ*r ∧
    ∃ h : g ∈ S.H, ‖S.M.c ⟨g, h⟩ - 1‖ ≤ 2/δ*r ∧
      ∀ i, ‖S.M.c ⟨g, h⟩ ^ S.freq i - 1‖ ≤ 2/δ*r := by
  have hr := (norm_nonneg _).trans hX
  obtain ⟨hm, -⟩ := (hq X (by linarith) g hg).2
  let y : S.H := ⟨g, hm⟩
  have hn (n : ℕ) (hn : (n : ℝ)*r ≤ δ) : Mild S (g^n) := by
    refine hq (n • X) ?_ _ (by rw [map_pow, hg, LieAlg.exp_nsmul])
    refine le_trans ?_ hn
    rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul]
    simpa using mul_le_mul_of_nonneg_left hX (Nat.cast_nonneg' n)
  refine ⟨sharpen hr hd hle _ (fun n h => ?_), hm,
    sharpen hr hd hle _ (fun n h => ?_), fun i => sharpen hr hd hle _ (fun n h => ?_)⟩
  · rw [← map_pow]; exact (hn n h).1
  · rw [← map_pow]; obtain ⟨_, _, h', -⟩ := hn n h; exact h'
  · rw [← zpow_natCast, ← zpow_mul, mul_comm (S.freq i), zpow_mul, zpow_natCast,
      ← map_pow]
    obtain ⟨_, _, _, h'⟩ := hn n h
    exact h' _

private lemma ker {δ : ℝ} (hd : 0 < δ) (hq : MildAt S q δ)
    {g : K} (hg : g ∈ q.kernel) :
    S.τ.ρ g = 1 ∧ ∃ h : g ∈ S.H, S.M.c ⟨g, h⟩ = 1 := by
  obtain ⟨h, hg, h', -⟩ := sharp hd hq (r := 0) (by positivity)
    (X := 0) (by simp) (g := g) (by rwa [LieAlg.exp_zero, q.proj_eq_one])
  simp [sub_eq_zero] at h h'
  exact ⟨h, _, h'⟩

lemma heard (S : Song K) : ∃ q : LieQuotient K, Heard S q := by
  obtain ⟨q, δ, hd, hq⟩ := mild_basis S
  refine ⟨q, fun g hg => ?_, fun x hx => ?_, fun C x y h => ?_, fun C => ?_⟩
  · obtain ⟨_, h, -⟩ := ker hd hq hg; exact h
  · obtain ⟨_, _, h⟩ := ker hd hq hx; exact h
  · have he := (ker hd hq ((q.proj_eq ..).mp h)).1
    have : S.τ.ρ x = S.τ.ρ y :=
      calc _ = S.τ.ρ (x/y) * S.τ.ρ y := by rw [← map_mul, div_mul_cancel]
           _ = _ := by rw [he, one_mul]
    unfold Outline.v
    rw [this]
  · obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn S.τ.continuous_ρ.continuousOn
    have hD0 : 0 ≤ D := (norm_nonneg _).trans (hD 1 trivial)
    let f := C.V.f.toContinuousLinearMap
    obtain ⟨m, hm, hf⟩ := f.bound
    refine ⟨δ/2, by positivity, (m*D+1)*(2/δ), by positivity, fun r hr he z z' h => ?_⟩
    obtain ⟨_, X, hX, hg⟩ := h
    obtain ⟨hρ, hy, -, hp⟩ := sharp hd hq he hX (g := z.2⁻¹*z'.2) hg.symm
    rw [mul_assoc (m*D+1)]
    constructor
    · unfold Outline.v
      rw [← map_sub]
      refine (hf _).trans ?_
      calc
        _ = m * ‖S.τ.ρ z.2 * (S.τ.ρ (z.2⁻¹*z'.2)-1)‖ := by
            rw [mul_sub, mul_one, ← map_mul, mul_inv_cancel_left]
        _ ≤ m * (D * (2/δ*r)) := by
          apply mul_le_mul_of_nonneg_left _ hm.le
          refine (norm_mul_le ..).trans ?_
          exact mul_le_mul (hD _ trivial) hρ (norm_nonneg _) hD0
        _ ≤ _ := by rw [← mul_assoc m]; gcongr; linarith
    · intro g h1 h2 i
      let y : S.H := ⟨_, hy⟩
      have eq : S.phase g z'.2 = S.phase g z.2 * S.M.c y := by
        unfold Song.phase
        rw [← map_mul]
        congr 1
        apply Subtype.ext
        rw [Subgroup.coe_mul, S.path_val h1, S.path_val h2]
        simp [y, mul_assoc]
      rw [eq, mul_zpow, ← mul_sub_one, norm_mul, S.norm_power, one_mul]
      refine (hp i).trans ?_
      exact le_mul_of_one_le_left (by positivity) (by nlinarith)
end OAI.NumberTheory.Langlands.GaloisReciprocity.Canvas
