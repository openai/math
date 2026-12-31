module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Run.Dawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Engine

/-!
The sharp coefficient test. Dawn uses radial dilations; Noon adds fee dilations.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open Crystal UFrame
namespace Run

def scale (i : ℕ) : ℝ := i + 1

lemma scale_pos (i) : 0 < scale i := by unfold scale; positivity

lemma scale_tends : Tendsto scale UFrame.omega.f atTop :=
  (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).mono_left omega_le_atTop

def early : Run (ℕ × ℕ) where
  year := UFrame.omega.prod UFrame.omega
  depth p := scale p.1
  width p := scale p.1
  choice := Prod.snd
  depth_pos _ := scale_pos _
  width_pos _ := scale_pos _

lemma dawn_early : early.Dawn where
  aligned := rfl
  depth := fun S h => (eventually_prod _).mpr
    ((show ∀ᶠ i in omega.f, scale i ∈ S from scale_tends h).mono fun _ hi => .of_forall fun _ => hi)
  choice := fun _ h => (eventually_prod _).mpr (.of_forall fun _ => omega_le_atTop h)
  next := by
    intro P h
    change ∀ᶠ i in UFrame.omega.f, ∀ᶠ n in UFrame.omega.f, P (i,n) at h
    obtain ⟨i, hi⟩ := h.exists
    obtain ⟨n, hn⟩ := hi.exists
    refine ⟨(i,n), hn, fun m => ?_⟩
    obtain ⟨l, hl, le⟩ := (hi.and ((eventually_ge_atTop m).filter_mono omega_le_atTop)).exists
    exact ⟨(i,l), hl, rfl, rfl, le⟩

variable {J : Type}

def noon (R : Run J) : Run (ℕ × J) where
  year := omega.prod R.year
  choice p := R.choice p.2
  depth p := R.depth p.2
  width p := R.width p.2 * scale p.1
  depth_pos _ := R.depth_pos _
  width_pos _ := mul_pos (R.width_pos _) (scale_pos _)

instance (R : Run J) : R.noon.year.CI := inferInstanceAs (omega.prod R.year).CI

variable {R : Run J}

lemma trail_noon (t : R.Trail) : R.noon.Trail where
  depth := fun _ h => (eventually_prod _).mpr (.of_forall fun _ => t.depth h)
  next := by
    intro P h
    change ∀ᶠ i in omega.f, ∀ᶠ j in R.year.f, P (i,j) at h
    obtain ⟨i, hi⟩ := h.exists
    obtain ⟨j, hj, nj⟩ := t.next hi
    refine ⟨(i,j), hj, fun n => ?_⟩
    obtain ⟨l, hl, e, e', le⟩ := nj n
    exact ⟨(i,l), hl, e, congrArg (· * scale i) e', le⟩

lemma par_noon (R : Run J) (d i j) :
    R.noon.par d (i,j) = R.par d j * scale i ^ (d+1) := by
  simp only [par, noon]
  rw [mul_div_right_comm, mul_pow, pow_succ]
  ring

private lemma cascade {f : ℕ × J → ℝ} {g : ℕ → ℝ} {r : ℝ}
    (h : ∀ i, Tendsto (fun j => f (i,j)) R.year.f (𝓝 (g i)))
    (t : Tendsto g omega.f (𝓝 r)) :
    Tendsto f R.noon.year.f (𝓝 r) := by
  intro S hS
  obtain ⟨s, sub, op, hr⟩ := mem_nhds_iff.mp hS
  apply (eventually_prod _).mpr
  filter_upwards [t.eventually (op.eventually_mem hr)] with i hi
  exact h i (mem_of_superset (op.mem_nhds hi) sub)

universe u
variable
  {I : Type u} {U : UFrame I} {v : Viewport U}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [Serre.Available.{u}]
  {ι F : Type} [Fintype ι] [Zero F] [Preorder F]
  {K : Set (ι → ℝ)} {δ : F → ℝ} {X : ℕ → Aerial C}
  {D : ∀ n, Chart ι F ((X n).Pic v)} {c mag base : ℝ}

omit [Preorder F] in
private lemma noon_cost (z : ι → ℝ) (b : ℝ) (i j) :
    R.noon.yieldCost D z b (i,j) =
      R.yieldCost D z (scale i * b) j / scale i ^ (Fintype.card ι + 1) := by
  rw [yieldCost, yieldCost, par_noon, div_div]
  simp only [noon, mul_assoc]
  rfl

omit [Preorder F] in
lemma noon_limit {G}
    (h : (R.book v X (Fintype.card ι)).Binds (wing K) (R.pages v X D) G)
    {z : ι → ℝ} (hz : z ∈ wing K) {r : ℝ}
    (t : Tendsto (fun b => gap (G 0 z b) ⊥ / simplexCall z b) atTop (𝓝 r))
    {b : ℝ} (hb : 0 < b) :
    Tendsto (R.noon.yieldCost D z b) R.noon.year.f (𝓝 (r * simplexCall z b)) := by
  refine cascade (g := fun i => gap (G 0 z (scale i * b)) ⊥ / scale i ^ (Fintype.card ι + 1))
    (fun i => ?_) ?_
  · simp_rw [noon_cost]
    exact (yield_limit h hz _).div_const _
  refine ((t.comp (scale_tends.atTop_mul_const hb)).mul_const (simplexCall z b)).congr'
    (.of_forall fun i => ?_)
  rw [Function.comp_apply, call_dilate z b (scale_pos i), ← div_div,
    div_mul_cancel₀ _ (call_pos hz.2 hb).ne']

variable [TangentAPI.{u}] (k : GoodCone K) (dp : ∀ s, 0 ≤ δ s)
  (q : Rises v K δ X D c mag base)
  {claim : ℝ} (hc : 0 ≤ claim) (cal : Calibrated v K δ X D claim)
include k dp q hc cal

private lemma at_noon (trail : R.Trail) {G}
    (h : (R.book v X (Fintype.card ι)).Binds (wing K) (R.pages v X D) G)
    {r : ℝ}
    (t : ∀ z ∈ K, Tendsto (fun b => gap (G 0 z b) ⊥ / simplexCall z b) atTop (𝓝 r))
    {z} (hz : z ∈ K) : r ≤ claim := by
  rcases le_or_gt r 0 with hr|hr
  · exact hr.trans hc
  have next := trail_noon trail
  obtain ⟨H, f, tidy, -, p⟩ := harvest k dp q next
  have e := TangentAPI.engine k tidy p dp
  have clear : ClearChart K δ H r := by
    refine e.exactChart hr.le ?_
    intro y hy b
    rcases le_or_gt b 0 with hb|hb
    · rw [(tidy.outline _).toDeclines.free (k.toWing hy) hb, gap_self, call_free y hb, mul_zero]
    exact tendsto_nhds_unique (yield_limit f (k.toWing hy) _)
      (noon_limit h (k.toWing hy) (t y hy) hb)
  exact cal ⟨z, hz⟩ R.noon H r clear f

lemma sharp (n) : SoftCap (wing K) (D n 0) claim := by
  obtain ⟨G, h, tidy, soft, p⟩ := harvest k dp q dawn_early.toTrail
  obtain ⟨r, -, bnd, t⟩ := (TangentAPI.engine k tidy p dp).recession q.coarse soft
    (fun z hz b _ _ => ray dawn_early k q h hz b)
  refine SoftCap.winged ?_ k ((q.tidy n).outline _).toDeclines hc
  intro z hz b
  have le := at_noon k dp q hc cal dawn_early.toTrail h t hz
  exact (earlier_soft dawn_early k q h tidy bnd n z hz b).mono
    (mul_le_mul_of_nonneg_right le (simplexVol_nonneg (k.toWing hz).2 b))

end Run

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
