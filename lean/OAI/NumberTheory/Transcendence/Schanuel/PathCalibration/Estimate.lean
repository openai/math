module

import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Displacement
import OAI.NumberTheory.Transcendence.Schanuel.StateLimit
import OAI.NumberTheory.Transcendence.Schanuel.CAT.TailLimit
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

public import OAI.NumberTheory.Transcendence.Schanuel.PathCalibration.Sampling
public import OAI.NumberTheory.Transcendence.Schanuel.PathTransport.Approximation

/-!
# Calibration of sampled paths

Combine arithmetic approximation of the transport matrices with metric control of
displacement over a closed walk.
-/

noncomputable section

open OAI.Analysis

open OAI.Analysis.BlockShear OAI.Combinatorics

namespace OAI.NumberTheory.Transcendence.Schanuel.PathCalibration

open Filter CAT Circuit Presentation Leakage
open scoped Topology Kronecker Matrix.Norms.L2Operator

/-! ## Closed walks in the ultralimit -/

section

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}
variable (P : RowMaps E.cold)
variable {M A : ThermalReg w}

/-- Leakage at representatives with cold modes. -/
def EventualLeakageBound (M : ThermalReg w) (x y : StateLimit E A) (a : PostMat (M ◇ A)) (r : ℝ) : Prop :=
  ∀ ⦃x' y'⦄, UL.Lim x' x → UL.Lim y' y → ∀ᶠ n in (hyperfilter ℕ : Filter ℕ),
    P.leak (E.cold M ⊠ x' n) (E.cold M ⊠ y' n) a ≤ r

variable [ShearLaws] [TightFix E]

lemma eventualLeakageBound_of_dist_lt (M : ThermalReg w) (x y : StateLimit E A) (g : A ⇝ A)
    (hm : Moderate w g.mat) (a : PostMat (M ◇ A))
    (ha : ∀ᶠ i in w.U, a i = (1 : Matrix (M i) (M i) ℂ) ⊗ₖ g.mat i) {r : ℝ}
    (hr : dist (run g x) y < r/2) :
    EventualLeakageBound P M x y a r := by
  intro x' y' hx hy
  filter_upwards [((hx.run g).dist hy).eventually (gt_mem_nhds hr)] with n hn
  rw [P.law.congr _ _ ha, P.law.par' _ _ _ hm]
  exact (P.law.door g _ _ hm).trans (by
    change dist (run g (x' n)) (y' n) < r / 2 at hn
    linarith only [hn])

local notation "dbl" => double w

variable [∀ A, Tail (E A)] [MassTail E.state]

lemma dist_le_of_eventualLeakageBound (tail : P.Tailed tailNorm)
    {J : Type*} {l : List J} {s t : J → StateLimit E A} (x : StateLimit E A)
    (h : IsDirectedWalk s t l x x) {r : ℝ} (hr : 0 ≤ r)
    (a : J → PostMat (M ◇ A)) (ha : ∀ j ∈ l, Moderate w (a j))
    (hl : ∀ j ∈ l, EventualLeakageBound P M (s j) (t j) (a j) r)
    {R d : ℝ} (hR : 0 ≤ R) (hx : tailNorm (StateLimit.cold E A) x R < d)
    (b : PostMat (M ◇ A))
    (err : Bound w (fun i => b i - (l.map fun j => a j i).prod) (-(2*R)))
    (g : ((dbl ◇ M) ◇ A) ⇝ ((dbl ◇ M) ◇ A))
    (hg : ∀ᶠ i in w.U, g.mat i = (blockDilation (b i)).val) :
    dist (run g (StateLimit.cold E (dbl ◇ M) ⊠ x))
      (StateLimit.cold E (dbl ◇ M) ⊠ x) ≤ 3 * (4 ^ l.length * r + 12*d) := by
  have hb : Moderate w b := by
    simpa only [sub_add_cancel] using err.moderate.add (moderate_prod l ha)
  have hc (V : ThermalReg w) : UL.Lim (fun _ => E.cold V) (StateLimit.cold E V) :=
    StateLimit.lim_pure E _
  have bd : ∀ᶠ n in (hyperfilter ℕ : Filter ℕ), ∀ j ∈ l,
      P.leak (E.cold M ⊠ (s j).rep n) (E.cold M ⊠ (t j).rep n) (a j) ≤ r :=
    (eventually_all_finite l.finite_toSet).mpr fun j hj =>
      hl j hj (s j).lim_rep (t j).lim_rep
  have lim := (hc (dbl ◇ M)).pack x.lim_rep
  refine le_of_tendsto ((lim.run g).dist lim) ?_
  filter_upwards [bd, ((hc A).tailNorm x.lim_rep R).eventually (gt_mem_nhds hx)] with n bd ht
  have fee : tailNorm (E.cold (M ◇ A)) (E.cold M ⊠ x.rep n) R ≤ d := by
    rw [← E.pack_cold, tailNorm_pack_left]
    exact le_of_lt ht
  exact dist_run_chain P tail (x.rep n)
    (h.relabel fun y => E.cold M ⊠ y.rep n)
    hr a ha bd hR ((tailNorm_comm ..).le.trans fee) fee b hb err g hg

end

open OAI.NumberTheory.Transcendence.Schanuel.Calibration Pairing Swap PathTransport PathProfiles

/-! ## Relabeling a block dilation -/

section

variable {ι : Type} {w : ThermalScale ι} {E : ThermalSystem w}
variable (M A : ThermalReg w)

/-- The isometry realizes the specified matrix, satisfies the ideal swap condition and has
displacement at most `ε` on the joint state with cold modes. -/
structure RealizesSwap (b : PostMat (M ◇ A ◇ A)) (x : StateLimit E (A ◇ A)) (ε : ℝ)
    (g : M ◇ A ◇ A ⇝ M ◇ A ◇ A) : Prop where
  binds : ∀ᶠ i in w.U, g.mat i = b i
  ideal : Swap.Ideal M A g
  disp : dist (run g (StateLimit.cold E M ⊠ x)) (StateLimit.cold E M ⊠ x) ≤ ε

lemma pullback (t : ∀ i, Equiv.Perm ((A ◇ A) i))
    (x y : StateLimit E (A ◇ A)) (ε : ℝ)
    (b : PostMat (M ◇ A ◇ A)) (a : PostMat (M ◇ A ◇ A))
    (bind : ∀ᶠ i in w.U, b i =
      (1 ⊗ₖ ((t i)⁻¹).pmat ℂ) * a i * (1 ⊗ₖ (t i).pmat ℂ))
    (g : M ◇ A ◇ A ⇝ M ◇ A ◇ A) (mat : ∀ i, g.mat i = a i)
    (disp : dist (run g (StateLimit.cold E M ⊠ x)) (StateLimit.cold E M ⊠ x) ≤ ε/3)
    (near : dist x (run (MatrixIso.perm t) y) ≤ ε/3)
    (e : ∀ i, Equiv.Perm ((A ◇ A) i))
    (tr : ExpClose w a (fun i => 1 ⊗ₖ (e i).pmat ℂ))
    (bij : ∀ i, Function.Bijective
      (fun z => (z.1, (((t i)⁻¹ * e i * t i) z).1))) :
    ∃ d, RealizesSwap M A b y ε d := by
  let d := (idG ⨷ MatrixIso.perm t) ⨟ g ⨟ invG (idG ⨷ MatrixIso.perm t)
  have pat : ∀ᶠ i in w.U,
      d.mat i = (1 ⊗ₖ ((t i)⁻¹).pmat ℂ) * a i * (1 ⊗ₖ (t i).pmat ℂ) := by
    refine .of_forall fun i => ?_
    rw [← mat]
    rfl
  refine ⟨d, ?_, ?_, ?_⟩
  · filter_upwards [pat, bind] with i h k
    exact h.trans k.symm
  · obtain ⟨c,hc,h⟩ := (tr.pullback t pat).exp
    exact ⟨c,hc,h.mono fun i h => ⟨_,bij i,h⟩⟩
  · unfold d
    rw [run_seq, run_seq]
    rw [← dist_run (idG ⨷ MatrixIso.perm t), run_inv', run_par, run_id]
    let X := StateLimit.cold E M ⊠ x
    refine (dist_triangle4 _ (run g X) X _).trans ?_
    rw [dist_run, dist_comm _ X, dist_pack_left]
    linarith only [disp, near]

lemma swap_run
    (t : ∀ i, Equiv.Perm (A i)) (x y : StateLimit E A) :
    run (MatrixIso.perm (fun i => innerPerm (t i))) (x ⊠ run (invG (MatrixIso.perm t)) y) =
      x ⊠ y := by
  have p : (idG ⨷ MatrixIso.perm t : A ◇ A ⇝ A ◇ A) =
      MatrixIso.perm (fun i => innerPerm (t i)) := by
    rw [MatrixIso.perm_idG, MatrixIso.perm_par]
    rfl
  rw [← p, run_par, run_id, run_inv']

end

/-! ## Uniformity in the phases -/

variable {p : Plan} {f : SelectedScales p} {E : StateFamily f}

section

lemma eventually_forall_phase (f : SelectedScales p) {q : f.I → p.P → Phases → Prop}
    (h : ∀ s (θ : f.I → Phases), ∀ᶠ i in f.V, q i s (θ i)) :
    ∀ᶠ i in f.V, ∀ s θ, q i s θ := by
  classical
  refine eventually_all.mpr fun s => ?_
  let θ i := Classical.epsilon (fun α => ¬ q i s α)
  filter_upwards [h s θ] with i hi α
  exact of_not_not fun hh => (Classical.epsilon_spec (p := fun α => ¬ q i s α) ⟨α, hh⟩) hi

variable (w : Waist p)

def programMatrix (f : SelectedScales p) (X : Rack) (g : Program X)
    (i : f.I) (s : p.P) (θ : Phases) : PostMat (X.post p (f.n i)) :=
  fun b => MatrixHeight.run (f.σ i s b) (Phase.z (w.S (f.n i)) (θ b)) (g (f.n i) b).val

lemma canSwap (X : Rack) (L : Lamp X) (x : Family f E X) (valid : L.Valid p)
    (length : ∀ ε : ℝ, 0 < ε → ∀ s (θ : f.I → Phases), ∀ᶠ i in f.V,
      dist (x i s (θ i)) (StateLimit.cold (E i s) _) ^ 2 ≤
        dist (L.on p (f.n i) (E i s)) (StateLimit.cold (E i s) _) ^ 2 + ε)
    (play : ∀ ε : ℝ, 0 < ε →
      ∃ (M : Rack) (g : Program (M.prod (X.prod X))),
        p.Sized M ∧ Usable w (M.prod (X.prod X)) g ∧
        ∀ s (θ : f.I → Phases), ∀ᶠ i in f.V,
          ∃ d, RealizesSwap (M.post p (f.n i)) (X.post p (f.n i))
            (programMatrix w f (M.prod (X.prod X)) g i s (θ i))
            (L.on p (f.n i) (E i s) ⊠ x i s (θ i)) ε d) :
    CanSwap f w E X L x := by
  refine ⟨valid, fun ε he => eventually_forall_phase f (length ε he), fun ε he => ?_⟩
  obtain ⟨M,g,size,us,h⟩ := play ε he
  let Y := M.prod (X.prod X)
  let Q (i : f.I) s θ := RealizesSwap (M.post p (f.n i)) (X.post p (f.n i))
    (programMatrix w f Y g i s θ) (L.on p (f.n i) (E i s) ⊠ x i s θ) ε
  let d : Act f Y Y := fun i s θ =>
    @Classical.epsilon _ ⟨idG⟩ (Q i s θ)
  have hq : ∀ᶠ i in f.V, ∀ s θ, Q i s θ (d i s θ) :=
    eventually_forall_phase f fun s θ => (h s θ).mono fun _ h => Classical.epsilon_spec h
  exact ⟨M,d,size, ⟨g,us,hq.mono fun _ h s θ => (h s θ).binds⟩,
    hq.mono fun _ h s θ => ⟨(h s θ).ideal, (h s θ).disp⟩⟩

end

/-! ## The path loop -/

open scoped PathTransport.Speed

section
variable {P : Holonomy.Pole} {ι : Type} [Fintype ι] [DecidableEq ι]
  {d : ℕ} {B : ℕ → ℕ}
variable {L : Lamp (pathRack d ι B)} {χ : SiteReadout f E P d ι B}
variable [∀ i s, (E i s).Buffered] {pal : ∀ i s, RowMaps (E i s).cold}
variable {X : Vertex P ι} {tw : Twists f d ι B} {w : Waist p}

lemma sample_length_le (tall : Contract pal L χ) (ε : ℝ) (he : 0 < ε) (s) (θ : f.I → Phases) :
    ∀ᶠ i in f.V,
      dist (sample χ w X tw i s (θ i)) (StateLimit.cold (E i s) _) ^ 2 ≤
        dist (L.on p (f.n i) (E i s)) (StateLimit.cold (E i s) _) ^ 2 + ε := by
  filter_upwards [tall.length s (X.tendsto_nominal f w (fun i => (θ i).tip)) ε he]
    with i h
  rw [sample, ← dist_run (twist tw i s), run_inv', twist, StateLimit.run_cold]
  exact h

variable {N : Type} {D : ℕ → ℕ → ℕ+}

-- Stability used to shift basepoint from actual walk root to X's arc
variable {r : N → Node f P ι} {o : N} {l : List (Leg N d ι)}
  {g : Program (doubleRack d ι B D)} {s : p.P} {θ : f.I → Phases} {R : ℝ}

lemma join_approaches_sample (tall : Contract pal L χ)
    (walk : Runs f w d B D R X tw g o l s θ r)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ i in f.V,
      dist (χ.join L (r o) i s)
        (run (MatrixIso.perm (twistPair tw i s))
          (L.on p (f.n i) (E i s) ⊠ sample χ w X tw i s (θ i))) ≤ ε := by
  have h := (r o).tendsto
  rw [walk.root] at h
  filter_upwards [tall.stable s h (X.tendsto_nominal f w (fun i => (θ i).tip))
    walk.fast ε he] with i close
  rw [SiteReadout.join, walk.root, sample]
  unfold twistPair twist
  rw [swap_run, dist_pack_left]
  exact close

variable [ShearLaws] [∀ i s, TightFix (E i s)] {η : ℝ}

lemma leakage_bound_of_allowed (tall : Contract pal L χ) (s)
    (hη : 0 < η) (modes : ∀ n, Modes p n η (D n))
    (j : Leg N d ι) (h : j.Allowed r) :
    ∀ᶠ i in f.V,
      EventualLeakageBound (pal i s) ((modeRack D).post p (f.n i))
        (χ.join L (r j.src) i s) (χ.join L (r j.dst) i s)
        (j.matrix B D r i) (10^6 * η) := by
  have tiny : η < 10^6 * η / 2 := by linarith only [hη]
  cases j with
  | pull x u v =>
    filter_upwards [tall.cable s (r x) u v h η hη] with i hi
    exact eventualLeakageBound_of_dist_lt _ _ _ _ (cableIso p B (f.n i) u v)
      (bound_pmat _ _).moderate _ (.of_forall fun _ => rfl) (hi.trans_lt tiny)
  | reflect x =>
    filter_upwards [tall.mirror s (r x) η hη] with i hi
    exact eventualLeakageBound_of_dist_lt _ _ _ _ (mirrorIso d ι p B (f.n i))
      (bound_pmat _ _).moderate _ (.of_forall fun _ => rfl) (hi.trans_lt tiny)
  | travel x y k =>
    exact tall.travel s hη (.of_forall fun _ => modes _) (r x) (r y) k h

lemma exists_swap_of_walk
    (tail : ∀ i s, (pal i s).Tailed tailNorm) (tall : Contract pal L χ)
    (walkValid : IsDirectedWalk Leg.src Leg.dst l o o)
    (hη : 0 < η) (modes : ∀ n, Modes p n η (D n)) (hR : 0 < R)
    {δ ε : ℝ} (he : 0 < ε)
    (trim : ∀ᶠ i in f.V, tailNorm (StateLimit.cold _ _) (χ.join L (r o) i s) R < δ)
    (small : 3 * (4 ^ l.length * (10^6 * η) + 12 * δ) ≤ ε/3)
    (walk : Runs f w d B D (2*R) X tw g o l s θ r) :
    ∀ᶠ i in f.V,
      ∃ door, RealizesSwap ((mode2Rack D).post p (f.n i)) ((pathRack d ι B).post p (f.n i))
        (programMatrix w f (doubleRack d ι B D) g i s (θ i))
        (L.on p (f.n i) (E i s) ⊠ sample χ w X tw i s (θ i)) ε door := by
  have steps := (eventually_all_finite l.finite_toSet).mpr fun j hj =>
    leakage_bound_of_allowed tall s hη modes j (walk.allowed j hj)
  filter_upwards [walk.local_run, steps, trim, join_approaches_sample tall walk (ε/3) (by positivity)]
    with i loc legs trimmed near
  obtain ⟨a, loc⟩ := loc
  -- Block dilation at this index
  obtain ⟨gate, mat, -⟩ := exists_blockDilation (pal i s) (M := (modeRack D).post p (f.n i))
    (A := (duoRack d ι B).post p (f.n i)) (a := a) loc.traces.left.moderate
  -- Small displacement on the joint state at the root
  have bound := dist_le_of_eventualLeakageBound (pal i s) (tail i s) (χ.join L (r o) i s)
    (walkValid.relabel fun v => χ.join L (r v) i s)
    (show 0 ≤ 10 ^ 6 * η by positivity) (fun j => j.matrix B D r i) loc.moderate legs
    hR.le trimmed a loc.tracks.error gate (.of_forall mat)
  -- Ideal swap condition for the dilation.
  have tr := (loc.traces.blockDilation_close (.of_forall fun _ => idealPair_sq ..)).1
  -- Twist back
  exact pullback _ _ (twistPair tw i s) (χ.join L (r o) i s) _ ε _
    (fun b => (blockDilation (a b)).val) loc.run gate mat (bound.trans small) near
    (idealPair d ι B (f.n i)) tr (twistedIdeal_bijective tw i s)

end

lemma exists_error_tolerance (n : ℕ) (ε : ℝ) (h : 0 < ε) :
    ∃ η > (0 : ℝ), 3 * (4 ^ n * (10^6 * η) + 12 * η) ≤ ε/3 := by
  refine ⟨(ε/3) / (3 * (4 ^ n * 10^6 + 12)), by positivity, ?_⟩
  rw [show ∀ x : ℝ, 3 * (4 ^ n * (10^6 * x) + 12 * x) =
      3 * (4 ^ n * 10^6 + 12) * x by intro; ring]
  exact (mul_div_cancel₀ _ (by positivity)).le

public theorem Calibration.of_estimates [LoopApproximation] [ShearLaws] : Calibration := by
  constructor
  intro p f E P ι _ _ d B _ _ pal L χ X tw tail tall w band seed
  refine canSwap w _ _ _ tall.valid (sample_length_le tall) ?_
  intro ε he
  obtain ⟨N,o,l,walkValid,arm⟩ := LoopApproximation.walk w band seed
  obtain ⟨η,hη,small⟩ := exists_error_tolerance l.length ε he
  obtain ⟨R,hR,trim⟩ := tall.tail _ (half_pos hη)
  obtain ⟨D,g,modes,us,follows⟩ := arm η hη (2*R)
  refine ⟨mode2Rack D, g, sized_mode2Rack (.of_forall modes), us, fun s θ => ?_⟩
  obtain ⟨r,walk⟩ := follows s θ
  exact exists_swap_of_walk tail tall walkValid hη modes hR he
    ((trim s (r o)).mono fun _ h => h.trans_lt (half_lt_self hη))
    small walk

end OAI.NumberTheory.Transcendence.Schanuel.PathCalibration
