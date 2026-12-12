module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Translation
public import OAI.NumberTheory.Transcendence.Schanuel.ComplexGL.Transvection

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace MatrixAction.Construction

open Presentation Circuit ComplexGL Alphabet CAT Filter
open scoped Topology

variable (D : Construction)
  {X : Type} [Alphabet X]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

/-- Realizability within a cost budget. -/
def Covers (b : D.Rack X Q) (c : ℝ) (g : D.ι → X → ComplexGL Q) : Prop :=
  ∃ d : D.P.screenReg X Q ⇝ D.P.screenReg X Q,
    (∀ᶠ i in D.w.U, d.mat i = D.P.gateMatrix (g i) i) ∧ dist (run d b) b ≤ c

namespace Covers

variable {D} {b : D.Rack X Q} {c c' : ℝ} {g h : D.ι → X → ComplexGL Q}

lemma congr (h₁ : D.Covers b c g) (e : g =ᶠ[D.w.U] h) : D.Covers b c h := by
  obtain ⟨d, hd, c⟩ := h₁
  refine ⟨d, ?_, c⟩
  filter_upwards [hd, e] with i hi e
  rw [hi, e]

lemma mono (h₁ : D.Covers b c g) (e : c ≤ c') : D.Covers b c' g :=
  let ⟨d, hd, h⟩ := h₁
  ⟨d, hd, h.trans e⟩

lemma one : D.Covers b 0 1 :=
  ⟨idG, .of_forall fun i => by simp [Pattern.gateMatrix_one], by rw [run_id, dist_self]⟩

lemma mul (h₁ : D.Covers b c g) (h₂ : D.Covers b c' h) :
    D.Covers b (c+c') (g*h) := by
  obtain ⟨d, hd, c₁⟩ := h₁
  obtain ⟨e, he, c₂⟩ := h₂
  refine ⟨e ⨟ d, ?_, ?_⟩
  · filter_upwards [hd, he] with i hi hi'
    rw [hi, hi', Pi.mul_apply, D.P.gateMatrix_mul]
  · rw [run_seq, add_comm]
    apply (dist_triangle _ (run d b) _).trans
    rw [dist_run]
    exact add_le_add c₂ c₁

end Covers

lemma covers_gate (b : D.Rack X Q) (g : X → ComplexGL Q) :
    D.Covers b (dist (run (D.gate g) b) b) (fun _ => g) :=
  ⟨_, .of_forall fun _ => by rw [gate, D.P.gateIso_mat], le_rfl⟩

section Entrywise

variable (u : D.E (D.P.block X)) (t : ℝ)

lemma covers_diag (f : D.ι → Q → ℂˣ) (hf : ∀ i q, ‖(f i q : ℂ)‖ = 1) :
    D.Covers (D.imageOf Q u t) 0 (fun i _ => diag (f i)) := by
  let r i (p : D.P.block Q i) := ∏ j, (f i (p j) : ℂ)
  have hr i p : ‖r i p‖ = 1 := by simp [r, norm_prod, hf]
  let a := MatrixIso.phase (D.P.block Q) r hr
  refine ⟨idG ⨷ a, .of_forall fun i => ?_, ?_⟩
  · ext p q
    rw [MatrixIso.mat_par, MatrixIso.mat_idG, D.P.gateMatrix_apply]
    unfold a
    rw [MatrixIso.mat_phase, Matrix.kroneckerMap_apply]
    simp [Matrix.one_apply, Matrix.diagonal_apply, r, Finset.prod_ite_zero,
      bleach_uni (fun _ : X => diag (f i)) (fun _ => Uni.diag (hf i))]
    split_ifs <;> try rfl
    · rename_i h _ hn
      exact (hn (fun _ _ => congrFun h _)).elim
    · rename_i h _ hn
      exact (h (funext fun j => hn j (Finset.mem_univ _))).elim
  · have e : run a (D.P.ghz D.E Q t t) = D.P.ghz D.E Q t t := by
      apply D.E.ghz_unitary _ _ (D.P.warm_block Q)
      intro i
      unfold a
      rw [MatrixIso.mat_phase]
      exact mul_eq_one_comm.mp (MatrixIso.phase_rot _ r hr i)
    rw [imageOf, run_par, e, run_id, dist_self]

variable {D u t} {x : X} {p q : Q} {ne : p ≠ q} {δ : ℂ} {c : ℝ}

lemma Covers.rotated
    (h : D.Covers (D.imageOf Q u t) c (fun _ => localize x (additive ne δ)))
    (z : D.ι → Circle) :
    D.Covers (D.imageOf Q u t) c (fun i => localize x (additive ne (z i * δ))) := by
  let f i a := if a = p then Circle.toUnits (z i) else 1
  have haf i a : ‖(f i a : ℂ)‖ = 1 := by
    unfold f
    split
    · exact Circle.norm_coe _
    · simp
  have h₁ := (D.covers_diag u t f haf).mul h
  have h₂ := h₁.mul (D.covers_diag u t f⁻¹ (by simp [haf]))
  rw [zero_add, add_zero] at h₂
  refine h₂.congr (.of_forall fun i => ?_)
  funext a
  simp only [Pi.mul_apply, Pi.inv_apply, map_inv]
  by_cases e : a = x
  · subst a
    rw [localize_here, localize_here, diag_additive]
    simp [f, ne.symm]
  · simp [localize_there e]

-- Variant of private split_phase in MatrixAction.Entrywise.
lemma sum_circles (z : ℂ) : ∃ a b : Circle, ‖z‖ ≤ 2 → z = (a : ℂ) + b := by
  let t := Real.arccos (‖z‖ / 2)
  refine ⟨Circle.exp (t + z.arg), Circle.exp (-t + z.arg), fun hz => ?_⟩
  have ht : Real.cos t = ‖z‖ / 2 :=
    Real.cos_arccos (by linarith [norm_nonneg z]) (by linarith)
  simp only [Circle.coe_exp, Complex.ofReal_add, add_mul, Complex.exp_add]
  rw [← add_mul]
  convert (Complex.norm_mul_exp_arg_mul_I z).symm using 2
  rw [Complex.exp_mul_I, Complex.exp_mul_I, Complex.ofReal_neg,
    Complex.cos_neg, Complex.sin_neg, ← Complex.ofReal_cos, ht]
  push_cast
  ring

lemma Covers.spread
    (h : D.Covers (D.imageOf Q u t) c (fun _ => localize x (additive ne δ)))
    (hδ : δ ≠ 0) (f : D.ι → ℂ) (hf : ∀ᶠ i in D.w.U, ‖f i / δ‖ ≤ 2) :
    D.Covers (D.imageOf Q u t) (c+c) (fun i => localize x (additive ne (f i))) := by
  choose a b e using fun i => sum_circles (f i / δ)
  apply ((h.rotated a).mul (h.rotated b)).congr
  filter_upwards [hf] with i hi
  rw [Pi.mul_apply, ← map_mul, ← additive_add, ← add_mul, ← e i hi, div_mul_cancel₀ _ hδ]

end Entrywise

local notation "U" => (Filter.hyperfilter ℕ : Filter ℕ)

/-- Joint filter. Both steps are ultrafilters; we won't need that this is one. -/
def both : Filter (ℕ × D.ι) := (U).curry D.w.U

section

def Cheap (b : ℕ → D.Rack X Q) (g : ℕ × D.ι → X → ComplexGL Q) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n in U, D.Covers (b n) ε (fun i => g (n, i))

variable {D} {b : ℕ → D.Rack X Q} {g h : ℕ × D.ι → X → ComplexGL Q}

lemma Cheap.one : D.Cheap b 1 :=
  fun _ h => .of_forall (fun _ => Covers.one.mono h.le)

lemma Cheap.mul (hg : D.Cheap b g) (hh : D.Cheap b h) : D.Cheap b (g*h) := by
  intro ε hε
  filter_upwards [hg (ε/2) (half_pos hε), hh (ε/2) (half_pos hε)] with n h₁ h₂
  exact (h₁.mul h₂).mono (add_halves ε).le

lemma Cheap.congr (hg : D.Cheap b g) (e : g =ᶠ[D.both] h) : D.Cheap b h := by
  intro ε hε
  change ∀ᶠ n in U, ∀ᶠ i in D.w.U, g (n, i) = h (n, i) at e
  filter_upwards [hg ε hε, e] with n h e
  exact h.congr e

variable {u : ℕ → D.E (D.P.block X)} {x : D.A X} {t : ℝ}

lemma Depicts.cheap_additive (hx : D.Depicts u x) (hs : Soft (Q := Q) (D.bill x t))
    (a : X) {p q : Q} (ne : p ≠ q) {f : ℕ × D.ι → ℂ}
    (hf : Tendsto f D.both (𝓝 0)) :
    D.Cheap (fun n => D.imageOf Q (u n) t) (fun i => localize a (additive ne (f i))) := by
  intro ε hε
  obtain ⟨δ, hδ, hδ'⟩ : ∃ δ, δ ≠ 0 ∧ D.bill x t (localize a (additive ne δ)) < ε/2 * D.amp :=
    ((eventually_mem_nhdsWithin (s := {0}ᶜ)).and <|
      ((soft_test hs a ne).mono_left nhdsWithin_le_nhds).eventually_lt_const
        (mul_pos (half_pos hε) D.amp_pos)).exists
  have ht := (hf.div_const δ).norm
  rw [zero_div, norm_zero] at ht
  have ef : ∀ᶠ n in U, ∀ᶠ i in D.w.U, ‖f (n, i) / δ‖ < 2 :=
    ht.eventually_lt_const (by norm_num)
  filter_upwards [ef, (hx.invoice_limit t _).eventually_lt_const hδ'] with n e h
  have g := (D.covers_gate (D.imageOf Q (u n) t) (localize a (additive ne δ))).mono
    ((mul_lt_mul_iff_left₀ D.amp_pos).mp h).le
  exact (g.spread hδ (fun i => f (n, i)) (e.mono fun _ => le_of_lt)).mono (add_halves ε).le

lemma Depicts.cheap (hx : D.Depicts u x) (hs : Soft (Q := Q) (D.bill x t))
    (hg : ∀ a, TendsToId D.both (fun i => g i a)) :
    D.Cheap (fun n => D.imageOf Q (u n) t) g :=
  family_localGroup _ Cheap.one Cheap.mul Cheap.congr (hx.cheap_additive hs) hg

/-- Boundary affordability. -/
def Plays (D : Construction) (v w : D.Rack X Q) (g : D.ι → X → ComplexGL Q) (c : ℝ) : Prop :=
  ∃ d : D.P.screenReg X Q ⇝ D.P.screenReg X Q,
    (∀ᶠ i in D.w.U, d.mat i = D.P.gateMatrix (g i) i) ∧ dist (run d v) w ≤ c

omit [Fintype Q] [DecidableEq Q] in
lemma Renders.to_zero {b' : ℕ → D.Rack X Q} {a : D.Room X Q}
    (h₁ : D.Renders b a) (h₂ : D.Renders b' a) :
    Tendsto (fun n => dist (b n) (b' n)) U (𝓝 0) := by
  simpa [D.amp_pos.ne'] using (h₁.dst h₂).div_const D.amp

lemma Renders.plays {b' : ℕ → D.Rack X Q} {f : X → ComplexGL Q}
    (h : D.Renders b (D.screen Q x t))
    (h' : D.Renders b' (D.turn f (D.screen Q x t)))
    (hs : Soft (Q := Q) (D.bill x t))
    (hg : ∀ a, TendsToId D.both (fun i => (f a)⁻¹ * g i a))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in U, D.Plays (b n) (b' n) (fun i => g (n, i)) ε := by
  obtain ⟨u, hx⟩ := D.depicts x
  have c := hx.cheap hs (g := fun i => f⁻¹ * g i) hg
  have e := ((h.to_zero (hx.image Q t)).add_const (ε/2)).add
    (((hx.image Q t).turn f).to_zero h')
  filter_upwards [c (ε/2) (half_pos hε), e.eventually_lt_const (u := ε) (by linarith)]
    with n H hn
  obtain ⟨d, hd, L⟩ := H
  refine ⟨d ⨟ D.gate f, ?_, ?_⟩
  · refine hd.mono fun i hi => ?_
    rw [MatrixIso.mat_seq, hi, gate, D.P.gateIso_mat, ← D.P.gateMatrix_mul, mul_inv_cancel_left]
  · rw [run_seq]
    apply (dist_triangle4 _ (run (D.gate f) (run d (D.imageOf Q (u n) t)))
      (run (D.gate f) (D.imageOf Q (u n) t)) _).trans
    rw [dist_run, dist_run, dist_run]
    exact le_trans (by gcongr) hn.le

end

/-! ## Disk inequality on the rack -/

open Metric
open scoped Matrix.Norms.L2Operator

lemma reel_holo {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (i : D.ι) :
    ContinuousOn (fun z => D.P.gateMatrix (f z) i) (closedBall 0 1) ∧
    AnalyticOnNhd ℂ (fun z => D.P.gateMatrix (f z) i) (ball 0 1) := by
  -- Same passage as Leakage.analyticAt_l2
  let m := D.P.screenReg X Q i
  let a (z : ℂ) (p q : m) := D.P.gateMatrix (f z) i p q
  let e : (m → m → ℂ) ≃L[ℂ] Matrix m m ℂ :=
    (Matrix.ofLinearEquiv ℂ).toContinuousLinearEquiv
  have ident (x) (p q) : Set.EqOn (fun z => bleach (f z) x p q)
      (fun z => (f z x).val p q) (closedBall 0 1) :=
    fun z hz => by dsimp only; rw [bleach_single _ (hf.det z hz)]
  constructor
  · refine e.continuous.comp_continuousOn (f := a)
      (continuousOn_pi.mpr fun p => continuousOn_pi.mpr fun q => ?_)
    simp only [a, Pattern.gateMatrix_apply]
    split
    · exact continuousOn_finsetProd _ fun _ _ => (hf.continuousOn _ _ _).congr (ident _ _ _)
    · exact continuousOn_const
  · refine (e.differentiable.comp_differentiableOn (f := a)
      (differentiableOn_pi.mpr fun p => differentiableOn_pi.mpr fun q => ?_)).analyticOnNhd isOpen_ball
    simp only [a, Pattern.gateMatrix_apply]
    split
    · exact .fun_finsetProd fun _ _ =>
        (hf.differentiableOn _ _ _).congr ((ident _ _ _).mono ball_subset_closedBall)
    · exact differentiableOn_const _

def rim (z : D.ι → Circle) : Circle := (D.w.U.map z).lim

lemma tendsto_rim (z : D.ι → Circle) : Tendsto z D.w.U (𝓝 (D.rim z)) :=
  (D.w.U.map z).le_nhds_lim

lemma capped {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (a b : C(Circle, D.Rack X Q))
    (c : ℝ) (h : ∀ z : D.ι → Circle,
      D.Plays (a (D.rim z)) (b (D.rim z)) (fun i => f (z i)) c) :
    dist (run (D.gate (f 0)) (wCenter a)) (wCenter b) ≤ c := by
  classical
  choose d hd hd' using h
  let canon (z : D.ι → ℂ) (hz : ∀ i, ‖z i‖ = 1) (i : D.ι) : Circle :=
    ⟨z i, mem_sphere_zero_iff_norm.mpr (hz i)⟩
  let all (z : D.ι → ℂ) :=
    if hz : ∀ i, ‖z i‖ = 1 then d (canon z hz) else D.gate (f 0)
  have e : all 0 = D.gate (f 0) := by
    apply dite_eq_right
    intro h
    obtain ⟨i, -⟩ := (eventually_true (f := (D.w.U : Filter D.ι))).exists
    simpa using h i
  rw [← e]
  let := D.gauge
  calc
    _ ≤ ∫ _ : Circle, c ∂circleMeasure := Disk.Gauge.major
      (fun i z => D.P.gateMatrix (f z) i) (.of_forall (D.reel_holo hf)) all ?_ a b
      (ContinuousMap.const _ c) ?_
    _ = c := by simp

  · rintro z (rfl | hz)
    · rw [e, gate, D.P.gateIso_mat]
      exact .of_forall fun _ => rfl
    · rw [show all z = d (canon z hz) from dite_eq_left hz]
      exact hd (canon z hz)
  · intro z p hp
    rw [tendsto_nhds_unique hp (D.tendsto_rim z),
      show all (fun i => z i) = d z from dite_eq_left (fun i => Circle.norm_coe (z i))]
    exact hd' z

/-! ## Lifting to the late level -/

omit [Fintype Q] [DecidableEq Q] in
lemma rolls (a : C(Circle, D.Room X Q)) :
    ∃ v : ℕ → C(Circle, D.Rack X Q),
      (∀ p : ℕ → Circle, ∀ z, Tendsto p U (𝓝 z) →
        D.Renders (fun n => v n (p n)) (a z)) ∧
      D.Renders (fun n => wCenter (v n)) (wCenter a) := by
  obtain ⟨u, hu⟩ := UL.exists_limC a
  let v (n) : C(Circle, D.Rack X Q) :=
    ⟨_, D.wMap_back.continuous.comp (u n).continuous⟩
  refine ⟨v, fun _ _ h => D.renders_via (hu h), ?_⟩
  exact (D.renders_via hu.wCenter).congr (.of_forall fun n =>
    D.wMap_back.map (u n) (v n) (fun _ => rfl))

private lemma across {I Z : Type*} [Nonempty Z] {l : Filter I} {p : I → Z → Prop}
    (h : ∀ f : I → Z, ∀ᶠ i in l, p i (f i)) : ∀ᶠ i in l, ∀ z, p i z := by
  filter_upwards [h (fun i => Classical.epsilon (fun z => ¬ p i z))] with i hi z
  by_contra he
  exact Classical.epsilon_spec (p := fun z => ¬ p i z) ⟨z, he⟩ hi

lemma both_circle (z : ℕ → D.ι → Circle) :
    ∃ p, Tendsto (fun n => D.rim (z n)) U (𝓝 p) ∧
      Tendsto (fun i => z i.1 i.2) D.both (𝓝 p) := by
  let f := (hyperfilter ℕ).map (fun n => D.rim (z n))
  have h : Tendsto (fun n => D.rim (z n)) U (𝓝 f.lim) := f.le_nhds_lim
  refine ⟨_, h, ?_⟩
  rw [_root_.tendsto_nhds]
  intro s hs hp
  change ∀ᶠ n in U, ∀ᶠ i in D.w.U, z n i ∈ s
  filter_upwards [h.eventually (hs.eventually_mem hp)] with n hn
  exact (D.tendsto_rim _).eventually (hs.eventually_mem hn)

omit [Alphabet X] [Alphabet Q] in
lemma reel_boundary {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (a i j) :
    Continuous (fun z : Circle => (f z a).val i j) :=
  (hf.continuousOn a i j).comp_continuous continuous_subtype_val
    (by simp [mem_closedBall])

omit [Alphabet X] [Alphabet Q] in
lemma reel_one {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (z : Circle) (a) :
    (f z a).val.det = 1 := hf.det z (by simp [mem_closedBall]) a

lemma late_disk {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f) (a b : C(Circle, D.Room X Q))
    (ha : ∀ z, ∃ x t, a z = D.screen Q x t ∧ Soft (Q := Q) (D.bill x t))
    (hb : ∀ z : Circle, b z = D.turn (f z) (a z)) :
    D.turn (f 0) (wCenter a) = wCenter b := by
  obtain ⟨v, hv, hv₀⟩ := D.rolls a
  obtain ⟨w, hw, hw₀⟩ := D.rolls b
  rw [← dist_le_zero]
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto ((hv₀.turn _).dst hw₀)
  suffices E : ∀ᶠ n in U, ∀ z : D.ι → Circle,
      D.Plays (v n (D.rim z)) (w n (D.rim z)) (fun i => f (z i)) (ε/D.amp) by
    filter_upwards [E] with n hn
    rw [zero_add]
    exact (le_div_iff₀ D.amp_pos).mp (D.capped hf _ _ _ hn)
  apply across
  intro z
  obtain ⟨p, hp, hz⟩ := D.both_circle z
  obtain ⟨x, t, e, hs⟩ := ha p
  have v := hv _ _ hp
  have w := hw _ _ hp
  rw [hb] at w
  rw [e] at v w
  refine v.plays (g := fun i => f (z i.1 i.2)) w hs (fun a => ?_) (div_pos hε D.amp_pos)
  exact gentle_of_tendsto (reel_one hf _ _) (.of_forall fun _ => reel_one hf _ _)
    (fun i j => ((reel_boundary hf a i j).tendsto p).comp hz)

lemma diskCenter (t : ℝ) {f : ℂ → X → ComplexGL Q} (hf : HolomorphicDisk f)
    (u : C(Circle, D.A X)) (hu : ∀ z, Soft (Q := Q) (D.bill (u z) t)) :
    ∃ v : C(Circle, D.Room X Q), (∀ z : Circle, v z = D.turn (f z) (D.screen Q (u z) t)) ∧
      wCenter v = D.turn (f 0) (D.screen Q (wCenter u) t) := by
  let m := D.w_screen X Q t
  let a : C(Circle, D.Room X Q) := ⟨_, m.continuous.comp u.continuous⟩
  have cont : Continuous (fun z : Circle => D.turn (f z) (a z)) := by
    rw [continuous_iff_continuousAt]
    intro z
    have h : Tendsto (fun p : Circle => D.turn (f p) (a z)) (𝓝 z) (𝓝 (D.turn (f z) (a z))) :=
      soft_action D.turn D.turn_one D.turn_mul D.isometry_turn _ (hu z)
        (reel_one hf _) (fun _ => .of_forall fun _ => reel_one hf _ _)
        (fun x i j => (reel_boundary hf x i j).tendsto z)
    apply h.congr_dist
    simp only [(D.isometry_turn _).dist_eq]
    simpa using tendsto_const_nhds (x := a z) |>.dist (a.continuous.tendsto z)
  refine ⟨⟨_, cont⟩, fun _ => rfl, ?_⟩
  rw [m.map u a (fun _ => rfl)]
  exact (D.late_disk hf a _ (fun z => ⟨_, _, rfl, hu z⟩) (fun _ => rfl)).symm

/-! ## Assembly -/

def matrixAction : MatrixAction D.A D.P.k D.C where
  one_le_k := D.P.one_lt.le
  one_le_C := D.flame.one_le
  Room X _ Q _ _ _ := D.Room X Q
  screen Q _ _ _ x := D.screen Q x
  dist_screen_sq Q _ _ _ x := D.dist_screen_sq Q x
  w_screen X _ Q _ _ _ t := D.w_screen X Q t
  bill_eq _ _ _ := rfl
  turn := D.turn
  turn_one := D.turn_one
  turn_mul := D.turn_mul
  isometry_turn := D.isometry_turn
  w_turn := D.w_turn
  bill := D.bill
  bill_run := D.bill_run
  bill_wire := D.bill_wire
  bill_spectator := D.bill_spectator
  bill_pack_sq := D.bill_pack_sq
  bill_flipPair := D.bill_flipPair
  bill_anchor_uni := D.bill_anchor_uni
  bill_anchor_wave_sq := D.bill_anchor_wave_sq
  diskCenter := D.diskCenter
  thermal := D.thermal
  soft_tendsto _ _ hs _ hg _ hgg :=
    soft_action D.turn D.turn_one D.turn_mul D.isometry_turn _ hs hg
      (fun x => .of_forall fun i => hgg i x)
  pad R _ _ _ a := D.pad R a
  dist_pad_sq R _ _ _ a := D.dist_pad_sq R a
  w_pad _ _ _ _ _ _ R _ _ _ t := D.w_pad R t
  pad_turn := D.pad_turn
  pad_screen Q _ _ _ R _ _ _ x := D.pad_screen R Q x
  pad_bill_right Q _ _ _ _ _ _ _ x := D.pad_bill_right Q x
  mask _ _ _ _ _ _ _ _ _ h := D.mask h

end MatrixAction.Construction

theorem MatrixAction.Realization.of_estimates : MatrixAction.Realization where
  actionFamily te flame ctrl dial gauge tr :=
    ⟨MatrixAction.Construction.matrixAction ⟨_, _, _, _, _, _, _, te, flame, ctrl, dial, gauge, tr⟩⟩

end OAI.NumberTheory.Transcendence.Schanuel
