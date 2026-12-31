module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window.Setup
public import OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Window.Radio
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lightbox.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canvas
public import OAI.NumberTheory.Langlands.Plaques.Step

/-!
# Family cancellation: applications

Combined lightbox expansion and step (or smooth) weight criterion. For continuous
weights vanishing at infinity (use all uniform limits of step weights), also
the approximation theorem.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Scansion

open Wall Plaques MeasureTheory Filter _root_.Topology

namespace Broadcast

section

variable {R : Roster} (D : Setting R)

abbrev StepRep := D.plaques.coinsRep.comp R.wtDiag

lemma smooth_lc (x : D.plaques.weights) : IsLocallyConstant (fun j => D.wtRep j x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro j
  have hc : Continuous R.wtDiag := continuous_pi fun _ => continuous_id
  have ht : Tendsto (fun i => R.wtDiag (j⁻¹ * i)) (𝓝 j) (𝓝 1) := by
    have h : Continuous (fun i => j⁻¹ * i) := continuous_const.mul continuous_id
    simpa only [Function.comp_def, inv_mul_cancel, map_one] using (hc.comp h).tendsto j
  filter_upwards [ht.eventually (D.plaques.weights_smooth x.prop)] with i hi
  rw [← mul_inv_cancel_left j i, map_mul, Module.End.mul_apply]
  exact congrArg (D.wtRep j) (Subtype.ext hi)

lemma step_lc (x : D.plaques.simple) : IsLocallyConstant (fun j => StepRep D j x) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro j
  filter_upwards [(smooth_lc D (D.plaques.launch x)).eventually_eq j] with i hi
  exact Subtype.ext (congrArg (fun z : D.plaques.weights => z.val) hi)

lemma full_complete : CompleteSpace (Canvas.full D).space :=
  D.plaques.simple.isClosed_topologicalClosure.completeSpace_coe

def eval (S : Submodule ℂ (BFun D.D)) (d : D.D) : S →ₗ[ℂ] ℂ :=
  ((evalCLM d).comp S.subtypeL).toLinearMap

lemma sep (S : Submodule ℂ (BFun D.D)) (z : S)
    (h : ∀ d, eval D S d z = 0) : z = 0 :=
  Subtype.ext (bfun_ext h)

variable {D} (C : Canvas D)

abbrev send := C.inc.toLinearMap.comp D.plaques.launch

lemma bound (j : R.J) (z : C.space) : ‖C.rep j z‖ ≤ ‖z‖ :=
  Plaques.norm_le (norm_nonneg _) fun d =>
    norm_apply_le z.val (MulOpposite.op (R.wtDiag j) • d)

lemma playable : Playable C.rep where
  bound := bound C
  orbit x := by
    rw [continuous_iff_continuousAt]
    intro j
    rw [Metric.continuousAt_iff']
    intro ε pos
    obtain ⟨y, hy⟩ := C.dense.exists_dist_lt x (half_pos pos)
    filter_upwards [(smooth_lc D y).eventually_eq j] with i hi
    have h (u : R.J) : dist (C.rep u x) (C.rep u (C.inc y)) < ε / 2 := by
      rw [dist_eq_norm, ← map_sub]
      rw [dist_eq_norm] at hy
      exact (bound ..).trans_lt hy
    refine (dist_triangle _ (C.rep i (C.inc y)) _).trans_lt ((add_lt_add (h i) ?_).trans_eq (add_halves ε))
    rw [C.rep_inc, hi, ← C.rep_inc, dist_comm]
    exact h j

lemma radio : Window.Radio (send C) (StepRep D) C.rep (eval D C.space) where
  toPlayable := playable C
  sep := sep D _
  test d := ((evalCLM d).comp C.space.subtypeL).continuous
  inj _ _ h := Subtype.ext (congrArg (fun z : C.space => z.val) h)
  smooth := step_lc D
  inter _ _ := rfl
  dense := (denseRange_inclusion_iff
    (D.plaques.simple_le_weights.trans C.min)).mpr C.max

end

open _root_.CategoryTheory AG Space Lightbox Classical

variable {R : Roster} (S : Shape R) (i : R.I)

abbrev screen : Window R.p R.k R.n R.E :=
  ⟨R.σ, (S.profile i).word, some S.auxiliary⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
  [Subsingleton R.I]
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
  [MarkProper R.p R.k R.n R.E] [Good (pt R.k)]
  (pk : Packs R) (rel : Relays S)

def openPacket (pk : Packs R) (a : ℕ) : CH (Packet S i a) ≃ₗ[ℚ] Bundle S i a :=
  (LinearEquiv.ofBijective _ (pk.bijective S i a)).symm

def sendOut (pk : Packs R) (ρ : R.J →* Module.End ℂ V) (a : ℕ) :
    CH (Packet S i a) →+ (V →ₗ[ℂ] Ray S i → MarkCH ρ (S.profile i).word) where
  toFun x := LinearMap.pi fun e => MarkCH.inject ρ (openPacket S i pk a x e)
  map_zero' := by ext v e; simp
  map_add' := by intros; ext v e; simp

lemma sendOut_cycle (ρ : R.J →* Module.End ℂ V) {a : ℕ}
    (x : Bundle S i a) (v : V) (e : Ray S i) :
    sendOut S i pk ρ a (cycle x) v e = MarkCH.inject ρ (x e) v := by
  change MarkCH.inject ρ (openPacket S i pk a ((openPacket S i pk a).symm x) e) v = _
  rw [LinearEquiv.apply_symm_apply]

include rel

omit [Subsingleton R.I] [MarkProper R.p R.k R.n R.E] [Good (pt R.k)] in
private lemma transport_assemble {a b : ℕ} (x : Bundle S i a) (g : R.J) (h : g.Allows a b) :
    assemble (fun e => (x e).post (bounded.translate _ h) rfl) =
      (assemble x).post (prod.map (bounded.translate _ h) (𝟙 S.auxiliary)) rfl := by
  change assemble _ = Op.postₗ (prod.map (bounded.translate _ h) (𝟙 S.auxiliary))
    (show _ = (Packet S i a).toPt from rfl) (assemble x)
  rw [assemble, assemble, LinearMap.sum_apply, LinearMap.sum_apply, map_sum]
  exact Finset.sum_congr rfl fun e _ => rel.transport (bounded.translate _ h) i e.exp (x e)

include pk

omit [Subsingleton R.I] [MarkProper R.p R.k R.n R.E] in
lemma push_cycle {a b : ℕ} (x : Bundle S i a) (g : R.J) (h : g.Allows a b) :
    push (prod.map (bounded.translate _ h) (𝟙 S.auxiliary)) (cycle x) =
      cycle (fun e => (x e).post (bounded.translate _ h) rfl) := by
  change push _ ((assemble x).eval _) = (assemble _).eval _
  have hb := (pk.proper S i b).rep
  erw [transport_assemble S i rel, Op.post_eval]
  · exact rel.proper_map _
  · exact hb

lemma covariant [ProperCancel (Space R.k)] (ρ : R.J →* Module.End ℂ V) :
    (screen S i).Covariant (fun g => ρ g) (sendOut S i pk ρ) := by
  intro a b g h z v
  obtain ⟨x, rfl⟩ := (pk.bijective S i a).surjective z
  change sendOut S i pk ρ b (push (prod.map (bounded.translate _ h) (𝟙 S.auxiliary))
    (cycle x)) (ρ g v) = sendOut S i pk ρ a (cycle x) v
  funext e
  rw [push_cycle S i pk rel, sendOut_cycle, sendOut_cycle]
  exact MarkCH.inject_translate ..

omit pk rel

variable [CycleAPI R.k] (hr : (screen S i).Ready) (D : Setting R)
  {μ : Measure R.J}
  [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure] [μ.IsMulRightInvariant]
  {a : ℕ} {I : Type*} [Fintype I]

include pk rel hr

theorem step
    (x : I → (Packet S i a).Pt) (w : I → D.plaques.simple)
    (cancel : ∀ j d, (screen S i).audible μ (fun g => StepRep D g)
      (eval D _) x w (x j) d = 0) :
    ∑ j, sendOut S i pk (StepRep D) a (cl _ (x j)) (w j) = 0 :=
  (covariant S i pk rel (StepRep D)).cancel hr
    (clear_smooth μ _ _ (step_lc D) (sep D _)) x w cancel

theorem approx
    (x : I → (Packet S i a).Pt) (w : I → (Canvas.full D).space)
    (cancel : ∀ j d, (screen S i).audible μ (fun g => (Canvas.full D).rep g)
      (eval D _) x w (x j) d = 0) :
    ∃ v : I → ℕ → D.plaques.simple,
      (∀ j, Tendsto (fun m => send (Canvas.full D) (v j m)) atTop (𝓝 (w j))) ∧
      ∀ m, ∑ j, sendOut S i pk (StepRep D) a (cl _ (x j)) (v j m) = 0 := by
  have := full_complete D
  exact (covariant S i pk rel (StepRep D)).radio hr (radio (Canvas.full D)) x w cancel

theorem full
    (x : I → (Packet S i a).Pt) (w : I → (Canvas.full D).space)
    (cancel : ∀ j d, (screen S i).audible μ (fun g => (Canvas.full D).rep g)
      (eval D _) x w (x j) d = 0)
    (ℓ : MarkCH (Canvas.full D).rep (S.profile i).word →ₗ[ℂ] ℂ)
    (h : ∀ b (z : S.Scroll i b), Continuous (ℓ ∘ₗ MarkCH.inject _ z))
    (e : Ray S i) :
    ℓ ((∑ j, sendOut S i pk (Canvas.full D).rep a (cl _ (x j)) (w j)) e) = 0 := by
  have := full_complete D
  have r := radio (Canvas.full D)
  exact (covariant S i pk rel (Canvas.full D).rep).quell hr
    (clear_continuous μ _ _ r.orbit r.test r.sep)
    x w cancel (ℓ ∘ₗ LinearMap.proj e) (fun z => h (room a a) (openPacket S i pk _ z e))

end OAI.NumberTheory.Langlands.LatticeModifications.Scansion.Broadcast
