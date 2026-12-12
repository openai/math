module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Recovery
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.BoardOps
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.WideMesh
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.InnovationProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayProof
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.HodgeCoefficientsOps
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.ArchimedeanSpecialization
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayCertificateOps

/-!
# Two-circle recovery: meet volume

Reuses the closely related *OAI.NumberTheory.Transcendence.PeriodRelations* Winding arguments. Wide is our
link to those arguments (see there re adaptation and ports).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open scoped OAI.Analysis.Harmonic
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit ShiftedLattice CAT Window Metric Filter Topology
open SurfaceEnergy.JetCost Pitch.Stock Winding

variable [InterpolationSystem] {ι : Type} {F : Pod ι} {c : Pitch F} {s : c.Stock}
variable {X : Safe F.C.mood}
variable {S L R : ℝ} {G : ℂ → s.P X} {D : s.P X}

section
variable [Mask.Full c.m]
variable {ρ : ℂ}

omit [InterpolationSystem] in
lemma maps_scale (h : ‖ρ‖ < R) : Set.MapsTo (ρ * ·) (closedBall 0 1) (ball 0 R) := by
  intro z hz
  simpa only [mem_ball_zero_iff, norm_mul] using
    ((mul_le_of_le_one_right (norm_nonneg ρ) (mem_closedBall_zero_iff.mp hz)).trans_lt h)

public lemma DiskInput.approx [Whole.Sidecar] (axes : HasAxes c.l.Radius)
    (g : DiskInput S L R G D) (h : 0 < L * R) : GustPad S L R G D := by
  intro ρ hρ ε he
  have k := g.holo.comp (by fun_prop) (by fun_prop) (maps_scale hρ)
  obtain ⟨t,v,d,_,a,hd,_,c,s⟩ :=
    (Whole.Sidecar.law axes .nil k (lt_min he h)).strip D fun z =>
      g.strip _ (maps_scale hρ (by simp))
  exact ⟨t,v,d,(fun z hz => ⟨(a z hz).1, (a z hz).2.trans (min_le_left ..)⟩),
    hd, c.trans (min_le_left ..), fun z hz =>
      (s z hz).mono (by rw [two_mul]; exact add_le_add le_rfl (min_le_right ..))⟩

variable {d : ℝ}

-- Here through volume adapting Winding.mean_disk
public lemma DiskInput.slice (g : DiskInput S L R G D) (h : radius d < Real.exp (-4 * S / 5)) :
    Continuous (sliceAt G d) := by
  refine g.holo.continuousOn.comp_continuous
    (show Continuous (clipPoint d) from continuous_const.mul continuous_subtype_val) ?_
  intro z
  rwa [mem_ball_zero_iff,norm_clipPoint]

public lemma DiskInput.volume (g : DiskInput S L R G D) (h : radius d < Real.exp (-4 * S / 5)) :
    (∫ z, vol (sliceAt G d z) ∂OAI.Analysis.Harmonic.circleMeasure) = vol (G 0) := by
  let u : C(Circle,s.P X) := ⟨_,g.slice h⟩
  have k : ‖(radius d : ℂ)‖ < _ :=
    (Complex.norm_of_nonneg (Real.exp_nonneg _)).trans_lt h
  refine (vol_wCenter u).symm.trans ?_
  rw [g.holo.center _ ⟨by fun_prop, by fun_prop⟩ (maps_scale k) u (fun _ => rfl),mul_zero]

end

namespace Board

variable {w : Board ι} {τ : ι → Circle}
variable {d : ℝ} {y : s.P (w.Belt F ◇ X)}

lemma Captures.rotates (h : w.Captures G d τ y) :
    ArrayOf (w.Belt F)
      (pick F.b.U w.all (fun _ l => sample l)
        (fun z => sliceAt G d (limUnder F.b.U τ * z))) y := by
  unfold Captures at h
  have ht : Tendsto τ F.b.U (𝓝 (limUnder F.b.U τ)) := (F.b.U.map τ).le_nhds_lim
  convert h using 1
  funext l
  exact congrArg (sliceAt G d) (tendsto_nhds_unique (ht.mul (phase_tendsto F.b.U l))
    (F.b.U.map _).le_nhds_lim)

open MeasureTheory

public lemma Captures.values (h : w.Captures G d τ y) (hg : Continuous (sliceAt G d))
    (hc : Batch.Cheap F.W.toPace w.all) (hn : Tendsto w.N F.b.U atTop) :
    vol y = ∫ z, vol (sliceAt G d z) ∂OAI.Analysis.Harmonic.circleMeasure ∧
    dist y (s.copies _ (G 0)) ^ 2 = ∫ z, dist (sliceAt G d z) (G 0)^2 ∂OAI.Analysis.Harmonic.circleMeasure := by
  let θ := limUnder F.b.U τ
  have law := compactArrayLaws (s := s) (A := w.Belt F) (X := X) (fun _ l => sample l) hc
  have f : Continuous (fun z => sliceAt G d (θ*z)) :=
    hg.comp (continuous_const.mul continuous_id)
  have avg {g : Circle → ℝ} (k : Continuous g) :
      Tendsto (fun i => (∑ l : w.Belt F i, g (θ * sample l)) / (w.Belt F).dim i) F.b.U
        (𝓝 (∫ z, g z ∂OAI.Analysis.Harmonic.circleMeasure)) := by
    rw [← integral_mul_left_eq_self g θ]
    refine ((sample_mean (k.comp (continuous_const.mul continuous_id))).comp hn).congr
      fun i => ?_
    rw [show (w.Belt F).dim i = w.N i from rack_dim ..]; rfl
  refine ⟨tendsto_nhds_unique (law.volume f h.rotates) (avg (g := fun z => vol (sliceAt G d z))
    (continuous_vol.comp hg)), ?_⟩
  exact tendsto_nhds_unique (law.metric f (g := fun _ => G 0) continuous_const
    h.rotates (ArrayOf.copies _ (G 0)))
    (avg (g := fun z => dist (sliceAt G d z) (G 0) ^ 2) ((hg.dist continuous_const).pow _))

public lemma exists_capture (hg : Continuous (sliceAt G d))
    (hc : Batch.Cheap F.W.toPace w.all) (τ : ι → Circle) :
    ∃ y, w.Captures G d τ y :=
  (compactArrayLaws _ hc).exists_array _ hg

end Board

/-! ## One Vane -/

lemma box_of {v : Vane F.s F.p X} {d : Hall F.C X}
    (h : ∀ z, Through z → Strip (v.out z) d (2*L)) :
    Box v.pad d.toCell L := by
  intro z hz
  rw [← v.agrees hz, strip_iff, Zone.call_toCell, Zone.call_toCell, ← strip_iff]
  exact h z hz

namespace Board

variable (w : Board ι)

lemma feed_stage (hc : Batch.Cheap F.W.toPace w.all)
    (v : Vane F.s F.p X) {z : ι → ℂ} (hz : Live z) :
    ∃ y : Hall F.C (w.Belt F ◇ X),
      Pushes (motif w.N v.pad.x) y.toCell
        (fun i => OAI.Analysis.MatrixNorm.rowBlockDiagonal fun j => v.pad.mat i (z i * sample j)) ∧
      StageSpool (w.Belt F) (fun l => v.out (fieldSample z l)) y ∧
      run (X := Cell F.W) (dftGate w.N ⨷ (idG : X.post ⇝ _)) y.toCell =
        feed w.N v.pad z := by
  let M i (l : Fin (w.N i)) := v.pad.mat i (z i * sample l)
  let x := hallO F.C (w.Belt F) ⊠ v.source
  have xe : x.toCell = motif w.N v.pad.x := by
    unfold x
    rw [Zone.toCell_pack, Zone.toCell_hallO, v.source_eq]
  have b := boundedSurj_block (w := F.W.thermalScale) (J := w.all)
    (X := v.pad.src) (Y := X) (M := M) (B := v.pad.cost)
    (fun l => v.pad.boundedSurj _ (hz.fieldSample w.N l))
  obtain ⟨y,g⟩ := BoundedSurj.exists_push (Y := (w.Belt F ◇ X).post) b x.toCell
  obtain ⟨y,rfl⟩ := (Zone.mem_range_toCell (A := w.Belt F ◇ X)).mpr
    (Room.Cured.of_pushes x.cured g)
  rw [xe] at g
  have sp := (spool_const w.all v.pad.x).pushes M
    (fun l => v.pad.pushes _ (hz.fieldSample w.N l)) g
  refine ⟨y,g,?_,?_⟩
  · unfold StageSpool
    rw [show (fun l => (v.out (fieldSample z l)).toCell) = _ from
      funext (fun l => v.agrees (hz.fieldSample w.N l))]
    exact sp
  · rw [sp.table.unique (feed_grid w.N v.pad hz) hc]
    let g := dftGate w.N ⨷ (idG : X.post ⇝ _)
    have hk := (Cell.pushes_run (idftG w.N _) (feed w.N v.pad z)).unique
      (Cell.pushes_run (W := F.W) (invG g) _)
    rw [hk]
    exact run_inv' g _

/-- RMS window distance to constant. -/
@[expose] public def error (y : s.P (w.Belt F ◇ X)) (x : s.P X) :=
  rms (fun p => dist (w.I p y) (s.copies _ x))

public lemma error_array (y z : s.P (w.Belt F ◇ X)) (x : s.P X) :
    w.error y x ≤ dist y z + w.error z x := by
  refine le_trans ?_ ((rms_add (fun p => dist (w.I p y) (w.I p z)) _).trans
    (add_le_add (Real.sqrt_le_iff.mpr ⟨dist_nonneg,w.I_dist y z⟩) (le_refl (w.error z x))))
  exact rms_mono (fun _ => dist_nonneg) fun p => dist_triangle ..

variable {w}
variable {δ u r d : ℝ}
variable {τ : ι → Circle} {y : s.P (w.Belt F ◇ X)}

lemma Captures.land (hc : Batch.Cheap F.W.toPace w.all) (h : w.Captures G d τ y)
    {t : s.Tray} {v : Vane F.s F.p (X ◇ t.reg)}
    (a : Whole.Approximates (t := t) v (fun z => G (radius r * z)) δ)
    {o : Cell F.W (X ◇ t.reg).post} (box : Box v.pad o L)
    (e : d = r + u) (hu : 0 < u)
    {q B} (b : CircleBounds.Lens w (s := s) (X := X) (CircleBounds.ringPoint u τ) q B)
    {p : Fin w.P} (safe : SafeTail F.W.thermalScale w.m L u p) :
    ∃ j : Hall F.C (w.Rack F ◇ X ◇ t.reg),
      dist (B (w.I p y)) (s.bends t j) ≤ √w.P * δ ∧ Lands v.pad j.toCell := by
  let z := clipPoint u ∘ τ
  have hz : Look u z := ⟨hu, fun _ => norm_clipPoint _⟩
  let x l := v.out (fieldSample (n := w.N) z l)
  obtain ⟨y',-,st,en⟩ := feed_stage w hc v hz.live
  have strict : Strict (w.Belt F) (fun l => s.place t (x l)) (s.bends t y') :=
    ⟨t,x,y',st,rfl,rfl⟩
  have da : dist y (s.bends t y') ≤ δ := by
    refine (arrayLaws _ _ _ hc).dist_le h (Hull.of strict) (fun l => ?_)
    rw [dist_comm,pick,sliceAt]
    let p i := τ i * sample (l i)
    have k : Tendsto p F.b.U (𝓝 (limUnder F.b.U p)) := (F.b.U.map p).le_nhds_lim
    obtain ⟨h,f⟩ := a (fieldSample z l) (hz.live.fieldSample w.N l)
    have hi : Tendsto (fun i => radius r * fieldSample z l i) F.b.U
        (𝓝 (clipPoint d (limUnder F.b.U p))) := by
      have ct : Continuous (clipPoint d) := continuous_const.mul continuous_subtype_val
      refine ((ct.tendsto _).comp k).congr (fun i => ?_)
      simp [p,clipPoint,e,radius,phases,mul_left_comm,Real.exp_add,mul_assoc,fieldSample,z]
    beta_reduce at f
    rw [tendsto_nhds_unique (h.const_mul (radius r : ℂ)) hi] at f
    exact f
  obtain ⟨i,ei,ci⟩ := w.I_bends_cell p t y'
  obtain ⟨j,ej,cj⟩ := b.pins t i
  refine ⟨j,?_,?_⟩
  · rw [← ej, ← ei, b.isometry.dist_eq]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left da (Real.sqrt_nonneg _))
    rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, Real.sq_sqrt (by positivity)]
    refine (Finset.single_le_sum (f := fun p => dist (w.I p y) (w.I p (s.bends t y'))^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ p)).trans ?_
    exact (div_le_iff₀' (Nat.cast_pos.mpr (NeZero.pos w.P))).mp (w.I_dist ..)
  · rw [en] at ci
    rw [ci] at cj
    exact lands_of_twist hz.live hz.ne_zero (FourierGates.scan_triangle safe box hc hz) cj.sends

lemma center_of_lands {t : s.Tray} (v : Vane F.s F.p (X ◇ t.reg))
    {y : Hall F.C (w.Rack F ◇ X ◇ t.reg)} (h : Lands v.pad y.toCell) :
    vol (s.place t (v.out 0)) ≤ vol (s.bends t y) := by
  rw [(bills_place t).price_zero, (bills_bends t).price_zero,
    ← Zone.vol_toCell, v.agrees live_zero, ← Zone.vol_toCell]
  let a := motif w.m (v.pad 0)
  let : TopologicalLattice (Cell F.W (w.Rack F ◇ X ◇ t.reg).post) :=
    ShiftedLattice.topologicalLattice
  have k : Tendsto (fun r => y.toCell ⊔ clip y.toCell a r) atTop (𝓝 y.toCell) := by
    simpa only [sup_idem] using
      (tendsto_const_nhds (x := y.toCell)).sup_nhds (tendsto_clip y.toCell a)
  apply ge_of_tendsto ((continuous_vol.tendsto _).comp k)
  filter_upwards [eventually_ge_atTop 0] with r hr
  have k' : Lands v.pad (y.toCell ⊔ clip y.toCell a r) := Sends.post h le_sup_left
  have j := k'.volume ((clip_strip _ a hr).lower.trans le_sup_right)
  rwa [vol_motif] at j

open CircleBounds

public lemma meet_floor [Mask.Full c.m] {T : ℝ} (pad : GustPad S L R G D)
    (hc : Batch.Cheap F.W.toPace w.all)
    (hr : 4*S/5 < r) (hs : r < S) (ht : r < T)
    {τ₁ τ₂ y₁ y₂} (h₁ : w.Captures G S τ₁ y₁) (h₂ : w.Captures G T τ₂ y₂)
    {q₁ q₂ : ℝ} {B₁ B₂ : Point w s X → Point w s X}
    (b₁ : Lens w (ringPoint (S-r) τ₁) q₁ B₁)
    (b₂ : Lens w (ringPoint (T-r) τ₂) q₂ B₂)
    {p : Fin w.P}
    (s₁ : SafeTail F.W.thermalScale w.m (L*R) (S-r) p)
    (s₂ : SafeTail F.W.thermalScale w.m (L*R) (T-r) p) :
    vol (G 0) ≤ vol (B₁ (w.I p y₁) ⊓ B₂ (w.I p y₂)) := by
  let x₁ := B₁ (w.I p y₁)
  let x₂ := B₂ (w.I p y₂)
  let z := vol (x₁ ⊓ x₂)
  suffices k : ∀ δ > 0, vol (G 0) ≤ z + δ + 2 * (√w.P * δ) by
    have ct : Continuous (fun δ => z + δ + 2 * (√w.P * δ)) := by fun_prop
    simpa using ge_of_tendsto (ct.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (mem_of_superset self_mem_nhdsWithin (fun _ h => k _ h))
  intro δ hd
  obtain ⟨t,v,o,a,_,_,b⟩ := pad (radius r)
    ((Complex.norm_of_nonneg (Real.exp_nonneg _)).trans_lt (Real.exp_lt_exp.mpr (by linarith)))
    δ hd
  have box : Box v.pad o.toCell (L*R) := box_of b
  obtain ⟨j,dj,hj⟩ := h₁.land hc a box (by ring) (sub_pos.mpr hs) b₁ s₁
  obtain ⟨j',dj',hj'⟩ := h₂.land hc a box (by ring) (sub_pos.mpr ht) b₂ s₂
  have meet : vol (s.place t (v.out 0)) ≤ vol (s.bends t j ⊓ s.bends t j') := by
    rw [← (bills_bends t).lift_inf]
    apply center_of_lands
    rw [Zone.toCell_inf]
    exact hj.inf hj'
  obtain ⟨h,f⟩ := a 0 live_zero
  beta_reduce at f
  rw [tendsto_nhds_unique h (tendsto_const_nhds (x := (0 : ℂ))),mul_zero] at f
  have close := (abs_vol_sub_vol (x₁ ⊓ x₂) _).trans
    ((dist_inf_le ..).trans (add_le_add dj dj'))
  unfold z
  linear_combination meet + neg_le_of_abs_le ((abs_vol_sub_vol ..).trans f) +
    neg_le_of_abs_le close

end Board

/-! ## Window volume and support -/

namespace Board

variable (w : Board ι)

-- Compare IrisProof (calls, distance)
public lemma partition (x : s.P (w.Belt F ◇ X)) :
    ∑ p, vol (w.I p x) = w.P * vol x :=
  w.flag.vol_sum x

variable {w}

public lemma Captures.span [Mask.Full c.m] (g : DiskInput S L R G D)
    {d : ℝ} (hd : radius d < Real.exp (-4*S/5)) (hc : Batch.Cheap F.W.toPace w.all)
    {τ y} (h : w.Captures G d τ y) (p) :
    Strip (w.I p y) (s.copies _ (G 0)) (2*(L*R)) := by
  let law := arrayLaws s (w.Belt F) X hc
  have k z : Strip (sliceAt G d z) (G 0) (2*(L*R)) := by
    rw [two_mul]
    exact (g.strip (clipPoint d z)
      (mem_ball_zero_iff.mpr ((norm_clipPoint _).trans_lt hd))).trans
        (g.strip _ (mem_ball_self (Real.exp_pos _))).symm
  have j : Strip y (s.copies _ (G 0)) (2*(L*R)) :=
    ⟨law.le h (law.shift _ (law.copies _)) (fun _ => (k _).1),
      law.le (law.copies _) (law.shift _ h) (fun _ => (k _).2)⟩
  rw [← w.I_copies p]
  exact w.flag.strip j p

public lemma rack_vol (w : Board ι) (x : s.P X) : vol (s.copies (w.Rack F) x) = vol x := by
  rw [copies, ((table F.C c.l).bills_gate _).price_zero,
    ((table F.C c.l).bills_adjoin _).price, AuxiliaryCompletion.vol_o, add_zero]

end Board

/-! ## Receipt for the preview -/

omit [InterpolationSystem] in
lemma Covered.safe {w : Board ι} {u B : ℝ} {p : Fin w.P} (h : Covered F w u B p) :
    SafeTail F.W.thermalScale w.m B u p := by
  intro b hb
  have tend : Tendsto (fun i => F.b.t i * u) F.b.U (𝓝 0) := by
    simpa using F.b.t_zero.mul_const u
  change ∀ᶠ i in F.b.U, b ≤ F.b.t i * _
  filter_upwards [h, tend.eventually_le_const (sub_pos.mpr hb)] with i hi tiny
  rw [Board.N,Nat.cast_mul] at hi
  linear_combination hi + tiny

omit [InterpolationSystem] in
public theorem absorb : Absorb := by
  intro _ ι F w cheap X v d D box u hu z hz
  have k : Look u z := ⟨hu,hz⟩
  obtain ⟨y, push, -, e⟩ := w.feed_stage cheap v k.live
  refine ⟨y,push,?_⟩
  rw [e]
  exact ⟨feed_pushes _ _ k.live, fun _ covered =>
    feed_kept covered.safe (box_of box) cheap k⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
