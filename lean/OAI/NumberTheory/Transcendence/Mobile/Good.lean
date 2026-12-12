module

public import OAI.NumberTheory.Transcendence.Mobile.Scales
import OAI.NumberTheory.Transcendence.Arith.Scl

/-! # The good execution

At a good specialization the gate implements (possibly after changes
of basis, rank and small errors, and using a subset of the samples) a
well-conditioned demonstration, so is not down.

In the amplified variant the sample grid need not be well-conditioned
enough relative to the *ideal execution* precision. Instead we go
through the *localized* machine at much higher precision to clean the
labels and change the grid. Only then do we use the ideal execution,
at the new samples.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Mobile.Layout

open Matrix
open PolyAction MatrixApprox Compiler
open Real (exp log)

variable {e : Layout} [Big e] {w : e.WorldData} {G : Strategy e.setup}

section Demo

lemma demo_obstruction {A : e.FullMat ℂ}
    {X : e.Points} (hx : Lattice e.ℓ X) {pick : e.Idle × e.SubSamples ↪ e.Sector}
    (ha : ∀ i j, Reads (rectified A)ᵀ Mon.val Mon.val Mon.val Mon.val
      (pick (i,j)) (X (e.front j)))
    (hd : CloseDown G 0 0 (e.setup.threshold e.quota) A) : False := by
  have small : e.ℓ ≤ e.quota / e.k := by scl unfold [quota] only [e.ellScale]
  have width : (e.k:ℝ) * e.deg ≤ e.quota := by
    scl unfold [deg, Config.D, quota] only [e.bScale]
  exact hd.obstruction {
    y' := Mon.val
    y := Mon.val
    m' := Mon.val
    m := Mon.val
    states m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    memory m hm := ⟨⟨m,hm.trans e.degree_lt_edge.le⟩,rfl⟩
    J := e.SubSamples
    pick := pick
    inj := pick.injective
    sample _ := X ∘ e.front
    action := ha
    solves _ := (hx.solves e.degree_lt_edge).mono (by
      scl unfold [edge, quota] only [e.degree_lt_edge, e.bScale])
    size _ j l := ((hx.bound (e.front j)).mono small) l
    sufficient := e.quota_pos.le
    widths := ⟨e.deg,width,Mon.le,Mon.le⟩
    sectors := e.sectors_quota
    stateIn := e.Y_quota e.edge_le_deg
    stateOut := e.Y_quota le_rfl
    memIn := e.M_quota e.edge_le_deg
    memOut := e.M_quota le_rfl
  }

variable {f : Paths w} {M : Matrix e.B e.B ℂ} {v : e.Tray} {T : Finset e.SampleIdx}
  {X : e.Points}

lemma ideal_obstruction
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hd : CloseDown G 0 0 (e.goodPrec/4) ((v.ideal f M).full * mask T)) : False := by
  obtain ⟨pick,hp⟩ := hr.sends (f := f) ht
  refine demo_obstruction hx hp (hd.wear (Paths.output_tame f.valid)
    (Paths.encoder_tame f.valid).inv (by positivity) ?_)
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  scl unfold [Config.goodPrec, quota] only [e.threshold_le, e.dye_le hc, e.ellScale]

lemma Paths.dial_cap (f : Paths w) (hm : MatSmall e.ℓ M) : (f.dial M).Small e.cap :=
  (f.dial_small hm e.ell_pos.le).mono (by scl unfold [cap] only [e.ellScale, e.s_le_ell])

lemma ideal_bound (f : Paths w) (hm : MatSmall e.ℓ M)
    (hv : ∀ i, VecSmall e.cap (v.η i)) : (v.ideal f M).OpBound e.quota :=
  have hc : 5 * (e.s:ℝ) ≤ e.cap := by linarith [e.ell_le_cap, e.s_le_ell]
  Machine.Small.opBound ⟨hv, f.dial_cap hm,
    fun i a => (f.move_small i a).mono (e.toll_to_quota hc)⟩ le_rfl

lemma executed_obstruction {u} (hf : f.Simulated u)
    (hx : Lattice e.ℓ X) (hr : v.Realizes (w.P false) M X e.s)
    (ht : e.keep ⊆ T)
    (hm : MatSmall e.ℓ M) (hv : ∀ i, VecSmall e.cap (v.η i))
    {m : e.Machine ℂ}
    (hn : Machine.Approx e.dust e.goodPrec (v.actual w (f.dial M) u) m)
    (hd : CloseDown G 0 (2*e.chip) e.goodPrec (m.full * mask T)) : False := by
  have hp : 100 ≤ e.goodPrec := by scl unfold [Config.goodPrec] only [e.ellScale]
  have hc : e.gas e.quota ≤ e.goodPrec/4 := (e.gas_le le_rfl).trans (by
    scl unfold [Config.goodPrec, quota] only [e.ellScale])
  have ap : Machine.Approx (2*e.dust) (e.goodPrec-1) (v.ideal f M) m :=
    (v.approx_ideal hf M).symm.trans hn (two_mul _).ge (by linarith) (by linarith)
  have h : Near (2*e.chip) (-(e.goodPrec/2)) (v.ideal f M).full m.full :=
    ap.full (ideal_bound f hm hv) e.quota_pos.le
      (by rw [chip, mul_left_comm]) (by linarith) (by linarith)
  exact ideal_obstruction hx hr ht
    (hd.near (near_mask h.symm T) (zero_add _).le (by linarith) (by linarith))

end Demo

variable {z : e.SampleData}

/-- One complex specialization defeating the down predicate. -/
def Victory (G : Strategy e.setup) (w : e.WorldData) (z : e.SampleData) : Prop :=
  ∃ u y ctl, ¬ Down G 0 (4*e.chip) (load w z refHom u y ctl).full

lemma victory (G : Strategy e.setup) (hw : w.Valid) (h : w.Good) (hz : z.Good (w.P false)) :
    Victory G w z := by
  obtain ⟨T,p,u,h⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw (show w.GoodAt u from ⟨T,p,h⟩)
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hl : Lattice e.ℓ X :=
    ⟨grid, fun b => ⟨e.ell_pos.le, hg b, hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M X e.s :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  refine executed_obstruction hf hl hr (Finset.subset_univ _) hm hv
    (fun _ => (Near.refl _ _).mono e.dust_nonneg le_rfl) (G := G) ?_
  rw [mask_univ, Matrix.mul_one]
  exact (hd.mono le_rfl (by linarith [e.chip_nonneg])).close _

/-! ## Amplification -/

variable {F U : ℝ}

lemma Tray.clean_bound {M} (hw : w.Valid) (hm : GLBound (B := e.B) (K := ℂ) e.ℓ M)
    {Y} (hy : Lattice e.ℓ Y) (i) :
    VecSmall e.cap ((Tray.clean (w.P false) M Y).η i) :=
  ((hy.bound i).gsmul ((hw.P_bound false).mul hm.inv)).mono
    (by scl unfold [cap] only [e.ellScale, e.log_cardB, e.s_le_ell])

lemma amplify_obstruction (h : e.ValidAmp F U)
    {v : e.Tray} {u} {f : Paths w} (hf : f.Simulated u)
    (hloc : w.LocalAt u F ((e.k:ℝ)^100*U))
    {M : GL e.B ℂ} (hm : GLBound e.ℓ M)
    {X} (hx : Lattice U X)
    (hr : v.Realizes (w.P false) M.val X (-100 * F))
    (hb : (v.actual w (f.dial M.val) u).OpBound U)
    (hd : Down G 0 (4*e.chip) (v.actual w (f.dial M.val) u).full) : False := by
  have hq : e.quota ≤ U := e.quota_le_goodPrec.trans h.ample
  have hell : e.ℓ ≤ U := (show e.ℓ ≤ e.quota by scl unfold [quota] only [e.ellScale]).trans hq
  have hU : 1 ≤ U := e.ellScale.2.2.trans hell
  let ctl := f.dial M.val
  obtain ⟨g,hg⟩ := Tray.find_net f.valid (by scl only [e.large, h.frame]) hloc
  -- Localize at high precision.
  have h1 : CloseDown G 0 (3*e.chip) ((e.k:ℝ)^80*U) (v.localized g ctl).full := by
    refine hd.near ((hg v ctl).full hb (by linarith only [hU]) le_rfl ?_ ?_) ?_
    · scl only [hU]
    · scl only [e.kScale, hU, e.gas_le hq]
    · unfold chip; exact le_of_eq (by ring)
  -- Nudge to zero labels.
  let v' := Tray.clean (w.P false) M
  have h2 : CloseDown G 0 (2*e.chip) ((e.k:ℝ)^60*U) ((v' X).localized g ctl).full := by
    obtain ⟨d,hd',he⟩ := hr.clean
    obtain ⟨_,ht,hchange⟩ := v.localized_nudge g ctl hd' (by scl only [e.large, h.frame])
    rw [he] at hchange
    refine h1.push ht le_rfl hchange ?_ ?_
    · unfold chip; exact le_of_eq (by ring)
    · scl only [e.kScale, hU, (e.dye_le e.cap_pos.le).trans hq]
  -- Resample.
  obtain ⟨Y,hy⟩ : ∃ Y : e.Points, Lattice e.ℓ Y := by
    obtain ⟨Y,hy⟩ := Lattice.exists_standard e
    exact ⟨Y,hy.mono (by scl unfold [deg, Config.D] only [e.bScale, e.valid.ell_ge])⟩
  have h3 : CloseDown G 0 (2*e.chip) e.goodPrec (((v' Y).localized g ctl).full * mask e.keep) := by
    obtain ⟨_,_,hl,hr,hrows⟩ := (Tray.clean_slices (w.P false) M g ctl).mix hU hx (hy.mono hell)
    refine h2.mix hl hr hrows ?_
    scl unfold [deg, Config.D] only [e.bScale, hU, h.ample, e.bits_le_quota.trans hq]
  -- Return to ordinary precision.
  have hback := (hg (v' Y) ctl).mono le_rfl
    (show e.goodPrec ≤ _ by scl only [e.kScale, hU, h.ample])
  exact executed_obstruction hf hy (Tray.clean_realizes ..) (Finset.Subset.refl _) hm.mat
    (Tray.clean_bound f.valid hm hy) hback h3

lemma victory_amp (G : Strategy e.setup) (ha : e.ValidAmp F U) (hw : w.Valid)
    (h : w.GoodAmp F U) (hz : z.GoodAmp (w.P false) F U) : Victory G w z := by
  obtain ⟨u,h,hu,hloc⟩ := h
  obtain ⟨f,hf⟩ := Paths.exists_simulated hw h
  obtain ⟨y,x,M,grid,hy,hx,hb,hm,he,hg,hsep⟩ := hz
  refine ⟨u,y,f.dial M.val, fun hd => ?_⟩
  let v : e.Tray := ⟨z.label,z.atPlace refHom y⟩
  let X : e.Points := fun i b => grid b (i b)
  have hq : e.quota ≤ U := e.quota_le_goodPrec.trans ha.ample
  have hell : e.ℓ ≤ U := (show e.ℓ ≤ e.quota by scl unfold [quota] only [e.ellScale]).trans hq
  have hl : Lattice U X :=
    ⟨grid, fun b => ⟨e.ell_pos.le.trans hell,
      fun j => (hg b j).trans (Real.exp_le_exp.mpr hell), hsep b⟩, rfl⟩
  have hr : v.Realizes (w.P false) M.val X (-100 * F) :=
    ⟨x,hx,hb, fun i => funext (he i)⟩
  have hv (i) : VecSmall e.cap (v.η i) := VecSmall.mono (hy i) e.ell_le_cap
  exact amplify_obstruction ha hf hloc hm hl hr
    (Machine.Small.opBound ⟨hv,f.dial_cap hm.mat,hu⟩ hq) hd

end OAI.NumberTheory.Transcendence.Mobile.Layout
