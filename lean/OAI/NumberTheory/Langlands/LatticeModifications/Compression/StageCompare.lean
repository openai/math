module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Trials
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.WarpTransfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.StagePerturb

/-!
# Two finite stages

For any stages (possibly non-full) over nearly identical data and sufficiently
accurate in box size, readouts are close. First, if the matrix comparing them
is gentle for the source box, use a common refinement and apply the change
of message estimate there. In general, to make the change gentle, first
resize the source box. This gives a sixth-root modulus for linear change
plus explicit box errors (a sixteenth-root bound suffices).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression

open EN _root_.Filter

variable {ι B B' : Type} [Fintype ι] [AddCommGroup B] [AddCommGroup B']
  {L : V ι ≃ₗ[ℝ] V ι} {e : B ≃+ B'}
  {H : Geo finiteKit} {M : Lab finiteKit} {D : ALab finiteKit}
  {J : Mark ι B D} {w ε T : ℝ} {x : State H D.lab}
  {Z : Type} [MetricSpace Z] (p : Probe H T M Z)
  {m : Msg ι B M} {n : Msg ι B' M}
  {s : Stage ι B} {t : Stage ι B'}

namespace Stage.Valid

private lemma self_tile [ReadingComparisonResults]
    (hs : s.Valid m J) (ok : OK w m J T x) (hp : 0 ≤ ε) (hu : ε ≤ 1) (hb : s.b.Good ε)
    {f : Stage ι B} (hf : f.Base m J) (full : f.Full m.σ)
    (ht : Tiling m.σ (.refl ..) s.b f.b) :
    dist (p.read (f.input m J T x)) (p.read (s.input m J T x)) ≤
      640 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w := by
  have he : m.push (.refl ..) (.refl _) = m := rfl
  simpa only [he, Mark.push_refl] using
    tiling_read (e:=.refl B) p ok.good ok.mark ok.caps hs
      (by rwa [he, Mark.push_refl]) full ht (Gentle.refl _ hp hu hb)

variable [Finite B] [Finite B']

lemma ev_base (hs : s.Valid m J) (hm : m.Valid) (hv : J.Valid) :
    ∀ᶠ d in abundant, ∀ᶠ n in abundant, ∃ a, Base ⟨a, homBox ι d n⟩ m J ∧
      Full ⟨a, homBox ι d n⟩ m.σ := by
  have h := ev_stage hm hv ((ev_grain m.σ s.b).mono fun _ hg =>
    ⟨hs.covers.le.trans (grid_le hg), fun v => grid_le hg (hs.mem v)⟩)
  exact h.mono fun _ hd => hd.mono fun _ ⟨a, ha, hs, hf⟩ => ⟨a, ⟨hs, ha⟩, hf⟩

lemma compare [ReadingComparisonResults] (hs : s.Valid m J)
    (ht : t.Valid n (J.push L e)) (ok : OK w m J T x)
    (gentle : Gentle m.σ L s.b ε) (hb : t.b.Good ε)
    (σ : n.σ = m.σ) (u : n.smooth = m.smooth)
    (tag : ∀ v, (n.m v).2 = e (m.m v).2)
    (err : ∀ v, ‖scaled m.σ ((n.m v).1 - L (m.m v).1)‖ ≤ 8 * ε) :
    dist (p.read (s.input m J T x)) (p.read (t.input n (J.push L e) T x)) ≤
      1536 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w := by
  have ok' : OK w n (J.push L e) T x :=
    ⟨ok.good, ⟨σ.symm ▸ ok.msg.pos, u.symm ▸ ok.msg.fair⟩, ok.mark.push .., ok.caps⟩
  have := ok.mark.lattice
  obtain ⟨d, ⟨h₀, h₁⟩, h₂⟩ := (((ht.ev_base ok'.msg ok'.mark).and
    (ev_tiling_pair ok.msg.pos hs.covers.le (σ ▸ ht.covers.le))).and
      (ev_tiling ok'.msg.pos t.b)).exists
  obtain ⟨n₀, ⟨⟨a, hf, full⟩, til⟩, til'⟩ := ((h₀.and h₁).and h₂).exists
  let f : Stage ι B' := ⟨a, homBox ι d n₀⟩
  have le := grid_push_le e til.mesh
  have hf' : f.Base (m.push L e) (J.push L e) := by
    have hh (v) : move L e (m.m v) ∈ f.ground n := by
      unfold ground;rw [σ]; exact le ((ML.move_mem_push ..).mpr (hs.mem v))
    refine ⟨hf.also σ.symm u.symm hh, ?_⟩
    change f.a.Models _ (grid (f.b.mesh m.σ) B')
    rw [←σ]
    exact hf.model

  have h₁ := tiling_read p ok.good ok.mark ok.caps hs hf' (σ ▸ full) til gentle
  have h₂ := ht.self_tile p ok' gentle.pos gentle.small hb hf full til'
  have h₃ := hf'.message hf.toValid (σ ▸ full) p ok'.good ok'.mark ok'.caps ok.msg.pos
    σ u tag (FinLaw.expect_le _ (fun v _ => err v))
  rw [Real.mul_rpow (by norm_num) gentle.pos, show (8:ℝ) ^ (1 / 3:ℝ) = 2 by
    rw [show (8:ℝ)=2 ^ (3:ℕ) by norm_num, ←Real.rpow_natCast_mul (by norm_num)]
    norm_num] at h₃
  rw [dist_comm] at h₁ h₃
  exact (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add h₁ h₃) h₂).trans
    (le_of_eq (by ring)))


variable [ReadingComparisonResults]

lemma change_stage (hs : s.Valid m J) (ok : OK w m J T x)
    (hp : 0 ≤ ε) (hu : ε ≤ 1) (hb : s.b.Good ε)
    {f : Stage ι B} (hf : f.Valid m J) (hb' : f.b.Good ε) :
    dist (p.read (s.input m J T x)) (p.read (f.input m J T x)) ≤
      1536 * dimCost ι * ε ^ (1 / 3:ℝ) * T * √w := by
  simpa only [Mark.push_refl] using hs.compare (e:=.refl B) (n:=m) p
    (by rwa [Mark.push_refl]) ok (Gentle.refl _ hp hu hb) hb' rfl rfl (fun _ => rfl)
    (fun _ => by simpa using (show 0 ≤ 8 * ε by positivity))

lemma transport (hs : s.Valid m J)
    (ht : t.Valid n (J.push L e)) (ok : OK w m J T x)
    (hp : 0 < ε) (hu : ε ≤ 1) (hb : s.b.Good ε) (hb' : t.b.Good ε)
    (near : NearId m.σ L (4 * ε)) (back : NearId m.σ L.symm (4 * ε))
    (σ : n.σ = m.σ) (u : n.smooth = m.smooth)
    (tag : ∀ v, (n.m v).2 = e (m.m v).2)
    (err : ∀ v, ‖scaled m.σ ((n.m v).1 - L (m.m v).1)‖ ≤ 8 * ε) :
    dist (p.read (s.input m J T x)) (p.read (t.input n (J.push L e) T x)) ≤
      3072 * dimCost ι * ε ^ (1 / 16:ℝ) * T * √w := by
  let r := √ε
  have hr : 0 < r := by unfold r; positivity
  have hr₂ : r ^ 2 = ε := Real.sq_sqrt hp.le
  have hr' : r ≤ 1 := Real.sqrt_le_one.mpr hu
  have hr₁ : ε ≤ r := by nlinarith
  let n₀ : ℕ+ := ⟨⌈1 / r⌉₊, Nat.ceil_pos.mpr (by positivity)⟩
  let f : Stage ι B := ⟨s.a, fun i => {s.b i with bins := n₀}⟩
  have hf : f.Valid m J := ⟨hs.covers, hs.supports, hs.mem⟩
  have gentle : Gentle m.σ L f.b r := by
    refine ⟨hr.le, hr', ?_, near.mono (by gcongr), back.mono (by gcongr), ?_⟩
    · exact fun i => ⟨(div_le_iff₀' hr).mp (Nat.le_ceil _), ((hb.mono hr₁) i).2⟩
    · intro z
      have hpt := inside.scaled_le ok.msg.pos
        (by positivity : (0:ℝ) ≤ n₀.val) (fun _ => le_rfl)
        (f.b.point_inside ok.msg.pos z)
      have hn : (n₀.val:ℝ) < 1 / r + 1 := Nat.ceil_lt_add_one (by positivity)
      have le : (n₀.val:ℝ) ≤ 2 / r := by
        apply hn.le.trans; field_simp; linarith
      refine (near _).trans ((mul_le_mul_of_nonneg_left (hpt.trans le) (by positivity)).trans ?_)
      rw [←hr₂]; field_simp; norm_num
  have h₁ := hs.change_stage p ok hr.le hr' (hb.mono hr₁) hf gentle.source
  have h₂ := hf.compare p ht ok gentle (hb'.mono hr₁) σ u tag
    (fun v => (err v).trans (by gcongr))
  refine (dist_triangle ..).trans ((add_le_add h₁ h₂).trans ?_)
  rw [←add_mul, ←add_mul, ←add_mul, ←add_mul]
  have := ok.nonneg
  unfold dimCost
  gcongr
  · norm_num
  · rw [show r=ε ^ (1 / 2:ℝ) from Real.sqrt_eq_rpow _, ←Real.rpow_mul hp.le]
    exact Real.rpow_le_rpow_of_exponent_ge hp hu (by norm_num)

end Stage.Valid

/-- Data representing an approximate reading from a stage over a
possibly different tag group. -/
structure Portrait (m : Msg ι B M) (J : Mark ι B D) (ε : ℝ)
    (L : V ι ≃ₗ[ℝ] V ι) (e : B ≃+ B') (n : Msg ι B' M) (t : Stage ι B') : Prop where
  near : NearId m.σ L (2 * ε)
  back : NearId m.σ L.symm (3 * ε)
  σ : n.σ = m.σ
  u : n.smooth = m.smooth
  tag : ∀ v, (n.m v).2 = e (m.m v).2
  err : ∀ v, ‖scaled m.σ ((n.m v).1 - L (m.m v).1)‖ ≤ ε
  valid : t.Valid n (J.push L e)
  box : t.b.Good ε

lemma Portrait.mono (h : Portrait m J ε L e n t) {δ} (he : ε ≤ δ) :
    Portrait m J δ L e n t :=
  ⟨h.near.mono (by gcongr), h.back.mono (by gcongr), h.σ, h.u, h.tag,
    fun v => (h.err v).trans he, h.valid, h.box.mono he⟩

lemma Stage.Valid.portrait (hs : s.Valid m J) (hp : 0 ≤ ε) (hb : s.b.Good ε) :
    Portrait m J ε (.refl ..) (.refl _) m s :=
  ⟨NearId.refl _ (by positivity), NearId.refl _ (by positivity), rfl, rfl, fun _ => rfl,
    fun _ => by simpa, by simpa, hb⟩

lemma Trial.Good.portrait {a : Trial ι B M} (h : a.Good m J ε) (hp : 0 ≤ ε) (hu : ε ≤ 1 / 2) :
    Portrait m J ε a.change (.refl _) (a.msg m) a.stage :=
  ⟨h.change.mono (by linarith), (h.change.symm hp hu).mono (by linarith), rfl, rfl,
    h.tag, h.coord, h.valid, h.box⟩

lemma Trial.Good.portrait_trans {b : Trial ι B' M}
    (h : b.Good (m.push L e) (J.push L e) (ε / 16)) (hp : 0 ≤ ε) (hu : ε ≤ 1 / 2)
    (near : NearId m.σ L ε) :
    Portrait m J ε (L.trans b.change) e (b.msg (m.push L e)) b.stage := by
  have hp' : 0 ≤ ε / 16 := by positivity
  have le : ε / 16 ≤ ε := by linarith
  have hi := h.change.symm hp' (le.trans hu)
  refine ⟨(near.trans h.change hp').mono (by nlinarith),
    (hi.trans (near.symm hp hu) (by positivity)).mono (by nlinarith), rfl, rfl,
    h.tag, fun v => (h.coord v).trans le, ?_, h.box.mono le⟩
  rw [show e=e.trans (.refl _) by rfl, Mark.push_trans]
  exact h.valid

lemma Portrait.compare [ReadingComparisonResults] [Finite B] [Finite B']
    (h : Portrait m J ε L e n t)
    (ok : OK w m J T x) (hp : 0 < ε) (hu : ε ≤ 1)
    {a : Trial ι B M} (ha : a.Good m J (ε / 16)) :
    dist (p.read (a.input m J T x)) (p.read (t.input n (J.push L e) T x)) ≤
      3072 * dimCost ι * ε ^ (1 / 16:ℝ) * T * √w := by
  have oka : OK w (a.msg m) (a.mark J) T x :=
    ⟨ok.good, a.msg_valid ok.msg, a.mark_valid ok.mark, ok.caps⟩
  let S := a.change.symm.trans L
  have he v : S (a.change v) = L v := by simp [S]
  have hj : J.push L e = (a.mark J).push S e := by
    rw [Trial.mark, ←Mark.push_trans,
      show a.change.trans S=L from LinearEquiv.ext he]
    rfl
  rw [hj]
  have hp' : 0 ≤ ε / 16 := by positivity
  have near : NearId m.σ S (4 * ε) :=
    ((ha.change.symm hp' (by linarith)).trans h.near (by positivity)).mono (by nlinarith)
  refine ha.valid.transport p (hj ▸ h.valid) oka hp hu (ha.box.mono (by linarith)) h.box
    near ((h.back.trans ha.change hp').mono (by nlinarith)) h.σ h.u
    (fun v => (h.tag v).trans (congrArg e (ha.tag v).symm)) ?_
  intro v
  change ‖scaled m.σ ((n.m v).1 - S (a.coord v).1)‖ ≤ _
  rw [show (n.m v).1 - S (a.coord v).1 = (n.m v).1 - L (m.m v).1 -
    S ((a.coord v).1 - a.change (m.m v).1) by rw [map_sub, he];abel, scaled_sub]
  exact (norm_sub_le ..).trans ((add_le_add (h.err v)
    ((near.upper _).trans (mul_le_mul_of_nonneg_left (ha.coord v) (by positivity)))).trans
      (by nlinarith))

end OAI.NumberTheory.Langlands.LatticeModifications.Compression
