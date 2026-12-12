module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.HolomorphicApproximation
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.Admissibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.GraphEstimates

/-!
# From hoop estimates to uniform disk estimates and wet salons

`TranslatedPoints` (jet interleaving with estimated hole interpolation) ⇒
`InterpolationSystem` and `Breeze`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel ThermalPrice Presentation CAT Circuit ShiftedLattice Disk Filter Topology

variable {ι : Type} {b : ChargeScale ι}

section
variable [OperatorBounds] [Stabilize.{1,1}] {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
  {X : Safe b.arch}

def pane (x : Hall (PriceSystem.arch b s p) X) :
    Stable (Cell (b.env s p)) X.post := Stable.pure x.toCell

end

class TranslatedPoints : Prop where
  axes {ι : Type} {b : ChargeScale ι} (S : Mask (Safe b.arch)) [Mask.Full S] : HasAxes S
  rain {ι : Type} {b : ChargeScale ι} {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
      [OperatorBounds] [Stabilize.{1,1}] [Window.Supports] {X : Safe b.arch}
      {J : Type} [Finite J] [Nonempty J] {P : J → Port (OnePoint ℂ)}
      (h : Hoop P) {a : J → Hall (PriceSystem.arch b s p) X}
      (ha : ∀ j, AmbientLattice.Good (a j).val)
      {R : ℝ} (hr : ∀ j, Strip (a j) (hallO (PriceSystem.arch b s p) X) R)
      {S : Mask (Safe b.arch)}
      {U : Mask (Safe b.arch)} (f : DiskApproximationData s p S U)
      {ε : ℝ} (he : 0 < ε) :
      ∃ Y : Safe b.arch, U.ok Y ∧ ∃ v : Vane s p (X ◇ Y),
      ∀ z : ι → ℂ, Through z → ∀ ζ, Tendsto z b.U (𝓝 ζ) →
        Strip (pane (v.out z)) (SurfaceEnergy.fill P (pane ∘ a) ζ ⊠ pane (hallO (PriceSystem.arch b s p) Y)) ε

lemma Through.lim {z : ι → ℂ} (hz : Through z) {ζ : ℂ} (he : Tendsto z b.U (𝓝 ζ)) :
    ζ ∈ Metric.closedBall (0:ℂ) 1 := by
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_of_tendsto he.norm (.of_forall hz)

lemma Through.converges {z : ι → ℂ} (hz : Through z) (b : ChargeScale ι) :
    ∃ ζ, Tendsto z b.U (𝓝 ζ) := by
  obtain ⟨ζ,_,h⟩ := (isCompact_closedBall (0:ℂ) 1).ultrafilter_le_nhds (b.U.map z)
    (le_principal_iff.mpr (show ∀ᶠ i in b.U, z i ∈ Metric.closedBall 0 1 from
      .of_forall fun i => by simpa [Metric.mem_closedBall] using hz i))
  exact ⟨ζ,h⟩

variable {s : ι → Side} {p : ∀ i, Thermal (b.t i)}
variable {X Y : Safe b.arch} {S U : Mask (Safe b.arch)}

section
variable [OperatorBounds] [Stabilize.{1,1}]

local notation "H" => Hall (PriceSystem.arch b s p)
local notation "A" => AuxiliaryCompletion (PriceSystem.arch b s p) S
local notation "O" => AuxiliaryCompletion.o (PriceSystem.arch b s p) S

local notation "originPt" => hallO (PriceSystem.arch b s p)

def HasValidImage (x : H X) : Prop := AmbientLattice.Valid .good x.val

omit [Stabilize.{1,1}] in
lemma HasValidImage.clip_of {x y : H X} (hx : HasValidImage x) (hy : HasValidImage y) (r : ℝ) :
    HasValidImage (clip x y r) := by
  unfold HasValidImage at *
  exact (hx.inf (hy.shift r)).sup (hy.shift (-r))

omit [Stabilize.{1,1}] in
private lemma imaged_dry (d : H X) {ε : ℝ} (h : 0 < ε) :
    ∃ c, HasValidImage c ∧ dist d c < ε ∧ ∃ r, Strip c (originPt X) r := by
  obtain ⟨x,hx,e⟩ := Zone.dense.exists_dist_lt d (half_pos h)
  obtain ⟨r,hr,close⟩ := ((eventually_ge_atTop 0).and
    (Metric.tendsto_nhds.mp (tendsto_clip x (originPt X)) _ (half_pos h))).exists
  have hO : HasValidImage (originPt X) := good_zeroPt (.arch b s p) X
  refine ⟨_, HasValidImage.clip_of hx hO r, ?_, r, clip_strip _ _ hr⟩
  exact (dist_triangle_right ..).trans_lt ((add_lt_add e close).trans_eq (add_halves _))

/-- Prepare bounded imaged data for a hoop approximation.
Uses simultaneous approximation from Gallery; then Clip. -/
private lemma DiskApproximationData.crown {J : Type} [Finite J] (f : DiskApproximationData s p S U)
    (x : A X) {t : J → A X} {R : ℝ} (hr : 0 ≤ R)
    (ht : ∀ j, Strip (t j) x R) {ε : ℝ} (he : 0 < ε) :
    ∃ (Y : Safe b.arch) (_ : U.ok Y) (c : H (X ◇ Y)) (r : ℝ)
      (a : J → H (X ◇ Y)),
    HasValidImage c ∧ Strip c (originPt _) r ∧ dist (x ⊠ O Y) (AuxiliaryCompletion.put S c) ≤ ε ∧
      (∀ j, Strip (a j) c R) ∧ (∀ j, HasValidImage (a j)) ∧
      ∀ j, dist (t j ⊠ O Y) (AuxiliaryCompletion.put S (a j)) ≤ ε := by
  let u (i : Option J) := i.elim x t
  have h6 : 0 < ε / 6 := by positivity
  obtain ⟨Y,y,a,e⟩ := Gallery.approx_many (fun i => f.admits (u i)) h6
  have m (i) : dist (u i ⊠ O Y) (AuxiliaryCompletion.put S (a i)) < ε / 6 := e i
  choose d g ed h using fun i => imaged_dry (a i) h6
  have l (i) : dist (u i ⊠ O Y) (AuxiliaryCompletion.put S (d i)) ≤ ε / 3 :=
    (dist_triangle ..).trans ((add_le_add (m i).le
      ((AuxiliaryCompletion.dist_put ..).trans_le (ed i).le)).trans_eq (by ring))
  obtain ⟨r,hr'⟩ := h none
  refine ⟨Y,y,d none,r,fun j => clip (d j) (d none) R, g _, hr',
    (l none).trans (by linarith only [he]),
    fun _ => clip_strip _ _ hr, fun _ => (g _).clip_of (g _) _, fun j => ?_⟩
  have pc (v w : H (X ◇ Y)) :
      AuxiliaryCompletion.put S (clip v w R) = clip (AuxiliaryCompletion.put S v) (AuxiliaryCompletion.put S w) R := by simp [clip]
  rw [pc, ← ((LatticeAction.strip_pack_right _ _ (O Y) _).mpr (ht j)).clip_eq]
  apply (dist_clip_le ..).trans
  rw [dist_self, add_zero]
  exact (add_le_add (l j) (mul_le_mul_of_nonneg_left (l none) (by norm_num))).trans_eq (by ring)

lemma pane_pack (x : H X) (y : H Y) :
    pane (x ⊠ y) = pane x ⊠ pane y := by
  rw [pane, Zone.toCell_pack, Stable.pure_pack]; rfl

lemma pane_strip (x y : H X) (r) :
    Strip (pane x) (pane y) r ↔ Strip x y r := by
  rw [pane, pane, Stable.strip_pure, ShiftedLattice.strip_iff, ShiftedLattice.strip_iff, Zone.call_toCell,
    Zone.call_toCell]

lemma pane_origin :
    pane (originPt (X ◇ Y)) = pane (originPt X) ⊠ pane (originPt Y) := by
  rw [← pane_pack, Hall.hallO_pair]

variable [Window.Supports]

private def rim (u : C(Circle, A X)) :
    C(Circle, Stable (Cell (b.env s p)) X.post) :=
  ⟨_,AuxiliaryCompletion.continuous_cell.comp u.continuous⟩

private def Echo (u : C(Circle, A X)) (ε : ℝ)
    (v : Vane s p (X ◇ Y)) : Prop :=
  ∀ z : ι → ℂ, Through z → ∀ ζ, Tendsto z b.U (𝓝 ζ) →
    dist (pane (v.out z)) (CAT.fill (rim u) ζ ⊠ pane (originPt Y)) ≤ ε

variable [ScoreVariables.{1}] [TranslatedPoints] [Water.{1}]

private lemma DiskApproximationData.spray (f : DiskApproximationData s p S U) (u : C(Circle, A X))
    {ε : ℝ} (he : 0 < ε) (x : A X) {R : ℝ} (hx : ∀ z, Strip (u z) x R) :
    ∃ (Y : Safe b.arch) (v : Vane s p (X ◇ Y)) (d : H (X ◇ Y)),
      U.ok Y ∧ Echo u ε v ∧ AmbientLattice.Good d.val ∧
      (∃ c, Strip d (hallO _ _) c) ∧ dist (AuxiliaryCompletion.put S d) (x ⊠ O Y) ≤ ε ∧
      ∀ {z}, Through z → Strip (v.out z) d (R + ε) := by
  have e : 0 < ε / 3 := by positivity
  have le : ε / 3 ≤ ε := by linarith only [e]
  obtain ⟨J,_,_,P,t,g,h,hg,ap⟩ := ScoreVariables.approx (rim u) e
  obtain ⟨Y,y,c,r,a,gc,hc,xc,ac,ga,ea⟩ :=
    f.crown x (hx 1).nonneg (fun j => hx (t j)) e
  obtain ⟨Z,z,v,jet⟩ := TranslatedPoints.rain h ga (fun j => (ac j).trans hc) f e
  have wa := (Water.supply h.legal _).solve (pane ∘ a)
  have wg := hg.map (Delta.packW (pane (originPt Y)))
  have bP (w) : w ∈ SurfaceEnergy.bay P := h.loaded w
  refine ⟨Y ◇ Z,v.assoc,run assocG (c ⊠ originPt Z), U.pair y z, ?_, ?_, ⟨r,?_⟩, ?_, ?_⟩
  · intro k hk ζ lim
    rw [Vane.assoc_out, pane, Zone.toCell_run, Stable.pure_run, pane_origin, ← run_assoc]
    have d := wg.dist_le h.legal wa
      (fun j => show dist (((u (t j)).cell) ⊠ pane (originPt Y)) (pane (a j)) ≤ ε / 3
        from ea j)
      ζ (bP _)
    change dist (run (assocG : (X.post ◇ Y.post) ◇ Z.post ⇝ _) (pane (X := _) (v.out k))) _ ≤ _
    rw [dist_run]
    have d' : dist (CAT.fill (rim u) ζ ⊠ pane (originPt Y)) (SurfaceEnergy.fill P (pane ∘ a) ζ)
        ≤ ε / 3 + ε / 3 := (dist_triangle ..).trans
      (add_le_add ((dist_pack_right ..).trans_le (ap ζ (hk.lim lim))) d)
    exact (dist_triangle_right ..).trans
      ((add_le_add (jet k hk ζ lim).dist_le ((dist_pack_right ..).trans_le d')).trans_eq
        (by ring))
  · rw [Hall.val_run]
    exact AmbientLattice.Valid.move (σ := .good) (Hall.good_pack _ _ gc (good_zeroPt ..)) _
  · rw [Hall.hallO_pair, Hall.hallO_pair, ← run_assoc]
    rw [Hall.hallO_pair] at hc
    exact (LatticeAction.strip_run ..).mpr ((LatticeAction.strip_pack_right ..).mpr hc)
  · rw [AuxiliaryCompletion.put_run, AuxiliaryCompletion.put_pack, AuxiliaryCompletion.o_pair, ← run_assoc, AuxiliaryCompletion.put_hallO,
      dist_run, dist_pack_right, dist_comm]
    exact xc.trans le
  · intro k hk
    rw [Vane.assoc_out, LatticeAction.strip_run, ← pane_strip, pane_pack, add_comm]
    obtain ⟨ζ,l⟩ := hk.converges b
    have q := filled_strip h.legal wa (filled_const (pane c))
      (fun j => (pane_strip ..).mpr (ac j)) ζ (bP _)
    exact ((jet k hk ζ l).mono le).trans ((LatticeAction.strip_pack_right ..).mpr q)

private lemma DiskApproximationData.drift (f : DiskApproximationData s p S U) (u : C(Circle, A X))
    {ε : ℝ} (he : 0 < ε) :
    ∃ (Y : Safe b.arch) (v : Vane s p (X ◇ Y)), U.ok Y ∧ Echo u ε v := by
  obtain ⟨w,⟨R,_,hw⟩,d⟩ := (dense_strip_loops (O X)).exists_dist_lt u (half_pos he)
  obtain ⟨Y,v,_,y,h,_⟩ := f.spray w (half_pos he) _ hw
  refine ⟨_, v, y, fun z hz ζ lim => (dist_triangle_right ..).trans
    ((add_le_add (h z hz ζ lim) ?_).trans_eq (add_halves ε))⟩
  rw [dist_pack_right]
  exact (dist_fill_le (hz.lim lim) ..).trans
    (((ContinuousMap.dist_le (dist_nonneg (x := u) (y := w))).mpr
      (fun i => ContinuousMap.dist_apply_le_dist (f := u) (g := w) i)).trans d.le)

variable (ax : HasAxes S)
include ax

private lemma center_fit (u : C(Circle, A X)) :
    wCenter (rim u) ∈ Set.range (AuxiliaryCompletion.cell : A X → _) := by
  rw [AuxiliaryCompletion.mem_range_cell]
  intro ε he
  have f : DiskApproximationData s p S S := ⟨le_rfl, ax, fun _ => AuxiliaryCompletion.admits _⟩
  obtain ⟨Y,v,y,h⟩ := f.drift u (half_pos he)
  have hz : Through (fun _ : ι => 0) := fun _ => by simp
  have a := h _ hz 0 tendsto_const_nhds
  rw [dist_comm, fill_zero] at a
  exact ⟨Y,y,v.out _,a.trans_lt (half_lt_self he)⟩

private lemma moist (X : Safe b.arch) :
    WClosed {y : Stable (Cell (b.env s p)) X.post |
      (gallery (.arch b s p)).Admits S (lobby _) y} := by
  intro u h
  let v : C(Circle, A X) := ⟨fun z => ⟨u z, h z⟩, u.continuous.subtype_mk h⟩
  exact AuxiliaryCompletion.mem_range_cell.mp (center_fit ax v)

-- As for PreservesInterpolation of a round subfamily
-- (Schanuel.Circuit.Subfamily, adapted).
lemma HasAxes.ready :
    ∃ _ : ∀ X, WSpace (A X), InterpolationSystem.Layer s p S := by
  have M := moist (s := s) (p := p) ax
  let : ∀ X, WSpace (A X) := fun X => (M X).space
  refine ⟨inferInstance, fun X => (M X).disk,
    fun X => ⟨fun {u v} h => wCenter_mono (u := rim u) (v := rim v) h⟩, ⟨?_,?_⟩,
    fun X => ⟨?_, AuxiliaryCompletion.isometry_cell, (M X).wMap_val⟩⟩
  · intro _ _ g
    exact ⟨continuous_run _, fun u v h => AuxiliaryCompletion.view_injective
      ((PreservesInterpolation.wMap_run (X := Stable (Cell (b.env s p))) g.toDoor).map (rim u) (rim v)
        (fun z => congrArg AuxiliaryCompletion.cell (h z)))⟩
  · intro _ _
    exact ⟨continuous_pack, fun u v w h => AuxiliaryCompletion.view_injective
      ((PreservesInterpolation.wMap_pack (X := Stable (Cell (b.env s p)))).map (rim u) (rim v) (rim w)
        (fun z => congrArg AuxiliaryCompletion.cell (h z)))⟩
  · intro x
    refine ample_approx fun ε he => ?_
    obtain ⟨Y,_,y,d⟩ := x.approx he
    exact ⟨Y.post,y.toCell,d.le⟩

end

section
variable [InterpolationSystem] [Mask.Full S]

local notation "A" => AuxiliaryCompletion (PriceSystem.arch b s p) S

private lemma Echo.shadows {u : C(Circle, A X)} {ε : ℝ} {v : Vane s p (X ◇ Y)}
    (h : Echo u ε v) : Shadows v u ε := by
  intro z hz ζ lim
  rw [← AuxiliaryCompletion.dist_cell, AuxiliaryCompletion.cell_pack,
    AuxiliaryCompletion.wMap_cell.fill_map u (rim u) (fun _ => rfl) (hz.lim lim)]
  exact h z hz ζ lim

private lemma DiskApproximationData.breeze [TranslatedPoints] [ScoreVariables.{1}] [Water.{1}]
    (f : DiskApproximationData s p S U) (u : C(Circle, A X)) {ε : ℝ} (he : 0 < ε) :
    UniformDiskApproximation U u ε where
  disk := let ⟨Y,v,y,h⟩ := f.drift u he; ⟨Y,v,y,h.shadows⟩
  strip x _ hx :=
    let ⟨Y,v,d,y,h,k⟩ := f.spray u he x hx
    ⟨Y,v,d,y,h.shadows,k⟩

end

theorem Breeze.of_prerequisites :
    InterpolationSystem → TranslatedPoints → ScoreVariables.{1} → Water.{1} → Breeze :=
  fun w _ _ _ => ⟨w, fun S _ => TranslatedPoints.axes S, fun f u _ h => f.breeze u h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel Presentation Circuit SurfaceEnergy JetCost

theorem InterpolationSystem.of_prerequisites :
    OperatorBounds → PureTargets.{1} → ScoreVariables.{1} → TranslatedPoints → Water.{1} → InterpolationSystem := by
  intro k f _ _ _
  obtain ⟨_,_,_,_,_⟩ := f.stock
  exact ⟨f,fun _ _ _ _ => (TranslatedPoints.axes _).ready⟩

end OAI.NumberTheory.Transcendence.PeriodBounds
