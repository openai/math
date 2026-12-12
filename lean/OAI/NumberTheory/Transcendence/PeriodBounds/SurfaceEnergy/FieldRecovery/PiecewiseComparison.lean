module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SymmetricComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.PiecewiseMinimality
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ConformalMeshes
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.HolderEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.Double

/-!
# Comparisons on pieces

For *Arithmetic estimates* §C.9.
-/
@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval
open MetricMesh

universe u

variable {ι : Type} {M : Mesh ι} {w : Cloth ι}
    {S : Type} {p : ι → ℂ → S}

lemma grip {X : Type*} [PseudoMetricSpace X] [Finite ι] {v : ι → ℂ → X}
    (h : ∀ i, LocallyLipschitzOn patch (v i)) :
    ∃ L, FaceLip L v := by
  choose L hL using fun i => (h i).exists_lipschitzOnWith_of_compact isCompact_patch
  obtain ⟨C,hC⟩ := (finite_range L).bddAbove
  exact ⟨C, fun i => (hL i).weaken (hC (mem_range_self i))⟩

lemma PiecewiseLip.voice {X : Type*} [PseudoMetricSpace X] {f : S → X}
    (hf : PiecewiseLip p f) (i) :
    LocallyLipschitzOn patch (f ∘ p i) := by
  obtain ⟨_,h⟩ := hf
  exact fun _ _ => ⟨_, patch, self_mem_nhdsWithin, h i⟩

lemma PiecewiseLip.thick {X : Type*} [PseudoMetricSpace X] {f : S → X}
    (hf : PiecewiseLip p f) (i) : MeshCosts.Thick (f ∘ p i) := by
  obtain ⟨_,h⟩ := hf
  exact ⟨_,h i⟩

variable [Finite ι]

section
variable {X : Type*} [MetricSpace X] {f g : S → X} {t : S → I} {θ : S → ℝ}

lemma tune_gap (hf : PiecewiseLip p f) (hg : PiecewiseLip p g) : PiecewiseLip p (gap f g) :=
  grip fun i => gap_local (hf.voice i) (hg.voice i)

lemma tune_signed (hf : PiecewiseLip p f) (hg : PiecewiseLip p g) (ht : PiecewiseLip p t) :
    PiecewiseLip p (signed f g t) :=
  grip fun i => signed_local (hf.voice i) (hg.voice i) (ht.voice i)

lemma tune_meet [Space X] (hf : PiecewiseLip p f) (hg : PiecewiseLip p g) (ht : PiecewiseLip p t) :
    PiecewiseLip p (meet f g t) :=
  grip fun i => meet_local (hf.voice i) (hg.voice i) (ht.voice i)

lemma tune_tilt (hl : PiecewiseLip p θ)
    (hs : ∀ x, (t x : ℝ) = Real.sin (θ x) ^ 2) : PiecewiseLip p t :=
  grip fun i => tilt_local (hl.voice i) fun _ _ => hs _

end

theorem PairLocalization.of_prerequisites [MeshCosts.Wash.{0}] [MeshCosts.CuspComparison.{0}] :
    PairLocalization.{u} where
  smooth hr ht := weighted_power hr ht _
  triangle hg hp _ _ _ _ hr ht :=
    IntegrableOn.continuousOn_mul ((hr.continuousOn.pow 2).mul continuousOn_const)
      (MeshCosts.CuspComparison.dir ⟨hg, hp⟩ ⟨_, ht⟩) isCompact_patch
  chart hu hk hs _ _ hr ht :=
    IntegrableOn.continuousOn_mul (((hr.continuousOn.mono hs).pow 2).mul continuousOn_const)
      (flat_charge hu hk hs ht) hk
  frames hm _ _ hf hg ht := by
    simp [signed, gap, meet, hf, hg, ht, hm.dist_eq, hm.map_chord]

lemma tune_twist [Tune] [MeshCosts.CuspComparison.{0}]
    (hw : Cloth.Smooth w) {d θ r : S → ℝ}
    (hd : PiecewiseLip p d) (ht : PiecewiseLip p θ) (hr : PiecewiseLip p r)
    (he : ∀ x, r x = (1 - 2 * Real.sin (θ x) ^ 2) * d x) :
    (MeshGluing.charge w (rows p r) - MeshGluing.charge w (rows p d)) / 2 ≤ piecewiseTwist w p d θ := by
  let := Fintype.ofFinite ι
  simp only [MeshGluing.charge, piecewiseTwist, tsum_fintype, ← Finset.sum_sub_distrib, Finset.sum_div]
  refine Finset.sum_le_sum fun i _ => ?_
  have g : MeshCosts.Good (w i) := ⟨hw.contDiff _, hw.pos _⟩
  exact twist_energy isOpen_interior isCompact_patch MeshCosts.vol_patch.le
    (hd.thick i).loc (ht.thick i).loc (fun _ _ => he _) (hd.voice i).continuousOn
    (MeshCosts.CuspComparison.dir g (hd.thick i)) (MeshCosts.CuspComparison.dir g (ht.thick i)) (MeshCosts.CuspComparison.dir g (hr.thick i))

variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]

section Closed
variable [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]

lemma tune_priced [MeshGluing.Principle.{u}] [MeshCosts.Satin.{u}] (hp : M.Realizes w p)
    {f : S → X} (hf : PiecewiseLip p f) : Priced f := by
  obtain ⟨_,h⟩ := hf
  have e : ∀ i, EqOn (f ∘ p i) (rows p f i) patch := fun _ _ _ => rfl
  exact ⟨MeshCosts.Satin.hold hp f h, (MeshGluing.Principle.law hp hp h e e).finite⟩

lemma tune_due [MeshCosts.BoundaryRecovery.{u}] (hp : M.Realizes w p)
    {B : Form X} (hB : B.Valid)
    {f : S → X} (hf : PiecewiseLip p f) {v : ι → ℂ → X}
    (e : ∀ i, EqOn (f ∘ p i) (v i) patch) :
    due f = B.meshJ M w v := by
  obtain ⟨_,h⟩ := hf
  rw [MeshCosts.mesh_eq, show MeshCosts.signed B M v = _ from
    (MeshCosts.BoundaryRecovery.coin hB).closed hp f (h.congr e) e, add_sub_cancel, due]

attribute [local instance] Fresh.pure

lemma tune_real [MeshCosts.BoundaryRecovery.{0}] [ScalarPrimitive] [Fresh]
    (hp : M.Realizes w p) {d : S → ℝ} (hd : PiecewiseLip p d)
    {v : ι → ℂ → ℝ} (e : ∀ i, EqOn (d ∘ p i) (v i) patch) :
    due d = MeshGluing.charge w v := by
  rw [tune_due hp ScalarPrimitive.valid hd e]
  simp [Form.meshJ, Form.faceJ, Form.total, MeshGluing.charge]

end Closed

/-- Coupling and minimality, still in terms of map costs, triangle case. -/
class ComparisonOnPieces : Prop where
  pair
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {ι : Type} [Finite ι] {M : Mesh ι} {w : Cloth ι}
      {p : ι → ℂ → S} (hp : M.Realizes w p)
      {f g : S → X} (hf : PiecewiseLip p f) (hg : PiecewiseLip p g)
      {t : S → I} (ht : PiecewiseLip p t) :
    due (meet f g t) - due f + (due (meet g f t) - due g) ≤
      (due (signed f g t) - due (gap f g)) / 2
  minimal
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
      {ι : Type} [Finite ι] {M : Mesh ι} {w : Cloth ι}
      {p : ι → ℂ → S} (hp : M.Realizes w p)
      {f g : S → X} (hf : PiecewiseLip p f) (hg : PiecewiseLip p g) (h : Revision f g) :
    due (gap f g) ≤ due g - due f

omit [Finite ι] in
lemma tune_const {Y : Type*} [PseudoMetricSpace Y] (p : ι → ℂ → S) (a : Y) :
    PiecewiseLip p (fun _ => a) :=
  ⟨_, fun _ => (LipschitzWith.const a).lipschitzOnWith⟩

theorem ComparisonOnPieces.of_prerequisites [Stock] [Fresh]
    [ExistenceOfSamples.{u}] [ExistenceOfSamples.{0}] [Charge.{u}] [Charge.{0}] [FluxComparison.{u}]
    [Rest.{u}] [Spring.{0,0}]
    [MeshCosts.Satin.{u}] [MeshCosts.Satin.{0}] [MeshGluing.Principle.{u}] [MeshGluing.Principle.{0}] :
    ComparisonOnPieces.{u} where
  pair hp _ _ hf hg t ht := by
    let := Fresh.pure
    have h := coupled.{u} (t := t) (tune_priced.{u} hp hf) (tune_priced.{u} hp hg)
      (tune_priced.{u} hp (tune_meet hf hg ht)) (tune_priced.{u} hp (tune_meet hg hf ht))
      (tune_priced hp (tune_gap hf hg)) (tune_priced hp (tune_signed hf hg ht))
    exact le_trans (le_of_eq (by abel)) h
  minimal hp _ _ hf hg h := by
    let := Fresh.pure
    exact minimum.{u} (fun t => tune_priced.{u} hp (tune_meet hf hg (tune_const _ t)))
      (fun t => tune_priced hp (tune_gap hf (tune_meet hf hg (tune_const _ t)))) h

omit [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] [WSpace X] in
lemma ChordComparison.div {L : (S → X) → Prop} {Lr Lt J J' E spin K}
    (h : ChordComparison L Lr Lt J J' E spin K) {c : ℝ} (hc : 0 ≤ c) :
    ChordComparison L Lr Lt (fun f => J f / c) (fun f => J' f / c)
      (fun r => E r / c) (fun r θ => spin r θ / c) K where
  tilt := h.tilt
  regular := h.regular
  pair hf hg _ ht hz := by
    rw [← sub_div, ← sub_div, ← add_div, ← sub_div, div_right_comm _ c 2]
    exact div_le_div_of_nonneg_right (h.pair hf hg ht hz) hc
  cut hf hg _ hl _ hs hz := by
    rw [← sub_div, ← sub_div, ← add_div]
    exact div_le_div_of_nonneg_right (h.cut hf hg hl hs hz) hc

omit [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] in
lemma due_div [TopologicalSpace S] [ChartedSpace ℂ S]
    (f : S → X) (h : cost f ≠ ⊤)
    (d : ℕ) (hd : 0 < d) :
    cost f ≠ ⊤ ∧ ENNReal.ofReal (due f / d) = cost f / d :=
  ⟨h, by rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, due,
    ENNReal.ofReal_toReal h]⟩

omit [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] [WSpace X] in
lemma tune_melody [Tune] [MeshCosts.CuspComparison.{0}] (hw : Cloth.Smooth w)
    {J J' : (S → X) → ℝ} {K : Set S}
    (h : ∀ {f g : S → X} {t : S → I}, PiecewiseLip p f → PiecewiseLip p g →
      PiecewiseLip p t → (∀ x ∈ K, t x = 0) →
      J (meet f g t) - J f + (J' (meet g f t) - J' g) ≤
        (MeshGluing.charge w (rows p (signed f g t)) - MeshGluing.charge w (rows p (gap f g))) / 2) :
    ChordComparison (PiecewiseLip p) (PiecewiseLip p) (PiecewiseLip p) J J'
      (fun r => MeshGluing.charge w (rows p r)) (piecewiseTwist w p) K where
  tilt hl _ hs := tune_tilt hl hs
  regular hf hg _ ht := ⟨tune_gap hf hg, tune_signed hf hg ht, tune_meet hf hg ht⟩
  pair hf hg _ ht hz := h hf hg ht hz
  cut hf hg _ hl _ hs hz := by
    have ht := tune_tilt hl hs
    exact (h hf hg ht hz).trans (tune_twist hw (tune_gap hf hg) hl (tune_signed hf hg ht)
      (fun x => by rw [signed, hs x]))

section Double

def staff {Y : Type*} (a b : ι → Y) : ι × Bool → Y
  | (i,false) => a i
  | (i,true) => b i

omit [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X] [WSpace X] [Space X] in
lemma mesh_staff (B : Form X) (M : Mesh ι) (w : Cloth ι) (a b : ι → ℂ → X) :
    B.meshJ M.double (w ∘ Prod.fst) (staff a b) =
      B.meshJ M w a + B.meshJ M.rev w b := by
  let := Fintype.ofFinite ι
  simp [Form.meshJ, tsum_fintype, Fintype.sum_prod_type, Mesh.neg_double,
    staff, Mesh.rev, Finset.sum_add_distrib, add_comm]

lemma charge_staff (w : Cloth ι) (a b : ι → ℂ → ℝ) :
    MeshGluing.charge (w ∘ Prod.fst) (staff a b) =
      MeshGluing.charge w a + MeshGluing.charge w b := by
  let := Fintype.ofFinite ι
  simp [MeshGluing.charge, tsum_fintype, Fintype.sum_prod_type, staff, Finset.sum_add_distrib, add_comm]

variable {T : Type} {q : ι × Bool → ℂ → T}

def Repeats (p : ι → ℂ → S) (q : ι × Bool → ℂ → T)
    {Y : Type*} (a b : S → Y) (A : T → Y) : Prop :=
  ∀ i, EqOn (A ∘ q i) (staff (rows p a) (rows p b) i) patch

lemma repeat_pair [TopologicalSpace S] [TopologicalSpace T]
    (hp : M.Presents p) (hq : M.double.Presents q)
    {Y : Type*} [PseudoMetricSpace Y] {a b : S → Y}
    (ha : PiecewiseLip p a) (hb : PiecewiseLip p b) (e : EqOn a b (seam p M.rim)) :
    ∃ A : T → Y, PiecewiseLip q A ∧ Repeats p q a b A := by
  have fits : M.double.Fits (staff (rows p a) (rows p b)) := by
    refine Mesh.fits_double.mpr ⟨?_, fun d hd x hx => e ⟨d,hd,x,hx,rfl⟩⟩
    rintro (_|_)
    · exact hp.fits.comp a
    · exact hp.fits.comp b
  obtain ⟨A,hA⟩ := hq.desc fits
  obtain ⟨_, l⟩ := grip (v := staff (rows p a) (rows p b)) (by
    rintro ⟨i,_|_⟩
    · exact ha.voice i
    · exact hb.voice i)
  exact ⟨A, ⟨_, l.congr (fun i => (hA i).symm)⟩, hA⟩

omit [Finite ι] in
lemma trio {Y Z A B : Type*} (op : Y → Z → A → B)
    {f f' : S → Y} {F : T → Y} {g g' : S → Z} {G : T → Z}
    {a a' : S → A} {R : T → A}
    (hf : Repeats p q f f' F) (hg : Repeats p q g g' G) (ha : Repeats p q a a' R)
    {b' : S → B} (h : ∀ x, op (f' x) (g' x) (a' x) = b' x) :
    Repeats p q (fun x => op (f x) (g x) (a x)) b' (fun x => op (F x) (G x) (R x)) := by
  intro i z hz
  change op ((F ∘ q i) z) ((G ∘ q i) z) ((R ∘ q i) z) = _
  rw [hf i hz, hg i hz, ha i hz]
  rcases i with ⟨i,_|_⟩
  · rfl
  · exact h _

end Double

variable [TopologicalSpace S] [ComparisonOnPieces.{u}] [MeshCosts.BoundaryRecovery.{0}] [Fresh]
    [ScalarPrimitive] [Tune] [MeshCosts.CuspComparison.{0}]

theorem piece_music [MeshCosts.BoundaryRecovery.{u}] [MeshCosts.ConformalMeshes]
    (hp : M.Presents p) (hw : Cloth.Smooth w)
    {B C : Form X} (hB : B.Valid) (hC : C.Valid) :
    ChordComparison (PiecewiseLip p) (PiecewiseLip p) (PiecewiseLip p)
      (fun f => B.meshJ M w (rows p f)) (fun f => C.meshJ M w (rows p f))
      (fun r => MeshGluing.charge w (rows p r)) (piecewiseTwist w p) (seam p M.rim) := by
  refine tune_melody hw ?_
  intro f g t hf hg ht hz

  have hw' : Cloth.Smooth (w ∘ (Prod.fst : ι × Bool → ι)) :=
    ⟨fun _ => hw.contDiff _, fun _ => hw.pos _⟩
  obtain ⟨T,τ,charts,surf,q,hq⟩ := MeshCosts.ConformalMeshes.realize M.closed_double hw'
  have := hq.compact
  obtain ⟨F,hF,rF⟩ := repeat_pair hp hq.toPresents hf hf (fun _ _ => rfl)
  obtain ⟨G,hG,rG⟩ := repeat_pair hp hq.toPresents hg hg (fun _ _ => rfl)
  obtain ⟨R,hR,rR⟩ := repeat_pair hp hq.toPresents ht (tune_const _ 0) (fun _ h => hz _ h)

  have l : Repeats p q (meet f g t) f (meet F G R) :=
    trio chord rF rG rR (fun _ => chord_zero ..)
  have r : Repeats p q (meet g f t) g (meet G F R) :=
    trio chord rG rF rR (fun _ => chord_zero ..)
  have d : Repeats p q (gap f g) (gap f g) (gap F G) :=
    trio (fun x y _ => dist x y) rF rG rR (fun _ => rfl)
  have s : Repeats p q (signed f g t) (gap f g) (signed F G R) :=
    trio (fun x y (z : I) => (1 - 2 * (z : ℝ)) * dist x y) rF rG rR (by simp [gap])

  have h := ComparisonOnPieces.pair hq hF hG hR
  rw [tune_due hq hB hF rF, tune_due hq hC hG rG,
    tune_due hq hB (tune_meet hF hG hR) l, tune_due hq hC (tune_meet hG hF hR) r,
    tune_real hq (tune_gap hF hG) d, tune_real hq (tune_signed hF hG hR) s] at h
  simpa only [mesh_staff, charge_staff, add_sub_add_right_eq_sub] using h

theorem triangle_music [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    [MeshCosts.Satin.{u}] [MeshGluing.Principle.{u}]
    (hp : M.Realizes w p) (d : ℕ) (hd : 0 < d) :
    Harmony (X := X) (PiecewiseLip p) (PiecewiseLip p) (PiecewiseLip p)
      (fun r => MeshGluing.charge w (rows p r)) (piecewiseTwist w p) d where
  melody := by
    refine (tune_melody hp.smooth ?_).div (by positivity)
    intro f g t hf hg ht _
    have h := ComparisonOnPieces.pair hp hf hg ht
    rw [tune_real hp (tune_signed hf hg ht) (v := rows p _) (fun _ _ _ => rfl),
      tune_real hp (tune_gap hf hg) (v := rows p _) (fun _ _ _ => rfl)] at h
    exact h
  finite hf := due_div _ (tune_priced hp hf).finite d hd
  gap_regular := tune_gap
  minimal hf hg e := by
    rw [← sub_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    rw [← tune_real hp (tune_gap hf hg) (v := rows p _) (fun _ _ _ => rfl)]
    exact ComparisonOnPieces.minimal hp hf hg e

omit [ComparisonOnPieces.{u}] [MeshCosts.BoundaryRecovery.{0}] [Fresh] [ScalarPrimitive] [Tune] [MeshCosts.CuspComparison.{0}] in
theorem smooth_music [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
    [MeasurableSpace S] [BorelSpace S] [PairedData.{u}]
    (d : ℕ) (hd : 0 < d) :
    Harmony (S := S) (X := X) Lip Lip Lip (fun r => (power r).real univ) smoothSpin d where
  melody := ChordComparison.div (by
    constructor
    · exact fun hl _ hs => tilt_lip hl hs
    · exact fun hf hg _ ht => ⟨gap_lip hf hg, signed_lip hf hg ht, meet_lip hf hg ht⟩
    · exact fun hf hg _ ht _ => le_trans (le_of_eq (by abel)) (PairedData.closed.pair hf hg ht)
    · exact fun hf hg _ hl _ hs _ => le_trans (le_of_eq (by abel)) (PairedData.closed.cut hf hg hl hs))
      (by positivity)
  finite hf := due_div _ (PairedData.closed.finite hf) d hd
  gap_regular := gap_lip
  minimal hf hg e := by
    rw [← sub_div]
    exact div_le_div_of_nonneg_right (PairedData.closed.minimal hf hg e) (by positivity)

theorem PiecewiseMinimality.of_prerequisites [PairedData.{u}] [Rest.{u}] [MeshCosts.BoundaryRecovery.{u}] [MeshCosts.ConformalMeshes]
    [MeshCosts.Satin.{u}] [MeshGluing.Principle.{u}] :
    PiecewiseMinimality.{u} where
  smooth := smooth_music
  triangle := triangle_music
  piece hp hg _ _ hB hC _ _ := (piece_music hp hg hB hC).div (by positivity)
  holder _ _ _ _ hf hg h :=
    ENNReal.div_le_div_right (Rest.nondecrease hf hg h) _

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
