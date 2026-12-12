module

public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LimitDisks
public import Mathlib.Topology.MetricSpace.Completion
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.LoopApprox

/-!
# Isometric directed systems

Includes completion of the union, inheritance of CAT and W-disk laws,
and embedding the completion by W-isometry into a pointed ultralimit.
No pointed/nonempty-space requirement until the latter.

Background and credits on reusable Schanuel.CAT.Interpolation primitives:
`Schanuel.CAT.Ultralimit`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Supply

open Filter
open scoped unitInterval Topology NNReal
open OAI.NumberTheory.Transcendence.Schanuel
open CAT

variable {ι : Type*} [Preorder ι]

/-- Isometric system; we'll specialize to nonempty directed index sets. -/
structure Flight (X : ι → Type*) [∀ i, MetricSpace (X i)] where
  hop : ∀ {i j : ι}, i ≤ j → X i → X j
  iso : ∀ {i j : ι} (h : i ≤ j), Isometry (hop h)
  chain : ∀ {i j k : ι} (h : i ≤ j) (h' : j ≤ k) (x : X i),
    hop h' (hop h x) = hop (h.trans h') x

namespace Flight

variable {X : ι → Type*} [∀ i, MetricSpace (X i)] (F : Flight X)

@[simp] lemma hop_self {i} (x : X i) : F.hop le_rfl x = x :=
  (F.iso le_rfl).injective (F.chain le_rfl le_rfl x)

def Compat {Z : Type*} (f : ∀ i, X i → Z) : Prop :=
  ∀ {i j} (h : i ≤ j) (x), f j (F.hop h x) = f i x

/-- A realization (typically complete). -/
structure Port (Y : Type*) [MetricSpace Y] where
  land : ∀ i, X i → Y
  iso : ∀ i, Isometry (land i)
  compat : F.Compat land
  dense : Dense {y | ∃ i x, land i x = y}

instance portCoe (Y : Type*) [MetricSpace Y] :
    CoeFun (F.Port Y) (fun _ => ∀ i, X i → Y) := ⟨Port.land⟩

section Construct

variable [IsDirectedOrder ι]

structure Pre (_f : Flight X) where
  i : ι
  x : X i

def Pre.d (p q : F.Pre) : ℝ :=
  let h := exists_ge_ge p.i q.i
  dist (F.hop h.choose_spec.1 p.x) (F.hop h.choose_spec.2 q.x)

lemma Pre.d_eq (p q : F.Pre) {j} (a : p.i ≤ j) (b : q.i ≤ j) :
    d F p q = dist (F.hop a p.x) (F.hop b q.x) := by
  obtain ⟨k,h,h'⟩ := exists_ge_ge (exists_ge_ge p.i q.i).choose j
  unfold d; dsimp only
  rw [← (F.iso h).dist_eq, ← (F.iso h').dist_eq]
  simp only [F.chain]

instance : PseudoMetricSpace F.Pre where
  dist := Pre.d F
  dist_self p := by rw [Pre.d_eq F p p le_rfl le_rfl, dist_self]
  dist_comm p q := by
    obtain ⟨i,a,b⟩ := exists_ge_ge p.i q.i
    rw [Pre.d_eq F _ _ a b, Pre.d_eq F _ _ b a, dist_comm]
  dist_triangle p q r := by
    obtain ⟨i,a,b⟩ := exists_ge_ge p.i q.i
    obtain ⟨j,h,c⟩ := exists_ge_ge i r.i
    rw [Pre.d_eq F _ _ (a.trans h) c, Pre.d_eq F _ _ (a.trans h) (b.trans h),
      Pre.d_eq F _ _ (b.trans h) c]
    exact dist_triangle ..

open UniformSpace

def Summit := Completion F.Pre

instance : MetricSpace F.Summit := inferInstanceAs (MetricSpace (Completion _))
instance : CompleteSpace F.Summit := inferInstanceAs (CompleteSpace (Completion _))

def top : F.Port F.Summit where
  land i x := Completion.coe' (⟨i,x⟩ : F.Pre)
  iso i := .of_dist_eq fun x y =>
    (Completion.coe_isometry.dist_eq ..).trans
      ((Pre.d_eq F ⟨i,x⟩ ⟨i,y⟩ le_rfl le_rfl).trans (by simp))
  compat {i j} h x := dist_eq_zero.mp <| (Completion.coe_isometry.dist_eq ..).trans
    ((Pre.d_eq F ⟨j,F.hop h x⟩ ⟨i,x⟩ le_rfl h).trans (by simp))
  dense := Dense.mono (by rintro _ ⟨⟨i,x⟩, rfl⟩; exact ⟨i,x,rfl⟩)
    (Completion.denseRange_coe (α := F.Pre))

end Construct

variable {Y : Type*} [MetricSpace Y] {Z : Type*} [MetricSpace Z]

section Prod
variable {X' : ι → Type*} [∀ i, MetricSpace (X' i)] (F' : Flight X')

def prod : Flight (fun i => X i × X' i) where
  hop h := Prod.map (F.hop h) (F'.hop h)
  iso h := (F.iso h).prodMap (F'.iso h)
  chain h h' _ := Prod.ext (F.chain h h' _) (F'.chain h h' _)

variable {F F'}

def Port.prod [IsDirectedOrder ι] (P : F.Port Y) (P' : F'.Port Z) : (F.prod F').Port (Y × Z) where
  land i := Prod.map (P i) (P' i)
  iso i := (P.iso i).prodMap (P'.iso i)
  compat h _ := Prod.ext (P.compat h _) (P'.compat h _)
  dense := (P.dense.prod P'.dense).mono (by
    rintro ⟨_,_⟩ ⟨⟨i,x,rfl⟩,⟨j,y,rfl⟩⟩
    obtain ⟨k,a,b⟩ := exists_ge_ge i j
    exact ⟨k, (_, _), Prod.ext (P.compat a x) (P'.compat b y)⟩)

end Prod

section Times
variable {κ : Type*} [Preorder κ] {X' : κ → Type*} [∀ i, MetricSpace (X' i)] (F' : Flight X')

def times : Flight (fun p : ι × κ => X p.1 × X' p.2) where
  hop h := Prod.map (F.hop h.1) (F'.hop h.2)
  iso h := (F.iso h.1).prodMap (F'.iso h.2)
  chain h h' _ := Prod.ext (F.chain h.1 h'.1 _) (F'.chain h.2 h'.2 _)

variable {F F'}

def Port.times (P : F.Port Y) (P' : F'.Port Z) : (F.times F').Port (Y × Z) where
  land p := Prod.map (P p.1) (P' p.2)
  iso p := (P.iso p.1).prodMap (P'.iso p.2)
  compat h _ := Prod.ext (P.compat h.1 _) (P'.compat h.2 _)
  dense := (P.dense.prod P'.dense).mono (by
    rintro ⟨_,_⟩ ⟨⟨i,x,rfl⟩,⟨j,y,rfl⟩⟩; exact ⟨(i,j),(x,y),rfl⟩)

end Times

namespace Port

variable {F} (P : F.Port Y)

@[elab_as_elim] theorem induction {p : Y → Prop} (cl : IsClosed {y | p y})
    (h : ∀ i x, p (P i x)) (y : Y) : p y :=
  closure_minimal (by rintro _ ⟨i,x,rfl⟩; exact h i x) cl (P.dense y)

theorem approx (y : Y) {ε : ℝ} (h : 0 < ε) : ∃ i x, dist y (P i x) < ε := by
  obtain ⟨_,⟨i,x,rfl⟩,e⟩ := Metric.mem_closure_iff.mp (P.dense y) _ h
  exact ⟨i,x,e⟩

abbrev Field := {y | ∃ i x, P i x = y}

def raw (f : ∀ i, X i → Z) (y : P.Field) : Z :=
  f y.property.choose y.property.choose_spec.choose

def lift (f : ∀ i, X i → Z) : Y → Z := P.dense.extend (P.raw f)

variable [IsDirectedOrder ι]

@[elab_as_elim] theorem induction₂ {p : Y → Y → Prop}
    (cl : IsClosed {u : Y × Y | p u.1 u.2})
    (h : ∀ i x y, p (P i x) (P i y)) (y z : Y) : p y z :=
  (P.prod P).induction (p := fun u => p u.1 u.2) cl (fun _ _ => h ..) (y, z)

@[elab_as_elim] theorem induction₃ {p : Y → Y → Y → Prop}
    (cl : IsClosed {u : Y × Y × Y | p u.1 u.2.1 u.2.2})
    (h : ∀ i x y z, p (P i x) (P i y) (P i z)) (x y z : Y) : p x y z :=
  (P.prod (P.prod P)).induction (p := fun u => p u.1 u.2.1 u.2.2)
    cl (fun _ _ => h ..) (x, y, z)

variable {f : ∀ i, X i → Z}

omit [MetricSpace Z] in
lemma raw_land (cf : F.Compat f) (i) (x : X i) (e) :
    P.raw f ⟨P i x, e⟩ = f i x := by
  unfold raw
  dsimp only
  let j := e.choose
  let y := e.choose_spec.choose
  have h : P j y = P i x := e.choose_spec.choose_spec
  obtain ⟨k,a,b⟩ := exists_ge_ge i j
  rw [← P.compat b, ← P.compat a] at h
  rw [← cf b y, ← cf a x, (P.iso k).injective h]

variable {K : ℝ≥0}

lemma lipschitz_raw (cf : F.Compat f) (lf : ∀ i, LipschitzWith K (f i)) :
    LipschitzWith K (P.raw f) := by
  refine .of_dist_le_mul ?_
  rintro ⟨_,i,x,rfl⟩ ⟨_,j,y,rfl⟩
  rw [raw_land _ cf, raw_land _ cf, Subtype.dist_eq]
  obtain ⟨k,a,b⟩ := exists_ge_ge i j
  change _ ≤ _ * dist (P i x) (P j y)
  rw [← cf a x, ← cf b y, ← P.compat a x, ← P.compat b y, (P.iso k).dist_eq]
  exact (lf k).dist_le_mul ..

variable [CompleteSpace Z]

lemma lipschitz_lift (cf : F.Compat f) (lf : ∀ i, LipschitzWith K (f i)) :
    LipschitzWith K (P.lift f) :=
  P.dense.lipschitzWith_extend (P.lipschitz_raw cf lf)

omit [CompleteSpace Z] in
lemma lift_land (cf : F.Compat f) (lf : ∀ i, LipschitzWith K (f i)) (i) (x : X i) :
    P.lift f (P i x) = f i x :=
  (P.dense.extend_eq (P.lipschitz_raw cf lf).continuous ⟨_,i,x,rfl⟩).trans
    (P.raw_land cf ..)

omit [CompleteSpace Z] in
lemma lift_land_iso (cf : F.Compat f) (lf : ∀ i, Isometry (f i)) (i) (x : X i) :
    P.lift f (P i x) = f i x := P.lift_land cf (fun i => (lf i).lipschitzWith) i x

lemma lift_iso (cf : F.Compat f) (lf : ∀ i, Isometry (f i)) :
    Isometry (P.lift f) := by
  have := (P.lipschitz_lift cf (fun i => (lf i).lipschitzWith)).continuous
  refine .of_dist_eq (fun y z => P.induction₂ (isClosed_eq (by fun_prop) (by fun_prop))
    ?_ y z)
  intro i x x'
  rw [P.lift_land_iso cf lf, P.lift_land_iso cf lf, (lf i).dist_eq, (P.iso i).dist_eq]

end Port

section CAT

variable [IsDirectedOrder ι] [∀ i, Space (X i)]

theorem Port.space [CompleteSpace Y] {F : Flight X} (P : F.Port Y) : Space Y where
  segment a b t := by
    let f : ∀ i, X i × X i → Y := fun i u => P i (chord u.1 u.2 t)
    have cf : (F.prod F).Compat f := by
      rintro i j h ⟨x,y⟩
      change P j (chord (F.hop h x) (F.hop h y) t) = _
      rw [← (F.iso h).map_chord, P.compat]
    have lf (i) : LipschitzWith 1 (f i) := by
      refine LipschitzWith.of_dist_le_mul ?_
      rintro ⟨x,y⟩ ⟨x',y'⟩
      rw [NNReal.coe_one, one_mul, Prod.dist_eq]
      change dist (P i _) (P i _) ≤ max (dist x x') (dist y y')
      rw [(P.iso i).dist_eq]
      refine (dist_chord_le ..).trans ?_
      nlinarith [le_max_left (dist x x') (dist y y'), le_max_right (dist x x') (dist y y'),
        t.2.1, t.2.2]
    have := ((P.prod P).lipschitz_lift cf lf).continuous
    refine ⟨(P.prod P).lift f (a,b), fun z => P.induction₃
      (isClosed_le (by fun_prop) (by fun_prop)) ?_ a b z⟩
    intro i x y z'
    rw [show (P i x, P i y) = (P.prod P) i (x, y) from rfl,
      (P.prod P).lift_land cf lf]
    simpa only [f, (P.iso i).dist_eq] using cn x y t z'

instance : Space F.Summit := F.top.space

end CAT

section ContinuousMap

variable (K : Type*) [TopologicalSpace K] [CompactSpace K]

lemma iso_comp {f : Y → Z} (hf : Isometry f) :
    Isometry (ContinuousMap.comp (α := K) ⟨f, hf.continuous⟩) := by
  refine .of_dist_eq fun u v => le_antisymm ((ContinuousMap.dist_le dist_nonneg).2 ?_)
    ((ContinuousMap.dist_le dist_nonneg).2 ?_)
  · exact fun _ => (hf.dist_eq ..).trans_le (ContinuousMap.dist_apply_le_dist _)
  · intro x
    rw [← hf.dist_eq]
    let g : C(Y,Z) := ⟨_,hf.continuous⟩
    exact ContinuousMap.dist_apply_le_dist (f := g.comp u) (g := g.comp v) x

def maps : Flight (fun i => C(K,X i)) where
  hop h := ContinuousMap.comp ⟨_,(F.iso h).continuous⟩
  iso h := iso_comp _ (F.iso h)
  chain h h' _ := ContinuousMap.ext fun _ => F.chain h h' _

namespace Port

variable {F} (P : F.Port Y)

def post (i) : C(K, X i) → C(K, Y) := ContinuousMap.comp ⟨_,(P.iso i).continuous⟩

lemma compat_post : (F.maps K).Compat (P.post K) :=
  fun h _ => ContinuousMap.ext fun _ => P.compat h _

/-- Continuous maps from a nonempty compactum into the port are uniformly
approximable in single stages. -/
def maps [IsDirectedOrder ι] [Nonempty K] [∀ i, Space (X i)] [Space Y] :
    (F.maps K).Port C(K,Y) where
  land := P.post K
  iso i := iso_comp K (P.iso i)
  compat := P.compat_post K
  dense u := patch_dense (by
    rintro _ ⟨i,a,rfl⟩ _ ⟨j,b,rfl⟩ t
    obtain ⟨k,h,h'⟩ := exists_ge_ge i j
    rw [← P.compat_post K h, ← P.compat_post K h']
    exact ⟨k, patch ((F.maps K).hop h a) ((F.maps K).hop h' b) t,
      ContinuousMap.ext fun _ => (P.iso k).map_chord ..⟩
  ) u fun z => P.induction
    (p := fun y => ContinuousMap.const K y ∈ closure {f | ∃ i a, P.post K i a = f})
    (isClosed_closure.preimage ContinuousMap.const'.continuous)
    (fun i x => subset_closure ⟨i,ContinuousMap.const _ x,rfl⟩) (u z)

end Port
end ContinuousMap

open MeasureTheory
open scoped OAI.Analysis.Harmonic

lemma continuous_davg :
    Continuous (fun p : C(Circle,Y) × C(Circle,Y) => ∫ z, dist (p.1 z) (p.2 z) ∂OAI.Analysis.Harmonic.circleMeasure) :=
  continuousOn_univ.mp (continuousOn_integral_of_compact_support isCompact_univ
    (by unfold Function.uncurry; fun_prop) (by simp))

section W

variable [∀ i, WSpace (X i)]

def W : Prop := ∀ {i j} (h : i ≤ j), WMap (F.hop h)

namespace Port

variable {F} (P : F.Port Y)

lemma existsW [IsDirectedOrder ι] [CompleteSpace Y] [∀ i, Space (X i)] (h : F.W) :
    ∃ _ : WSpace Y, ∀ i, WMap (P i) := by
  let := P.space
  let Q := P.maps Circle
  let f : ∀ i, C(Circle,X i) → Y := fun i u => P i (wCenter u)
  have cf : (F.maps Circle).Compat f := by
    intro i j h' u
    dsimp only [f]
    rw [← P.compat h', (h h').map u ((F.maps Circle).hop h' u) (fun _ => rfl)]
  have lf (i) : LipschitzWith 1 (f i) := by
    exact one_mul (1:ℝ≥0) ▸ (P.iso i).lipschitzWith.comp lipschitz_wCenter
  have c := (Q.lipschitz_lift cf lf).continuous
  refine ⟨⟨Q.lift f, ?_, ?_⟩, ?_⟩
  · intro y
    refine P.induction
      (isClosed_eq (c.comp ContinuousMap.const'.continuous) continuous_id) ?_ y
    intro i x
    exact (Q.lift_land cf lf i (ContinuousMap.const _ x)).trans (congrArg _ (wCenter_const x))
  · intro u v
    refine Q.induction₂ (isClosed_le ((c.comp continuous_fst).dist
      (c.comp continuous_snd)) continuous_davg) ?_ u v
    intro i u v
    rw [Q.lift_land cf lf, Q.lift_land cf lf]
    change dist (P i (wCenter u)) (P i (wCenter v)) ≤
      ∫ z, dist (P i (u z)) (P i (v z)) ∂OAI.Analysis.Harmonic.circleMeasure
    simp only [(P.iso i).dist_eq]
    exact dist_wCenter_le ..
  · intro i
    refine @WMap.mk _ _ _ _ _ ?_ _ (P.iso i).continuous ?_
    intro u v huv
    rw [← show Q i u = v from ContinuousMap.ext huv]
    exact (Q.lift_land cf lf i u).symm

variable [WSpace Y] [WSpace Z]

lemma w_of_land (pw : ∀ i, WMap (P i)) : F.W := by
  intro i j h
  refine ⟨(F.iso h).continuous, fun u v huv => (P.iso j).injective ?_⟩
  rw [P.compat, (pw i).map u (P.post Circle j v) (fun z => by
    rw [← P.compat h, huv]; rfl)]
  exact ((pw j).map v (P.post Circle j v) (fun _ => rfl)).symm

variable [IsDirectedOrder ι] [∀ i, Space (X i)] [Space Y]

lemma disk [∀ i, DiskSpace (X i)] (pw : ∀ i, WMap (P i)) : DiskSpace Y := by
  refine DiskSpace.iff.mpr fun u =>
    (P.maps Circle).induction isClosed_wholo_fill (fun i v => ?_) u
  exact ((wholo_fill v).map (pw i)).congr
    (fun _ hz => (pw i).fill_map v ((P.maps Circle) i v) (fun _ => rfl) hz)

lemma wMap (pw : ∀ i, WMap (P i)) {g : Y → Z} (hg : Continuous g)
    (gw : ∀ i, WMap (g ∘ P i)) : WMap g := by
  let a : C(Y,Z) := ⟨_,hg⟩
  suffices h : ∀ u, g (wCenter u) = wCenter (a.comp u) from
    ⟨hg, fun u _ e => (h u).trans (congrArg _ (ContinuousMap.ext e))⟩
  intro u
  refine (P.maps Circle).induction (isClosed_eq (hg.comp continuous_wCenter)
    (continuous_wCenter.comp a.continuous_postcomp)) ?_ u
  intro i v
  rw [← (pw i).map v ((P.maps Circle) i v) (fun _ => rfl)]
  exact (gw i).map _ _ (fun _ => rfl)

lemma wMap₂ (pw : ∀ i, WMap (P i))
    {κ : Type*} [Preorder κ] [IsDirectedOrder κ]
    {X' : κ → Type*} [∀ i, MetricSpace (X' i)] [∀ i, Space (X' i)] [∀ i, WSpace (X' i)]
    {Y' : Type*} [MetricSpace Y'] [Space Y'] [WSpace Y']
    {F' : Flight X'} (P' : F'.Port Y') (pw' : ∀ i, WMap (P' i))
    {g : Y → Y' → Z} (hg : Continuous (Function.uncurry g))
    (gw : ∀ i j, WMap₂ (fun x y => g (P i x) (P' j y))) : WMap₂ g := by
  let f (u : C(Circle,Y) × C(Circle,Y')) : C(Circle,Z) :=
    ⟨_, hg.comp (u.1.continuous.prodMk u.2.continuous)⟩
  have cf : Continuous f := ContinuousMap.continuous_of_continuous_uncurry _
    (hg.comp (by fun_prop))
  have h (u : C(Circle,Y) × C(Circle,Y')) :
      g (wCenter u.1) (wCenter u.2) = wCenter (f u) := by
    refine ((P.maps Circle).times (P'.maps Circle)).induction
      (isClosed_eq (hg.comp ((continuous_wCenter.comp continuous_fst).prodMk
        (continuous_wCenter.comp continuous_snd))) (continuous_wCenter.comp cf)) ?_ u
    rintro ⟨i,j⟩ ⟨v,w⟩
    change g (wCenter ((P.maps Circle) i v)) (wCenter ((P'.maps Circle) j w)) = _
    rw [← (pw i).map v ((P.maps Circle) i v) (fun _ => rfl),
      ← (pw' j).map w ((P'.maps Circle) j w) (fun _ => rfl)]
    exact (gw i j).map _ _ _ (fun _ => rfl)
  exact ⟨hg, fun u v _ e => (h (u,v)).trans (congrArg _ (ContinuousMap.ext e))⟩

end Port
end W

namespace Port

variable {F} (P : F.Port Y)
variable {κ : Type*} {U : Ultrafilter κ} [UL.Free U] {j : κ → ι}

lemma net (hj : Tendsto j U atTop) (o : ∀ k, X (j k)) (y : Y) :
    ∃ x : ∀ k, X (j k), Tendsto (fun k => P (j k) (x k)) U (𝓝 y) := by
  obtain ⟨ε, _, pos, t⟩ := exists_seq_strictAnti_tendsto (0 : ℝ)
  have h (n : ℕ) : ∀ᶠ k in (U : Filter κ), ∃ x, dist (P (j k) x) y ≤ ε n := by
    obtain ⟨i,x,e⟩ := P.approx y (pos n)
    filter_upwards [tendsto_atTop.mp hj i] with k hk
    exact ⟨F.hop hk x, by rw [P.compat, dist_comm]; exact e.le⟩
  obtain ⟨d,td,hd⟩ := UL.diagonal h
  have _ (k) : Nonempty (X (j k)) := ⟨o k⟩
  obtain ⟨x,hx⟩ := UL.ev_choice hd
  exact ⟨x, tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ => dist_nonneg)
    hx (t.comp td))⟩

/-- The port embeds by W-isometry in any ultralimit going out the tail,
with converging basepoints. Characterization by ordinary convergence
along the filter also makes equivariance for compatible actions immediate. -/
theorem ultra [IsDirectedOrder ι] [∀ i, Space (X i)] [Space Y]
    [∀ i, WSpace (X i)] [WSpace Y] (pw : ∀ i, WMap (P i))
    (hj : Tendsto j U atTop) {o : ∀ k, X (j k)} {z : Y}
    (ho : Tendsto (fun k => P (j k) (o k)) U (𝓝 z)) :
    ∃ f : Y → UL U o, Isometry f ∧ WMap f ∧ ∀ x y,
      UL.Lim x (f y) ↔ Tendsto (fun k => P (j k) (x k)) U (𝓝 y) := by
  choose r tr using P.net hj o
  have h (y) : ∃ b : UL U o, UL.Lim (r y) b :=
    (UL.Near.of_tendsto (((tr y).dist ho).congr (fun k => (P.iso _).dist_eq ..))).lim
  choose f tf using h
  have hf : Isometry f := .of_dist_eq fun y y' => tendsto_nhds_unique
    ((tf y).dist (tf y')) (((tr y).dist (tr y')).congr fun k => (P.iso _).dist_eq ..)
  have spec x y : UL.Lim x (f y) ↔ Tendsto (fun k => P (j k) (x k)) U (𝓝 y) := by
    constructor
    · exact fun h => (tr y).congr_dist (((tf y).eq_iff h).mp rfl |>.congr
        (fun k => ((P.iso _).dist_eq ..).symm))
    · intro h
      have e := (tr y).dist h
      rw [dist_self] at e
      exact (tf y).congr_dist (e.congr fun k => (P.iso _).dist_eq ..)
  refine ⟨f,hf,⟨hf.continuous, ?_⟩,spec⟩
  intro u v huv
  obtain ⟨w,tw⟩ := (P.maps Circle).net hj (fun k => ContinuousMap.const _ (o k)) u
  have lw : UL.LimC (fun k => w k) v := by
    intro _ t ht
    rw [← huv t]
    exact (spec ..).mpr (tw.eval ht)
  refine UL.Lim.unique ((spec ..).mpr ?_) lw.wCenter
  exact ((continuous_wCenter.tendsto u).comp tw).congr fun k =>
    ((pw _).map (w k) _ (fun _ => rfl)).symm

theorem tails [IsDirectedOrder ι] {i} (x : X i) :
    ∃ V : Ultrafilter (ι × ℕ), UL.Free V ∧ ∃ j' : ι × ℕ → ι, Tendsto j' V atTop ∧
      ∃ o : ∀ k, X (j' k), ∀ k, P (j' k) (o k) = P i x := by
  have : Nonempty ι := ⟨i⟩
  let l := (atTop : Filter ι) ×ˢ (atTop : Filter ℕ)
  let V := Ultrafilter.of l
  choose j' a b using fun k : ι × ℕ => exists_ge_ge k.1 i
  exact ⟨V, ⟨Prod.snd, tendsto_snd.mono_left (Ultrafilter.of_le l)⟩, j',
    tendsto_atTop_mono a (tendsto_fst.mono_left (Ultrafilter.of_le l)),
    fun k => F.hop (b k) x, fun k => P.compat (b k) x⟩

end Port
end Flight
end OAI.NumberTheory.Transcendence.PeriodBounds.Supply
