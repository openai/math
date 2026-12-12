module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.Calibration
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing.SubdivisionCount
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PlaneOperators

/-!
# Single-orbit switches

Using joint geometry of MetricMesh.Switching and adapting its mesh choice,
fits and joint/size ingredients, here switching along edge orbits,
just one orbit at a time, with starts and stops anywhere along
the procedure.

Then the switching estimates:
* `Spin`: geometry through subdivisions. In particular `spin_pair`
  for switching with two levels of subdivision.
* `settle`: settle total cost by local costs, via schedule.
* `spin`: apply with DisplacementBound.
* `Rivet` assembly. See *Arithmetic estimates* §C.8.
Credits also as project.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
open SurfaceMetric MetricMesh OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

namespace Bobbin
universe u

variable {ι : Type} {M N R : Mesh ι}
  {e a : Edge ι} {k : ℕ}

lemma cls_left (M N : Mesh ι) (e) : cls M N (M.twin e) = cls M N e :=
  (Quotient.sound (Relation.EqvGen.rel _ _ (.inl rfl))).symm

lemma cls_right (M N : Mesh ι) (e) : cls M N (N.twin e) = cls M N e :=
  (Quotient.sound (Relation.EqvGen.rel _ _ (.inr rfl))).symm

lemma cls_iff (P : Edge ι → Prop)
    (left : ∀ e, P e → P (M.twin e))
    (right : ∀ e, P e → P (N.twin e))
    (eq : cls M N e = cls M N a) : P e ↔ P a := by
  have h : Relation.EqvGen (fun e a => M.twin e = a ∨ N.twin e = a) e a := Quotient.exact eq
  clear eq
  induction h with
  | refl => rfl
  | symm _ _ _ ih => exact ih.symm
  | trans _ _ _ _ _ i j => exact i.trans j
  | rel x y h =>
    rcases h with rfl | rfl
    · exact ⟨left _, fun h => by simpa using left _ h⟩
    · exact ⟨right _, fun h => by simpa using right _ h⟩

lemma cls_changed (eq : cls M N e = cls M N a) :
    M.twin e = N.twin e ↔ M.twin a = N.twin a :=
  cls_iff (fun x => M.twin x = N.twin x)
    (fun x h => by rw [M.twin_twin,h,N.twin_twin])
    (fun x h => by rw [N.twin_twin,← h,M.twin_twin]) eq

section Fits
variable {Y : Type*} {f : ι → ℂ → Y}

lemma traces (m : M.Closed) (n : N.Closed)
    (fm : M.Fits f) (fn : N.Fits f) : Traces M N f := by
  intro e a eq
  let g (b : Edge ι) (t) := f b.1 (edge b.2 t)
  let P (b : Edge ι) :=
    (∀ t ∈ Icc (0:ℝ) 1, g e t = g b t) ∨
    (∀ t ∈ Icc (0:ℝ) 1, g e t = g b (1-t))
  have step {D : Mesh ι} (c : D.Closed) (fit : D.Fits f)
      (b) (h : P b) : P (D.twin b) := by
    have tr := Mesh.fits_iff_edge.mp fit b (c.notMem _)
    unfold Mesh.swap at tr
    split at tr
    · rcases h with h|h
      · exact .inr fun t ht => (h t ht).trans (tr t ht)
      · exact .inl fun t ht => (h t ht).trans (by simpa using tr _ (one_sub_mem ht))
    · rcases h with h|h
      · exact .inl fun t ht => (h t ht).trans (tr t ht)
      · exact .inr fun t ht => (h t ht).trans (tr _ (one_sub_mem ht))
  exact (cls_iff P (step m fm) (step n fn) eq).mp (.inl fun _ _ => rfl)

lemma mid (m : M.Closed) (n : N.Closed)
    (fm : M.Fits f) (fn : N.Fits f)
    (eq : cls M N e = cls M N a) : Mesh.atMid f e = Mesh.atMid f a :=
  (cls_iff (fun x => Mesh.atMid f e = Mesh.atMid f x)
    (fun _ h => h.trans (fm.atMid m _))
    (fun _ h => h.trans (fn.atMid n _)) eq).mp rfl

variable {s : Set (Quotient (relation M N))}

lemma Setting.fits (set : Setting M N s R)
    (m : M.Closed) (n : N.Closed) (sg : M.neg = N.neg)
    (fm : M.Fits f) (fn : N.Fits f) : R.Fits f := by
  intro e _ t ht
  unfold Mesh.side
  rw [set.2.1,set.2.2]
  by_cases h : cls M N e ∈ s
  · rw [ite_eq_left h,sg]
    exact fn (n.notMem e) t ht
  · rw [ite_eq_right h]; exact fm (m.notMem e) t ht

lemma Setting.bounded (set : Setting M N s R)
    (m : M.Closed) (n : N.Closed) (sg : M.neg = N.neg)
    (j : M.Joint N k) : R.Bounded k := by
  apply Mesh.Joint.bounded (N := N)
  intro i z
  obtain ⟨P,pm,pn,w⟩ := j i z
  exact ⟨P,set.fits m n sg pm pn,pn,w⟩

end Fits

lemma available (M N : Mesh ι) (s : Set (Quotient (relation M N))) :
    ∃ R, Setting M N s R := by
  classical
  exact ⟨{
    neg := M.neg
    rim := ∅
    twin e := if cls M N e ∈ s then N.twin e else M.twin e
    invol e := by
      by_cases h : cls M N e ∈ s <;> simp [h,cls_left,cls_right]
    fixed := fun _ h => h.elim
  },rfl,rfl, fun _ => rfl⟩

lemma class_bound (m : M.Closed) (n : N.Closed)
    (j : M.Joint N k) (q) : {e | cls M N e = q}.ncard ≤ k := by
  obtain ⟨e,rfl⟩ := Quotient.exists_rep q
  obtain ⟨P,pm,pn,pe,fin,b⟩ := j e.1 (edge e.2 (1/2))
  have sm (a) : M.side a (1/2) = edge a.2 (1/2) := by unfold Mesh.side; split <;> norm_num
  refine le_trans (ncard_le_ncard_of_injOn (fun a => (a.1,M.side a (1/2))) ?_ ?_ fin) b
  · intro a eq
    rw [sm]
    exact ⟨edge_mem _ (by norm_num), Eq.mpr (mid m n pm pn eq) pe⟩
  · intro a _ c _ eq
    exact (M.side_inj (by norm_num) (Prod.mk.inj eq).1 (Prod.mk.inj eq).2).1

lemma count_le [Finite ι] (M N : Mesh ι) : count M N ≤ (M.difference N).ncard :=
  ncard_image_le (toFinite _)

theorem schedule [Finite ι] (m : M.Closed) (n : N.Closed)
    (sg : M.neg = N.neg) (j : M.Joint N k)
    {X : Type u} [MetricSpace X] {f : ι → ℂ → X}
    (fm : M.Fits f) (fn : N.Fits f)
    {L : ℝ≥0} (lip : FaceLip L f)
    {radius switches : ℝ}
    (rad : L * 2 ≤ radius)
    (c : (M.difference N).ncard ≤ switches) :
    Schedule k M N f switches radius where
  howMany := le_trans (by exact_mod_cast count_le M N) c
  bounded := class_bound m n j
  near e a eq t ht := by
    change dist _ (Mesh.atMid f a) ≤ _
    rw [← mid m n fm fn eq, Mesh.atMid]
    have x := edge_mem e.2 ht
    have y := edge_mem e.2 (t := 1/2) (by norm_num)
    exact ((lip _).dist_le_mul _ x _ y).trans
      ((mul_le_mul_of_nonneg_left (dist_le_two x y) L.coe_nonneg).trans rad)
  constant q hq e eq := by
    obtain ⟨a,ne,rfl⟩ := hq
    exact fun h => ne ((cls_changed eq).mp h)
  available := available M N
  start := ⟨m,rfl, fun _ => by simp⟩
  stop := ⟨n,sg.symm,fun e => by
    split
    · rfl
    rename_i bad
    exact (not_not.mp (fun ne => bad ⟨e,ne,rfl⟩)).symm⟩
  any set := ⟨set.bounded m n sg j,set.fits m n sg fm fn⟩

theorem ticket [Finite ι] (m : M.Closed) (n : N.Closed)
    (sg : M.neg = N.neg) (j : M.Joint N k)
    {X : Type u} {f : ι → ℂ → X} (fm : M.Fits f) (fn : N.Fits f)
    {T : Mesh ι → ℝ} {D} (sw : Mesh.SwitchBound k M.neg f T D) :
    TicketBound M N T D := by
  intro s q R R' r r'
  have sub : R.difference R' ⊆ {e | cls M N e = q} := by
    intro e h
    by_contra ne
    apply h
    rw [r.2.2,r'.2.2]
    have ne' : cls M N e ≠ q := ne
    have iff : cls M N e ∈ insert q s ↔ cls M N e ∈ s := by simp [ne']
    by_cases m : cls M N e ∈ s
    · rw [ite_eq_left m,ite_eq_left (iff.mpr m)]
    · rw [ite_eq_right m,ite_eq_right (iff.not.mpr m)]
  obtain ⟨a,rfl⟩ := Quotient.exists_rep q
  exact sw R R' r.1 r'.1 r.2.1 r'.2.1
    (r.fits m n sg fm fn) (r'.fits m n sg fm fn)
    (r.bounded m n sg j) (r'.bounded m n sg j)
    ((ncard_le_ncard sub).trans (class_bound m n j _))
    (Mesh.atMid f a) (fun _ e => mid m n fm fn (sub e))

public theorem Code.of_prerequisites
    [HolePlacement.{u}] [FixedHoles] [MeshCosts.ConformalMeshes] [WeakCalculus.EdgeCharts] [Charge.{u}] :
    Code.{u} where
  shore := Slant.Facets.shore
  rev := Slant.Facets.rev
  layers := Slant.layers
  tiles := Slant.tiles
  traces {_ι _κ _τ _M P _R _R' s _t} hs h h' {_S p} hp := by
    have a := hs.fits hp
    have b := h.fits (a.stack a.rev)
    have c := h'.fits (P.fits_split (s.prev p))
    exact ⟨Bobbin.traces h.closed h'.closed b c, fun set => set.fits h.closed h'.closed
      (h.same_color h' (Mesh.neg_stack_eq_split rfl)) b c⟩
  fees := Bobbin.fees
  blocks := by
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ m hg hw _ _ tag _ hn
    exact Bobbin.blocks m hg hw hn (Equiv.sigmaFiberEquiv tag).bijective

/-! ## Uniform fee estimate, given the switching geometry -/

/-- Geometry during the procedure. -/
public structure Spin (k : ℕ) {X : Type u} [MetricSpace X]
    (M N : Mesh ι) (g : Cloth ι) (f : ι → ℂ → X) (L h : ℝ) : Prop where
  joint : M.Joint N k
  closed : M.Closed
  closed' : N.Closed
  fits : M.Fits f
  fits' : N.Fits f
  smooth : g.Smooth
  bound : g.Bounded k
  lip : FaceLip (k * L * h : ℝ).toNNReal f
  size : Nat.card ι * h^2 ≤ k
  nn : 0 ≤ L
  pos : 0 < h

/-- Ready for switching. -/
public structure Ready (k : ℕ) {X : Type u} [MetricSpace X]
    (M N : Mesh ι) (g : Cloth ι) (f : ι → ℂ → X) (L h A : ℝ) : Prop
    extends Spin k M N g f L h where
  sign : M.neg = N.neg
  large : 0 < A
  count : (M.difference N).ncard ≤ k / (A * h^2)

-- Finite induction as OAI.NumberTheory.Transcendence.Schanuel.Cylinder.Poly (private telescope);
-- here Set.Finite and setting relation.
lemma Schedule.fare [Finite ι] {X : Type u} [MetricSpace X] {f : ι → ℂ → X}
    {n rad D : ℝ} {T : Mesh ι → ℝ}
    (a : Schedule k M N f n rad) (b : TicketBound M N T D) :
    |T M - T N| ≤ count M N * D := by
  suffices ∀ s, s.Finite → ∀ R, Setting M N s R → |T M - T R| ≤ s.ncard * D
    from this _ ((toFinite _).image _) _ a.stop
  intro s fin
  induction s, fin using Set.Finite.induction_on with
  | empty =>
    intro R r
    have : R = M := Mesh.ext r.2.1 (by funext e; rw [r.2.2]; simp) (r.1.trans a.start.1.symm)
    simp [this]
  | @insert q s h hs ih =>
    intro R r
    obtain ⟨P,p⟩ := a.available s
    rw [ncard_insert_of_notMem h hs,Nat.cast_add,Nat.cast_one,add_one_mul]
    exact (abs_sub_le _ _ _).trans (add_le_add (ih P p) (b p r))

public theorem settle [Finite ι] {X : Type u} [MetricSpace X]
    {g : Cloth ι} {f : ι → ℂ → X} {L h A D : ℝ}
    (a : Ready k M N g f L h A) (d : 0 < D) :
    let p := (k * L * h : ℝ).toNNReal
    let C := D * k^2
    Schedule k M N f (k / (A * h^2)) (2*k*L*h) ∧
    count M N * (C * L^2 * h^2) ≤ k*C * L^2 / A ∧
    ∀ {T}, Mesh.SwitchBound k M.neg f T (D * (p:ℝ)^2) →
      TicketBound M N T (C * L^2 * h^2) ∧
      |T M - T N| ≤ k*C * L^2 / A := by
  intro p C
  have hL := a.nn
  have hh := a.pos
  have ha := a.large
  have pe : (p : ℝ) = k * L * h := Real.coe_toNNReal _ (by positivity)
  have s := schedule a.closed a.closed' a.sign a.joint a.fits a.fits' a.lip
    (radius := 2*k*L*h) (by rw [pe]; exact le_of_eq (by ring)) a.count
  have cost : 0 ≤ C * L^2 * h^2 := by positivity
  have price : count M N * (C * L^2 * h^2) ≤ k*C * L^2 / A :=
    (mul_le_mul_of_nonneg_right s.howMany cost).trans_eq (by field_simp)
  refine ⟨s,price,?_⟩
  intro T sw
  rw [pe, show D * (k*L*h)^2 = C * L^2 * h^2 by unfold C; ring] at sw
  have t : TicketBound M N T (C * L^2 * h^2) :=
    ticket a.closed a.closed' a.sign a.joint a.fits a.fits' sw
  exact ⟨t,(s.fare t).trans price⟩

/-- Applying `DisplacementBound` on any step. Like `cheap` in `Flip`,
there for fixed recipes using a different version of the gluing lemma.
Constants uniform, in particular independent of the number of faces
in the fine mesh. -/
theorem spin [HolePlacement.{u}] [FixedHoles] [MeshCosts.ConformalMeshes]
    (glue : DisplacementBound.{u}) (hk : 2 ≤ k) (ρ σ : ℝ) (pr : 0 < ρ) (ps : 0 < σ) :
    ∃ C > (0:ℝ), ∀
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [Nonempty X] [PureSpace X]
      {ι : Type} [Finite ι] {M N : Mesh ι} {g : Cloth ι} {f : ι → ℂ → X}
      {L h A : ℝ},
      Ready k M N g f L h A →
      Turns k C ρ σ M N g f L h A := by
  have one : 1 ≤ k := by omega
  have one' : (1:ℝ≥0) ≤ k := by exact_mod_cast one
  have pos : (0:ℝ) < k := by exact_mod_cast one
  obtain ⟨D,d,zip⟩ := glue k k ρ σ one' pr ps
  let C : ℝ := D * k^2
  have cp : 0 < C := by unfold C; positivity
  refine ⟨C,cp,?_⟩
  intro X _ _ _ _ _ _ _ τ _ M N g f L h A a
  have hL := a.nn
  have hh := a.pos
  let p := (k * L * h : ℝ).toNNReal
  have pe : (p : ℝ) = k * L * h := Real.coe_toNNReal _ (by positivity)
  obtain ⟨s,price,pay⟩ := settle a d
  refine ⟨one,a.joint.bounded,a.smooth,a.bound,a.lip,a.sign.symm, s,price,?_⟩
  intro w r holes x hx T
  apply pay
  intro R J hm hn em en fm fn bm bn few y near
  obtain ⟨_,_,_,_,_,_,m,ms⟩ := Pack.make (by rw [em]; exact holes.packed) hm a.smooth
  obtain ⟨_,_,_,_,_,_,n,ns⟩ := Pack.make (by rw [en]; exact holes.packed) hn a.smooth
  unfold T
  rw [(fees m holes.positive ms _).2,(fees n holes.positive ns _).2]
  have id (v z : ℂ) : dist v z ≤ ((k:ℝ≥0) : ℝ) * dist v z :=
    le_mul_of_one_le_left dist_nonneg (by exact_mod_cast one')
  have shape : Aspect (fun _ : τ => 1) k := ⟨one',fun _ => id,fun _ => id⟩
  have lip : ShapeLip (fun _ : τ => 1) (p*1) f := by
    rw [mul_one]
    exact fun _ => (a.lip _).dist_le_mul
  refine (zip (a := y) m n (em.trans en.symm) bm bn (by simpa using a.bound)
    few holes.positive ms ns holes.radius holes.widths shape lip fm fn ?_ x hx).trans_eq ?_
  · intro e he t ht
    rw [← near e he]
    refine (s.near e e rfl t ht).trans ?_
    rw [pe]
    push_cast
    rw [mul_one,← mul_assoc,← mul_assoc]
    gcongr
    exact_mod_cast hk
  · rw [NNReal.coe_one,one_pow,mul_one]

/-! ## Spin geometry through subdivisions -/

variable {κ : Type} {s : Slant ι κ}
  {g : Cloth ι} {K L h t : ℝ} {R R' : Mesh κ}

lemma bound_weaken {P : ℝ} (sm : g.Smooth) (b : g.Bounded K) (le : K ≤ P) :
    g.Bounded P :=
  fun i z hz => (b i z hz).trans (mul_le_mul_of_nonneg_right le (sm.pos i z hz).le)

lemma Cut.bounded (a : Cut M R K t s) {p : ℝ} (hp : 0 ≤ p)
    (sm : g.Smooth) (b : g.Bounded p) :
    (s.cloth g).Bounded (p*K^2) := by
  intro j z hz
  apply (Op.ellipticity ((a.toStrokes.smooth sm).pos j z hz) (by positivity)).mpr
  obtain ⟨c,hc,d⟩ := (Op.ellipticity (sm.pos (s.host j) _ (a.maps j hz)) hp).mp
    (b _ _ (a.maps j hz))
  have hk := a.pos
  have ht := a.step
  refine ⟨c*(t/K), by positivity, fun v => ?_⟩
  have tint (b) (x) : ‖Slant.tint b x‖ = ‖x‖ := by cases b <;> simp [Slant.tint]
  unfold Slant.cloth
  rw [ContinuousLinearMap.comp_apply,tint]
  constructor
  · rw [mul_assoc,div_mul_eq_mul_div]
    exact le_trans
      (mul_le_mul_of_nonneg_left ((div_le_iff₀' hk).mpr (a.scale.base ..)) hc.le)
      (d _).1
  · exact (d (s.op j v)).2.trans
      ((mul_le_mul_of_nonneg_left (a.scale.top ..) (by positivity)).trans_eq (by field_simp))

/-- Requirements on a new geometry bound for a subdivision step. -/
structure Inflate (K : ℝ) (k n : ℕ) : Prop where
  two : 2 ≤ n
  joint : k * Cut.localCap K ≤ n
  coast : k * Cut.coastCap K ≤ n
  area : k * Cut.areaCap K ≤ n
  bound : k * K^2 ≤ n
  lip : k * K ≤ n

lemma inflate (K k) : ∃ n, Inflate K k n := by
  suffices ∀ᶠ n in atTop, Inflate K k n from this.exists
  have tall (B : ℝ) : ∀ᶠ n : ℕ in atTop, B ≤ n :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop B)
  filter_upwards [eventually_ge_atTop 2, eventually_ge_atTop (k * Cut.localCap K),
    tall (k * Cut.coastCap K), tall (k * Cut.areaCap K), tall (k * K^2), tall (k * K)]
    with n b u v w x y
  exact ⟨b,u,v,w,x,y⟩

variable {n : ℕ} {X : Type u} [MetricSpace X] {f : ι → ℂ → X}

lemma Spin.finer [Finite ι] [Finite κ]
    (p : Spin k M N g f L h)
    (a : Cut M R K t s) (b : s.Facets N R')
    (i : Inflate K k n) :
    Spin n R R' (s.cloth g) (s.prev f) L (h*t) where
  nn := p.nn
  pos := mul_pos p.pos a.step
  closed := a.closed
  closed' := b.closed
  joint := (a.joint b p.joint).mono i.joint
  fits := a.toFacets.fits p.fits
  fits' := b.fits p.fits'
  smooth := a.toStrokes.smooth p.smooth
  bound := bound_weaken (a.toStrokes.smooth p.smooth)
    (a.bounded (by positivity) p.smooth p.bound) i.bound
  lip j := by
    apply (a.toStrokes.lip a.scale p.lip j).weaken
    apply Real.toNNReal_le_toNNReal
    have nn := p.nn
    have pos := p.pos
    rw [Real.coe_toNNReal _ (by positivity)]
    calc
      _ = k*K * L * (h*t) := by ring
      _ ≤ _ := by have := a.step; gcongr; exact i.lip
  size := calc
    _ = (Nat.card κ * t^2) * h^2 := by ring
    _ ≤ (Nat.card ι * Cut.areaCap K) * h^2 := mul_le_mul_of_nonneg_right a.area (sq_nonneg _)
    _ = (Nat.card ι * h^2) * Cut.areaCap K := by ring
    _ ≤ k * Cut.areaCap K :=
      mul_le_mul_of_nonneg_right p.size (sq_nonneg _)
    _ ≤ _ := i.area

def first (n : ℕ) (K : ℝ) := max (n*6) ⌈K⌉₊

lemma start [Finite ι] {L : ℝ≥0}
    (hk : 1 ≤ K) (d : Nat.card ι ≤ n) (m : M.Closed) (n' : N.Closed)
    (sm : g.Smooth) (b : g.Bounded K)
    (lip : FaceLip L f) (fm : M.Fits f) (fn : N.Fits f) :
    Spin (first n K) M N g f L 1 := by
  have ge : K ≤ first n K :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right ..)
  have size : Nat.card ι * 6 ≤ first n K :=
    (Nat.mul_le_mul_right _ d).trans (le_max_left ..)
  exact {
    nn := L.coe_nonneg
    pos := zero_lt_one
    size := by simp; omega
    closed := m
    closed' := n'
    joint := (Mesh.joint M N).mono size
    fits := fm
    fits' := fn
    smooth := sm
    bound := bound_weaken sm b ge
    lip j := (lip j).weaken (by
      rw [mul_one]
      exact NNReal.coe_le_coe.mp
        ((le_mul_of_one_le_left L.coe_nonneg (hk.trans ge)).trans (le_max_left ..)))
  }

lemma Spin.together {g' : Cloth ι}
    (p : Spin k M N g f L h)
    (p' : Spin k M N g' f L h) :
    Spin (k*2) (M.stack N) M.split (doubled g g') (f ∘ Prod.fst) L h := by
  have sm : (doubled g g').Smooth :=
    ⟨by rintro ⟨j, - | -⟩; exact p.smooth.contDiff _; exact p'.smooth.contDiff _,
     by rintro ⟨j, - | -⟩; exact p.smooth.pos _; exact p'.smooth.pos _⟩
  have b : (doubled g g').Bounded k := by
    rintro ⟨j, - | -⟩
    · exact p.bound _
    · exact p'.bound _
  have le : (k : ℝ) ≤ (k*2 : ℕ) := by exact_mod_cast show k ≤ k*2 by omega
  exact {
    nn := p.nn
    pos := p.pos
    size := by
      rw [Nat.card_prod]
      simpa [mul_right_comm (Nat.card ι : ℝ) 2] using
        (mul_le_mul_of_nonneg_right p.size (by norm_num : (0:ℝ) ≤ 2))
    closed := p.closed.stack p.closed'
    closed' := M.closed_split
    fits := p.fits.stack p.fits'
    fits' := M.fits_split f
    joint := p.joint.stack
    smooth := sm
    bound := bound_weaken sm b le
    lip i := (p.lip i.1).weaken (by
      have nn := p.nn
      have := p.pos
      apply Real.toNNReal_le_toNNReal
      gcongr)
  }

variable {A : ℝ}

lemma Spin.ready [Finite ι] [Finite κ]
    (p : Spin k M N g f L (A*h)) (sg : M.neg = N.neg)
    (hk : 1 ≤ K) (ha : 1 ≤ A) (hh : 0 < h)
    (scale : Scale K A⁻¹ s.op) (a : s.Facets M R) (b : s.Facets N R')
    (i : Inflate K k n) :
    Ready n R R' (s.cloth g) (s.prev f) L h A := by
  have a0 : 0 < A := zero_lt_one.trans_le ha
  let q : Cut M R K A⁻¹ s := ⟨a,scale,by positivity,hk⟩
  have spin := p.finer q b i
  rw [show A*h*A⁻¹ = h by field_simp] at spin
  refine ⟨spin,a.same_color b sg,a0,(le_div_iff₀ (by positivity)).mpr ?_⟩
  calc
    _ = ((R.difference R').ncard * A⁻¹) * (A*h)^2 := by field_simp
    _ ≤ (Nat.card ι * Cut.coastCap K) * (A*h)^2 :=
      mul_le_mul_of_nonneg_right (q.coast b sg (inv_le_one_of_one_le₀ ha)) (sq_nonneg _)
    _ = (Nat.card ι * (A*h)^2) * Cut.coastCap K := by ring
    _ ≤ _ :=
      (mul_le_mul_of_nonneg_right p.size (by unfold Cut.coastCap; positivity)).trans i.coast

public theorem spin_pair (n : ℕ) (K : ℝ) (hk : 1 ≤ K) :
    ∃ m ≥ 2, ∀
      {ι κ τ : Type} [Finite ι] [Finite κ] [Finite τ]
      {X : Type u} [MetricSpace X]
      {M N : Mesh ι} {P Q : Mesh κ} {R R' : Mesh τ}
      {g g' : Cloth ι} {f : ι → ℂ → X} {L : ℝ≥0}
      {A h : ℝ} {s : Slant ι κ} {t : Slant (κ × Bool) τ},
      Nat.card ι ≤ n → M.Closed → N.Closed →
      g.Smooth → g'.Smooth → g.Bounded K → g'.Bounded K →
      FaceLip L f → M.Fits f → N.Fits f →
      1 ≤ A → 0 < h → Scale K (A*h) s.op → Scale K A⁻¹ t.op →
      s.Facets M P → s.Facets N Q → Q.neg = P.rev.neg →
      t.Facets (P.stack Q) R → t.Facets P.split R' →
      Ready m R R' (t.cloth (doubled (s.cloth g) (s.cloth g')))
        (t.prev (s.prev f ∘ Prod.fst)) L h A := by
  obtain ⟨k,i⟩ := inflate K (first n K)
  obtain ⟨m,j⟩ := inflate K (k*2)
  refine ⟨m,j.two,?_⟩
  intro ι κ τ _ _ _ X _ M N P Q R R' g g' f L A h s t
    d mc nc sm sm' b b' lip fm fn ha hh sa ta a e sg tr tr'
  have a0 := zero_lt_one.trans_le ha
  let cut : Cut M P K (A*h) s := ⟨a,sa,by positivity,hk⟩
  have pair :=
    ((start hk d mc nc sm b lip fm fn).finer cut e i).together
    ((start hk d mc nc sm' b' lip fm fn).finer cut e i)
  rw [one_mul] at pair
  exact pair.ready (Mesh.neg_stack_eq_split sg) hk ha hh ta tr tr' j

public theorem Rivet.of_prerequisites [HolePlacement.{u}] [FixedHoles] [MeshCosts.ConformalMeshes]
    (glue : DisplacementBound.{u}) : Rivet.{u} where
  single n K hk := by
    obtain ⟨k,i⟩ := inflate K (first n K)
    refine ⟨k,fun ρ σ pr ps => ?_⟩
    obtain ⟨C,c,go⟩ := spin glue i.two ρ σ pr ps
    refine ⟨C,c,?_⟩
    intro X _ _ _ _ _ _ _ ι κ _ _ M N R R' g f L m s
      d mc nc sg sm b lip fm fn hm scale a b'
    have m0 := zero_lt_one.trans_le hm
    have pos : 0 < m⁻¹ := by positivity
    have p := start hk d mc nc sm b lip fm fn
    rw [← mul_inv_cancel₀ m0.ne'] at p
    exact go (p.ready sg hk hm pos scale a b' i)
  twin n K hk := by
    obtain ⟨m,hm,pair⟩ := spin_pair.{u} n K hk
    refine ⟨m,fun ρ σ pr ps => ?_⟩
    obtain ⟨C,c,go⟩ := spin glue hm ρ σ pr ps
    refine ⟨C,c,?_⟩
    intro X _ _ _ _ _ _ _ ι κ τ _ _ _ M P R R' g g' f L A h s t
      d mc sm sm' b b' lip fm ha hh sa ta a tr tr' _v
    exact go (pair d mc mc.rev sm sm' b b' lip fm fm.rev ha hh sa ta a a.rev rfl tr tr')

end Bobbin
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshGluing
