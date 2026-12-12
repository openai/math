module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.Compatibility
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.AsymmetricGluing
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.VertexData
import all OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation.IsotopyExtension
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.BoundaryRegularity

/-!
# Compatible subdivisions theorem

*Arithmetic estimates* §C7 (6518), smooth triangulation.

Combine the parades of the finer pieces to a parade of the coarse piece,
by saturating the markings. Sew there, carrying along the finer parades.

Refactor: Crown, GlueProof now use this, not the other way round.
Strengthenings of my Threader, Dial moved there;
the constructions of Piece.triangulable (Crown), Swatch.draw
and Plan.draw (GlueProof) enhanced here and now replaced there.
Centering moved here from GlueProof; now asymmetrically if desired
(AsymmetricGluing), via my Kinetic (use private lemma on interval motions).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation

open Filter Set MetricMesh Topology
open scoped ContDiff

variable {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
  {c : Coordinates S} {U : Set S} {π : T → S}

local notation "I" => Icc (0:ℝ) 1

private lemma ticked_empty (c : Coordinates S) (U : Set S) (π : T → S) (A : Set T) :
    Ticked c U π A (fun i : Empty => i.elim) {0,1} :=
  ⟨⟨fun i => i.elim, fun i => i.elim, fun i => i.elim, fun {i} => i.elim⟩,
    ⟨insert_subset (by simp) (by simp), by simp, by simp, by simp⟩,
    fun i => i.elim⟩

namespace Cuts

variable (C : Cuts c U π) {ν : C.α → Type} {A : Set T}

abbrev total (t : ∀ a, ν a → ℂ → C.R a) (i : Sigma ν) :=
  C.f i.1 ∘ t i.1 i.2

/-- Simultaneous parades. -/
structure Both (A : Set T) (t : ∀ a, ν a → ℂ → C.R a) : Prop where
  marks (a) : C.mark a ⊆ C.f a ⁻¹' A
  finer (a) : Parade c (C.V a) (C.σ a) (C.f a ⁻¹' A) (t a)
  coarse : Parade c U π A (C.total t)

lemma gold (a) {t} (g : SmoothFaceParam c (C.σ a) (C.f a ⁻¹' A) t) :
    SmoothFaceParam c π A (C.f a ∘ t) := by
  have e := (C.projects a).eq
  rw [← e] at g
  exact ⟨⟨g.block,g.vertex,g.hit⟩,g.model⟩

lemma preimage_finite (a) (fin : A.Finite) : (C.f a ⁻¹' A).Finite := by
  refine (fin.biUnion (fun y _ => (C.piece a).finite (π y))).subset ?_
  intro x hx
  exact mem_biUnion hx (congrFun (C.projects a).eq.symm x)

variable [T2Space S]

/-- Saturate markings and combine the parades.
Using CutCalibration after a preliminary sewing, to re-use the dissection proof. -/
lemma both [CutCalibration.{0}] (hu : Cutting c U) (hp : Piece U π) :
    ∃ B : Set T, B.Finite ∧ ∀ A, B ⊆ A → A.Finite →
      ∃ (ν : C.α → Type) (_ : ∀ a, Finite (ν a)) (t : ∀ a, ν a → ℂ → C.R a), C.Both A t := by
  obtain ⟨B₀,f₀,w⟩ := hp.parade hu
  choose B f make using fun a => (C.piece a).parade (C.cut a)
  refine ⟨B₀ ∪ ⋃ a, C.f a '' (B a ∪ C.mark a),
    f₀.union (finite_iUnion fun a => ((f a).union (C.finite a)).image _), ?_⟩
  intro A sub fin
  obtain ⟨_,_,_,coarse⟩ := w A (subset_union_left.trans sub) fin
  have pull (a) : B a ∪ C.mark a ⊆ C.f a ⁻¹' A :=
    fun x hx => sub (.inr (mem_iUnion.mpr ⟨a, mem_image_of_mem _ hx⟩))
  have finer (a) :
      ∃ (ν : Type) (_ : Finite ν) (t : ν → ℂ → C.R a) (M : Mesh ν),
        Parade c (C.V a) (C.σ a) (C.f a ⁻¹' A) t ∧ FineTri c (C.V a) (C.σ a) M t := by
    obtain ⟨ν,inst,t,h⟩ := make a _ (subset_union_left.trans (pull a)) (C.preimage_finite a fin)
    obtain ⟨M,g⟩ := h.bindings
    obtain ⟨u,r,fits,_⟩ := g.sew (ticked_empty ..)
    exact ⟨ν,inst,u,M,r.toParade,r.fine fits⟩
  choose ν fν t M par tri using finer
  have info := CutCalibration.info.{0} hu hp
  have stripes (a) := info.finer (C.sub a) (C.cut a) (C.piece a) (C.projects a)
    (tri a).toSmoothTri
  have d := info.combine C.sep C.dense stripes
  refine ⟨ν,fν,t,(fun a => subset_union_right.trans (pull a)), par,
    ⟨fun i => C.gold i.1 ((par i.1).good _), fun i => (d.plot i).continuous,
     fun i _ hz => C.sub i.1 ((stripes i.1).core i.2 hz), d.disjoint, fun {_} _ => d.cover _⟩,
    hu,hp,fin,coarse.walls⟩

variable {C} [∀ a, Finite (ν a)] {t : ∀ a, ν a → ℂ → C.R a}

/-- Given simultaneous parades and a sewing at the coarse piece:
it's also a sewing at the finer pieces (with fewer twin pairs). -/
lemma Both.shared {M} (h : C.Both A t)
    (g : Bindings c U π A (C.total t) M) (fits : M.Fits (C.total t)) :
    C.Shared M (C.total t) := by
  refine ⟨ν,inferInstance,Equiv.refl _, ?_⟩
  intro a
  obtain ⟨N,b⟩ := (h.finer a).bindings
  let j (e : Edge (ν a)) : Edge (Sigma ν) := (⟨a,e.1⟩,e.2)
  have inj : Function.Injective j := by
    rintro ⟨i,k⟩ ⟨l,n⟩ h
    simpa [j] using h
  have total (e) : stroke (C.total t) (j e) = C.f a ∘ stroke (t a) e := rfl
  have link (e) (he : e ∉ N.rim) : j e ∉ M.rim ∧ M.twin (j e) = j (N.twin e) := by
    have ne : j e ≠ j (N.twin e) := fun q => he ((b.rim_eq e).mpr (inj q.symm))
    obtain ⟨x,hx⟩ := (nonempty_Ioo.mpr zero_lt_one).image (stroke (C.total t) (j e))
    have q : j (N.twin e) = M.twin (j e) :=
      (g.link ne x hx).mp (by rwa [total,image_comp,b.stroke_twin,← image_comp,← total])
    exact ⟨fun r => ne (q.trans (M.fixed r)).symm,q.symm⟩
  refine ⟨N,t a,b.fine ?_, fun x hx => b.vertices (h.marks a hx), fun _ => rfl, link⟩
  intro e he s hs
  rw [b.side,b.side]
  change stroke (t a) e s = stroke (t a) (N.twin e) (1-s)
  obtain ⟨r,hr,eq⟩ : stroke (t a) e s ∈ stroke (t a) (N.twin e) '' I := by
    rw [b.stroke_twin_closed]; exact mem_image_of_mem _ hs
  rw [← eq]
  congr 1
  have q := fits (link e he).1 s hs
  rw [g.side,g.side,(link e he).2] at q
  exact g.stroke_inj (j (N.twin e)) hr (one_sub_mem hs) ((congrArg (C.f a) eq).trans q)

lemma Both.sew {κ : Type} {b : κ → ℝ → T} {D : Set ℝ}
    (h : C.Both A t) (k : Ticked c U π A b D) :
    ∃ (ι : Type) (_ : Finite ι) (M : Mesh ι) (p : ι → ℂ → T),
      FineTri c U π M p ∧ C.Shared M p ∧ Respects c U π M p b D ∧
      ∀ v ∈ A, ∃ i j, p i (corner j) = v := by
  obtain ⟨M,g⟩ := h.coarse.bindings
  obtain ⟨F,w,fixed,d,fits,r⟩ := g.sew_twirl k
  have h' : C.Both A (fun a i => t a i ∘ F ⟨a,i⟩) :=
    ⟨h.marks, fun a => (h.finer a).twirl (fun i => w ⟨a,i⟩) (fun i => fixed _), d.toParade⟩
  exact ⟨_,inferInstance,M,_,d.fine fits,h'.shared d fits,r,fun _ hx => d.vertices hx⟩

lemma reseam [CutCalibration.{0}] (C : Cuts c U π) (hu : Cutting c U) (hp : Piece U π) :
    C.HasMatchingSubdivision := by
  obtain ⟨B,f,both⟩ := C.both hu hp
  constructor
  · obtain ⟨_,inst,_,h⟩ := both B Subset.rfl f
    obtain ⟨ι,i,M,p,m,s,_⟩ := h.sew (ticked_empty ..)
    exact ⟨ι,i,M,p,m,s⟩
  · intro κ _ b S sides finite
    obtain ⟨D₀,m,tick⟩ := sides.tick (f.union finite)
    refine ⟨D₀,m,fun D md subD => ?_⟩
    obtain ⟨A,sub,fin,k⟩ := tick D md subD
    obtain ⟨_,inst,_,h⟩ := both A (subset_union_left.trans sub) fin
    obtain ⟨ι,i,M,p,m,s,r,v⟩ := h.sew k
    exact ⟨ι,i,M,p,m,s,r,fun x hx => v _ (sub (.inr hx))⟩

end Cuts

/-! ## Centering the parameters -/

lemma uniq_glue : UniqueDiffOn ℝ (Icc (0:ℝ) 1) := uniqueDiffOn_Icc zero_lt_one

lemma Dial.invert {f i : ℝ → ℝ} (h : Dial f)
    (di : ContDiffOn ℝ ∞ i I) (left : LeftInvOn i f I) :
    ∃ g, Dial g ∧ LeftInvOn g f I := by
  obtain ⟨g,d,q⟩ := extend_Icc di
  have v : LeftInvOn g f I := fun _ hx => (q (h.maps hx)).trans (left hx)
  refine ⟨g, ⟨d, ?_, ?_, ?_⟩, v⟩
  · simpa [h.zero] using v (show (0:ℝ) ∈ I by simp)
  · simpa [h.one] using v (show (1:ℝ) ∈ I by simp)
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := h.image.symm.subset hy
    have l := ((d.differentiable (by simp) _).hasDerivAt.comp x
      (h.smooth.differentiable (by simp) _).hasDerivAt).hasDerivWithinAt (s := I)
    have s := (uniq_glue x hx).eq_deriv _ l
      ((hasDerivWithinAt_id x I).congr v (v hx))
    exact pos_of_mul_pos_left (by rw [s]; exact one_pos) (h.pos hx).le

/-! Use a weighted average as common parameter measured forwards along each side;
the new side parametrizations use its inverse. -/

def meanTime (r : ℝ) (f : ℝ → ℝ) (s : ℝ) := (1-r)*s + r*(1-f s)

lemma Flip.adjust {f} (h : Flip f) {r} (hr : r ∈ I) :
    ∃ g, Dial g ∧ InvOn g (meanTime r f) I I := by
  have pos : ∀ s ∈ I, 0 < derivWithin (fun s => 1-f s) I s := by
    intro s hs
    have d := (h.smooth.differentiableOn (by simp) s hs).hasDerivWithinAt
    rw [(d.const_sub 1).derivWithin (uniq_glue s hs)]
    exact neg_pos.mpr (h.neg s hs)
  obtain ⟨m,d⟩ := intervalMotion (contDiffOn_const.sub h.smooth)
    ⟨by simp [h.zero], by simp [h.one]⟩ pos
  have rev : ContDiffOn ℝ ∞ (m.rev r) I := fun s hs =>
    ((m.rev_smooth hr hs).comp s (contDiffAt_const.prodMk contDiffAt_id)).contDiffWithinAt
  obtain ⟨g,G,v⟩ := (d.dial hr).invert rev (m.inverses hr).1
  have q : EqOn (m.run r) (meanTime r f) I := fun _ hs => d.interp r hs
  refine ⟨g,G,fun s hs => by rw [← q hs]; exact v hs, fun s hs => ?_⟩
  obtain ⟨t,ht,rfl⟩ := (d.dial hr).image.symm.subset hs
  rw [v ht, q ht]

lemma Plan.center {A : Type} (P : Plan A) (pick : Set P.active) (care : P.Care pick) :
    ∃ wind, P.Centered wind ∧ ∀ k ∈ pick, EqOn (wind k) id I := by
  classical
  let r (k : P.active) : ℝ :=
    if k ∈ pick ∧ P.mate k ∉ pick then 0
    else if P.mate k ∈ pick ∧ k ∉ pick then 1
    else 1/2
  have hr k : r k ∈ I := by unfold r; split_ifs <;> constructor <;> norm_num
  have sum k : r (P.mate k) = 1 - r k := by
    by_cases a : k ∈ pick <;> by_cases b : P.mate k ∈ pick <;> norm_num [r, P.invol k, a,b]
  choose g d inv using fun k => (P.flip k).adjust (hr k)
  let wind (k : P.K) := if h : k ∈ P.active then g ⟨k,h⟩ else id
  have on (k : P.active) : wind k = g k := dite_eq_left k.property
  have D k : Dial (wind k) := by unfold wind; split; exact d _; exact Dial.id
  refine ⟨wind, ⟨fun k => (D k).smooth, fun k _ hs => (D k).pos hs,
    fun k => ⟨(D k).maps, (D k).strict.injOn, (D k).image.symm.subset⟩,
    fun k => (D k).zero, fun k => (D k).one, fun k h _ _ => by simp [wind, h], ?_, ?_⟩, ?_⟩
  · intro k q s hs
    have : meanTime (r k) (P.identify k) s = s := by rw [meanTime, q hs]; ring
    simpa only [this, on, id_eq] using (inv k).1 hs
  · intro k s hs
    rw [on, on]
    have t := (d k).maps hs
    have q : meanTime (r (P.mate k)) (P.identify (P.mate k)) (P.identify k (g k s)) = 1 - s := by
      rw [meanTime, P.twice k t, sum]
      have := (inv k).2 hs
      unfold meanTime at this
      linarith
    rw [← q, (inv _).1 ((P.flip k).maps t)]
  · intro k hk s hs
    have : meanTime (r k) (P.identify k) s = s := by
      by_cases h : P.mate k ∈ pick
      · rw [meanTime, care k hk h hs]; ring
      simp [meanTime, r, hk, h]
    simpa only [this, on, id_eq] using (inv k).1 hs

lemma Dial.open_mem {f} (d : Dial f) {s} (hs : s ∈ Ioo (0:ℝ) 1) : f s ∈ Ioo (0:ℝ) 1 := by
  rw [← d.image_open]; exact mem_image_of_mem _ hs

lemma Swatch.turned (w : Swatch) {f : w.κ → ℝ → ℝ} (d : ∀ i, Dial (f i)) :
    Sides w.c w.U w.π (fun i => w.b i ∘ f i) ∧
    ∀ i, PositiveSide w.c w.U w.π (w.b i ∘ f i) := by
  have arc (i) : RegularArc w.c w.π (w.b i) := w.sides.smooth i
  refine ⟨⟨fun i => (w.sides.boundary i).comp (d i).maps,
    fun i => (w.sides.continuous i).comp (d i).smooth.continuous.continuousOn (d i).maps,
    ?_, ?_⟩, ?_⟩
  · intro i s hs
    obtain ⟨sm,ne⟩ := arc i _ ((d i).maps hs)
    refine ⟨sm.comp s ((d i).smooth.contDiffOn s hs) (d i).maps, ?_⟩
    change speed w.c w.π (w.b i ∘ f i) s ≠ 0
    rw [(arc i).speed_comp (d i).maps hs
      (((d i).smooth.differentiable (by simp)) s).hasDerivAt]
    exact smul_ne_zero ((d i).pos hs).ne' ne
  · intro i j s t hs ht e
    obtain ⟨rfl,q⟩ := w.sides.disjoint ((d i).open_mem hs) ((d j).maps ht) e
    exact ⟨rfl, (d i).strict.injOn (Ioo_subset_Icc_self hs) ht q⟩
  · intro i s hs g _ r z t v n
    change 0 ≤ blade (deriv ((g ∘ w.b i) ∘ f i) s) v
    have fs := (d i).open_mem hs
    have sm : ContDiffAt ℝ ∞ (g ∘ w.b i) (f i s) :=
      (arc i _ (Ioo_subset_Icc_self fs)).1.contDiffAt (Icc_mem_nhds fs.1 fs.2)
    rw [((sm.differentiableAt (by simp)).hasDerivAt.scomp s
      ((d i).smooth.differentiable (by simp) s).hasDerivAt).deriv, blade_smul]
    exact mul_nonneg ((d i).pos (Ioo_subset_Icc_self hs)).le (w.positive i _ fs r z t v n)

lemma Swatch.reseam [CutCalibration.{0}] (w : Swatch) (C : Cuts w.c w.U w.π)
    {f : w.κ → ℝ → ℝ} (d : ∀ i, Dial (f i)) :
    ∃ D₀, Marks D₀ ∧ ∀ D, Marks D → D₀ ⊆ D →
      ∃ r : Skirt w f D, C.Shared r.M r.p := by
  obtain ⟨turned,pos⟩ := w.turned d
  obtain ⟨D₀,m,mark⟩ := (C.reseam w.cut w.piece).marked _ _ turned w.finite
  refine ⟨D₀,m,fun D md s => ?_⟩
  obtain ⟨ι,fin,M,p,tri,shared,⟨edge,inj,r⟩,tags⟩ := mark D md s
  refine ⟨⟨ι,M,p,tri,tags,⟨edge,inj⟩,fun k => (r k.1 k.2).1,?_⟩, shared⟩
  intro k gap s hs
  exact (r k gap).2.resolve_right (fun c => c.1 (pos k)) hs

lemma Plan.reseam {A : Type} [Finite A] [CutCalibration.{0}] (P : Plan A)
    (pick : Set P.active) (care : P.Care pick)
    (C : ∀ a, Cuts (P.w a).c (P.w a).U (P.w a).π) :
    ∃ r : Drawing P, (∀ k ∈ pick, EqOn (r.wind k) id I) ∧
      ∀ a, (C a).Shared (r.skirt a).M (r.skirt a).p := by
  obtain ⟨w,c,stationary⟩ := P.center pick care
  have d (k) : Dial (w k) :=
    ⟨c.smooth k,c.zero k,c.one k,c.pos k _⟩
  choose m h q using fun a => (P.w a).reseam (C a) (f := fun i => w ⟨a,i⟩) (fun i => d _)
  let B := insert 0 (⋃ a, m a)
  have sub : B ⊆ I := insert_subset (by simp) (iUnion_subset fun a => (h a).sub)
  have fin : B.Finite := (finite_iUnion fun a => (h a).finite).insert _
  let D := B ∪ back '' B
  have zero : (0:ℝ) ∈ B := .inl rfl
  have mf : Marks D :=
    ⟨union_subset sub (image_subset_iff.mpr fun _ hx => back_maps (sub hx)),
      .inl zero, .inr ⟨0,zero,by simp [back]⟩, fin.union (fin.image _)⟩
  have s a : m a ⊆ D := fun _ hx => .inl (.inr (mem_iUnion_of_mem a hx))
  have bc : MapsTo back D D := by
    rintro x (h | ⟨y,h,rfl⟩)
    · exact .inr (mem_image_of_mem _ h)
    · rw [back_twice]; exact .inl h
  have adj (g : Gap D) : Disjoint (Ioo (back g.hi) (back g.lo)) D := by
    refine disjoint_left.mpr fun x hx xd => disjoint_left.mp g.adj ?_ (bc xd)
    unfold back at hx ⊢
    constructor <;> linarith [hx.1,hx.2]
  let rev (g : Gap D) : Gap D :=
    ⟨_,_,bc g.right,bc g.left,sub_lt_sub_left g.lt _,adj g⟩
  refine ⟨⟨w,c,D,mf,rev,fun g => Gap.ext (back_twice _) (back_twice _), ?_,
    fun a => (q a D mf (s a)).choose⟩, stationary, fun a => (q a D mf (s a)).choose_spec⟩
  intro g t; simp only [rev, Gap.param, back]; ring

public theorem CompatibleSubdivision.of_prerequisites [CutCalibration.{0}] : CompatibleSubdivision where
  piece hu hp C := C.reseam hu hp
  shared P C := by
    obtain ⟨r,-,h⟩ := P.reseam ∅ (by simp [Plan.Care]) C
    exact ⟨r,h⟩

/-! ## Specializations to a trivial cutting -/

-- Compare Unit pattern in FoldProof.
def noChange (k : Cutting c U) (h : Piece U π) : Cuts c U π where
  α := Unit
  V _ := U
  sub _ := Subset.rfl
  sep _ _ n := (n (Subsingleton.elim ..)).elim
  dense := by simpa only [iUnion_const] using (subset_closure (s := U))
  cut _ := k
  R _ := T
  σ _ := π
  piece _ := h
  f _ := id
  projects _ := ⟨continuous_id,rfl⟩
  mark _ := ∅
  finite _ := finite_empty

public theorem justTriangles [T2Space S] [CutCalibration.{0}] (k : Cutting c U) (h : Piece U π) :
    Triangulable c U π := by
  have can := (noChange k h).reseam k h
  constructor
  · obtain ⟨ι,i,M,p,m,-⟩ := can.plain
    exact ⟨ι,i,M,p,m⟩
  · intro κ _ b B sides finite
    obtain ⟨D₀,h₀,t⟩ := can.marked b B sides finite
    refine ⟨D₀,h₀,fun D md sub => ?_⟩
    obtain ⟨ι,i,M,p,m,-,r,v⟩ := t D md sub
    exact ⟨ι,i,M,p,m,r,v⟩

public theorem AsymmetricGluing.of_prerequisites [CutCalibration.{0}] : AsymmetricGluing where
  asym P pick care := by
    obtain ⟨r,h,-⟩ := P.reseam pick care (fun a => noChange (P.w a).cut (P.w a).piece)
    exact ⟨r,h⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Triangulation
