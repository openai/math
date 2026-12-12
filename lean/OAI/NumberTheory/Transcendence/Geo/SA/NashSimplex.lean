module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Smooth
public import OAI.NumberTheory.Transcendence.Geo.SA.Points

/-!
# Overconvergent semialgebraic simplices

We use simplices admitting a holomorphic extension to a complex
neighborhood, with semialgebraic data. They constitute a good
test space given an atlas compatible with the semialgebraic
structure.

The overconvergence makes smoothness effectively checkable (later,
for analytifications), by checking complex differentiability rather
than differentiability of all orders.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti
open CategoryTheory Filter Topology Set Analytic Geo

variable {k : Set ℝ} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] [Plots X] [Plots Y]
    [SACoord X] [SACoord Y] {m n : ℕ}

/-- The simplex embedded in the complexification of its ambient space. -/
def complexBary (x : simplex n) : Cn (n+1) :=
  fun i => x.val i

/-- The extension property. -/
def NashExt (s : C(simplex n, X)) (f : Cn (n+1) → X) : Prop :=
  ∀ x, HolAt f (complexBary x) ∧ f (complexBary x) = s x

/-- Overconvergent semialgebraic simplex. -/
def NashSimplex (k : Set ℝ) (s : C(simplex n, X)) : Prop :=
  ∃ f, SA k f ∧ NashExt s f

variable {s : C(simplex n, X)}

/-- Convert extension to a smooth extension in time coordinates. -/
def viaBary (f : Cn (n+1) → X) (t : Fin n → ℝ) : X :=
  f (fun i => bary t i)

omit [SACoord X] in
lemma NashExt.viaBary_spec {f : Cn (n+1) → X} (h : NashExt s f) :
    SmoothOn (viaBary f) (ordered n) ∧ ∀ x, viaBary f (times x) = s x := by
  constructor
  · rw [← range_times]
    rintro _ ⟨x,rfl⟩
    refine RegAt.comp (f := fun t i => (bary t i : ℂ)) ?_
      (RegAt.pi fun i => ((smoothAt_of_contDiff contDiff_bary).apply i).ofReal)
    simp only [bary_times]
    exact (h x).1.smoothAt
  · intro x
    simp only [viaBary, bary_times]
    exact (h x).2

namespace NashSimplex

lemma smooth (h : NashSimplex k s) : SmoothSimplex s := by
  obtain ⟨_,_,e⟩ := h
  exact ⟨_,e.viaBary_spec⟩

lemma sa (h : NashSimplex k s) : SA k s := by
  obtain ⟨_,p,e⟩ := h
  exact (p.comp (show SA k complexBary by unfold complexBary; sadef)).congr
    (fun x => (e x).2)

lemma const (n : ℕ) {x : X} (hx : SA.Const k x) :
    NashSimplex k (ContinuousMap.const (simplex n) x) :=
  ⟨_, hx.const, fun _ => ⟨regAt_const,rfl⟩⟩

lemma map (h : NashSimplex k s) {g : C(X,Y)} (p : SA k g)
    (hg : ∀ x, HolAt g x) : NashSimplex k (g.comp s) := by
  obtain ⟨_,q,e⟩ := h
  exact ⟨_, p.comp q, fun x => ⟨(hg _).comp (e x).1, congrArg g (e x).2⟩⟩

lemma subdivide (h : NashSimplex k s) (v : Fin (m+1) → simplex n)
    (hv : ∀ i, RatPt (v i)) : NashSimplex k (s.comp (blend v)) := by
  let b (z : Cn (m+1)) (j : Fin (n+1)) := ∑ i, z i * ((v i).val j : ℂ)
  have bs : SA k b := by
    have H (i j) : SA.Const k ((v i).val j) := by
      obtain ⟨r,e⟩ := hv i j
      exact e ▸ SA.ratCast r
    unfold b
    sadef
  have bh (z) : HolAt b z := by
    unfold b
    fun_prop
  have be (x) : b (complexBary x) = complexBary (blend v x) := by
    funext
    simp [complexBary, b, blend_coord]
  obtain ⟨f,p,e⟩ := h
  refine ⟨_, p.comp bs, fun x => ⟨RegAt.comp ?_ (bh _), ?_⟩⟩
  · rw [be]
    exact (e _).1
  · rw [be,(e _).2]
    rfl

lemma prism (h : NashSimplex k s) (b : Fin (n+1) → Fin 2) (F : ℂ × X → Y)
    (p : SA k F) (hf : ∀ x, HolAt F (((clock b x : ℝ) : ℂ), s x))
    {t : C(simplex n,Y)} (e : ∀ x, F (((clock b x : ℝ) : ℂ), s x) = t x) :
    NashSimplex k t := by
  let a (z : Cn (n+1)) := ∑ i with b i = 1, z i
  have as' : SA k a := by unfold a; sadef
  have ah (z) : HolAt a z := by unfold a; fun_prop
  have ae (x) : a (complexBary x) = ((clock b x : ℝ) : ℂ) := by
    simp [complexBary,a,clock_real]
  obtain ⟨g,q,r⟩ := h
  refine ⟨fun z => F (a z, g z), by sadef, fun x =>
    ⟨RegAt.comp ?_ ((ah _).prodMk (r x).1), ?_⟩⟩
  · simpa [ae,(r _).2] using hf x
  · simp [ae,(r _).2,e]

end NashSimplex

variable (k X)

abbrev nashPred : Test.Pred X where
  Ok := NashSimplex k
  op h θ := by
    rw [simplexMap_eq_blend]
    exact h.subdivide _ (fun _ => ratPt_vertex _)

/-- Test space for overconvergent semialgebraic simplices. -/
abbrev nashTest : Test := (nashPred k X).test

lemma nashTest_ok : (nashTest k X).OK s ↔ NashSimplex k s :=
  Test.Pred.ok_test ..

lemma nashTest_subdivides : (nashTest k X).Subdivides := fun _ _ _ hs v hv =>
  (nashTest_ok ..).mpr (((nashTest_ok ..).mp hs).subdivide v hv)

variable {k X}

/-- Construct a local contraction in our test complex from an actual
holomorphic semialgebraic homotopy. -/
lemma nashTest_contracts {V U : Set X} (vu : V ⊆ U)
    {x : X} (hx : x ∈ U) (px : SA.Const k x) (F : ℂ × X → X) (p : SA k F)
    (h : ∀ (t : unitInterval) (y : V), HolAt F (((t : ℝ) : ℂ), y.val))
    (hU : ∀ (t : unitInterval) (y : V), F (((t : ℝ) : ℂ), y.val) ∈ U)
    (h0 : ∀ y : V, F (0,y.val) = y.val)
    (h1 : ∀ y : V, F (1,y.val) = x) :
    (nashTest k X).Contracts V U := by
  let G : C(unitInterval × V, U) :=
    ⟨fun q => ⟨_,hU q.1 q.2⟩,
      (continuous_iff_continuousAt.mpr (fun q =>
        (h q.1 q.2).continuousAt.comp
          (f := fun r : unitInterval × V => (((r.1 : ℝ) : ℂ), r.2.val)) (by fun_prop))).subtype_mk _⟩
  refine ⟨vu, ⟨x,hx⟩, G, (nashTest_ok ..).mpr (.const _ px), ?_, ?_, ?_⟩
  · simp [G,h0]
  · intro y
    apply Subtype.ext
    simp [G,h1]
  intro n s hs b
  rw [Test.ok_sub, nashTest_ok] at hs ⊢
  exact hs.prism b F p (fun _ => h _ _) (fun _ => rfl)

private lemma dense_defined (k : Set ℝ) {B : Set (Cn n)} (h : IsOpen B) (ne : B.Nonempty) :
    ∃ c ∈ B, SA.Const k c := by
  have d : DenseRange (fun p : Fin n → ℚ × ℚ =>
      fun i => Complex.mk (p i).1 (p i).2) :=
    DenseRange.piMap fun _ =>
      Complex.equivRealProdCLM.symm.surjective.denseRange.comp
        (Rat.denseRange_cast.prodMap Rat.denseRange_cast) Complex.equivRealProdCLM.symm.continuous
  obtain ⟨p,hp⟩ := d.exists_mem_open h ne
  exact ⟨_,hp,by sadef⟩

variable [SASpace k X]

/-- Invert the chart on the image of the desired open set,
assigning other inputs a fixed value computed at a definable point. -/
private lemma inverse_chart (e : Chart X (Cn n)) (pe : SA k e) {S : Set X}
    (p : SA k (fun y => y ∈ S)) (se : S ⊆ e.source)
    {c : Cn n} (hc : c ∈ e '' S) (pc : SA.Const k c) :
    ∃ g : Cn n → X, SA k g ∧ EqOn g e.symm (e '' S) := by
  classical
  let adj (y : Cn n) := if y ∈ e '' S then y else c
  have hit (y) : adj y ∈ e '' S := by unfold adj; split <;> assumption
  have p' : SA k (fun y => y ∈ e '' S) := by sadef
  have padj : SA k adj := by unfold adj; sadef
  refine ⟨fun y => e.symm (adj y), ?_, fun y hy => by simp only [adj,ite_eq_left hy]⟩
  have graph (y : Cn n) (x : X) : e.symm (adj y) = x ↔ x ∈ S ∧ e x = adj y := by
    constructor
    · rintro rfl
      obtain ⟨x,hx,a⟩ := hit y
      rw [← a,e.left_inv (se hx)]
      exact ⟨hx,rfl⟩
    · rintro ⟨hx,h⟩
      rw [← h,e.left_inv (se hx)]
  rw [SA.graph_iff]
  simp only [graph]
  sadef

variable (k X)

/-- Overconvergent simplices give a good test if the space has
holomorphic-semialgebraic charts. We need definability only
for the forward function; not even for the domain. -/
lemma nashTest_good
    (h : ∀ x, ∃ (n : ℕ) (e : Chart X (Cn n)), x ∈ e.source ∧ SA k e) :
    (nashTest k X).Good := by
  obtain ⟨_,_,_,hmet⟩ := SASpace.exists_embedding k X
  refine ⟨hmet.metrizableSpace, ?_, nashTest_subdivides ..⟩
  change ∀ (x : X) (U : Set X), _
  intro x U hu hx
  obtain ⟨n,e,xe,pe⟩ := h x
  obtain ⟨S,xs,su,so,ps⟩ := SA.exists_open k
    ((e.open_source.inter hu).mem_nhds ⟨xe,hx⟩)
  have se := su.trans inter_subset_left
  have : e '' S ∈ 𝓝 (e x) := by
    rw [← e.map_nhds_eq xe]
    exact image_mem_map (so.mem_nhds xs)
  obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp this
  let B := Metric.ball (e x) r
  have xb : e x ∈ B := Metric.mem_ball_self hr
  have bo : IsOpen B := Metric.isOpen_ball
  obtain ⟨c,cb,pc⟩ := dense_defined k bo ⟨_,xb⟩
  obtain ⟨g,pg,gi⟩ := inverse_chart e pe ps se (hb cb) pc
  have ghol : HolOn g B := by
    refine RegOn.congr (e.symm.regOn.mono ?_) bo (gi.symm.mono hb)
    apply hb.trans
    rintro _ ⟨_,hy,rfl⟩
    exact e.map_source (se hy)

  have ge : LeftInvOn g e S := fun _ hy =>
    (gi (mem_image_of_mem _ hy)).trans (e.left_inv (se hy))
  have gu : MapsTo g B U := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := hb hz
    rw [ge hy]
    exact (su hy).2
  let V := S ∩ e ⁻¹' B
  let F (p : ℂ × X) := (1-p.1) • e p.2 + p.1 • c
  have fb (t : unitInterval) (y : V) : F (((t : ℝ) : ℂ), y.val) ∈ B := by
    change (1-((t : ℝ) : ℂ)) • e y.val + ((t : ℝ) : ℂ) • c ∈ B
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.coe_smul, Complex.coe_smul]
    exact convex_ball _ _ y.property.2 cb (sub_nonneg.mpr t.property.2) t.property.1
      (sub_add_cancel ..)
  refine ⟨V, (e.regOn.mono se).continuousOn.isOpen_inter_preimage so bo, ⟨xs,xb⟩,
    nashTest_contracts (fun _ hy => (su hy.1).2) (gu cb) (pg.comp pc)
      (fun p => g (F p)) (by unfold F; sadef) ?_ (fun t y => gu (fb t y)) ?_ ?_⟩
  · intro t y
    have := e.regAt (se y.property.1)
    refine (ghol (fb t y)).comp ?_
    unfold F
    fun_prop
  · intro y
    simp [F,ge y.property.1]
  · simp [F]

end OAI.NumberTheory.Transcendence.Betti
