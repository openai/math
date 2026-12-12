module

public import OAI.NumberTheory.Transcendence.Geo.An.Etale
public import OAI.NumberTheory.Transcendence.Geo.An.Affine
public import OAI.NumberTheory.Transcendence.Geo.Smooth.Criterion

/-!
# Smooth coordinates on analytifications

We distinguish

* `...pt...`: absolute, `f.pt` appears as one component of a local iso
* `...anOver...`: ditto for `f.an` in a triangle over a third scheme
* `...an...`: a chart on a single analytic fiber `f.An s`.

For a full set of coordinates `Chart` we give `HolIsoAt` and
`exists_...Chart`. For partial coordinates `Coord` and plain `SmoothAt` we
give chart existence with extra coordinates bundled in `Cn n`.
-/

public section
noncomputable section

open Filter Topology CategoryTheory

namespace OAI.NumberTheory.Transcendence.Analytic

variable {X Y Z : Type*} [TopologicalSpace X] [Plots X]
  [TopologicalSpace Y] [Plots Y] [TopologicalSpace Z] [Plots Z]

theorem HolIsoAt.subtype {f : X → Y} {p : X → Prop} {q : Y → Prop}
    {x : Subtype p} (hf : HolIsoAt f x.1) (h : ∀ x, p x ↔ q (f x)) :
    HolIsoAt (fun z => (⟨f z.1, (h z.1).mp z.2⟩ : Subtype q)) x := by
  classical
  obtain ⟨g,hg,l,r⟩ := hf.exists_inverse
  let v : Subtype q → Subtype p := fun y => if hy : p (g y.1) then ⟨_,hy⟩ else x
  let y : Subtype q := ⟨_,(h x.1).mp x.2⟩
  have er := (continuous_subtype_val.continuousAt (x := y)).tendsto.eventually r
  have ev : g ∘ Subtype.val =ᶠ[𝓝 y] Subtype.val ∘ v := by
    filter_upwards [er] with z e
    change f (g z.1) = z.1 at e
    have hz : p (g z.1) := (h _).mpr (e.symm ▸ z.2)
    simp [v,hz]
  refine ⟨regAt_subtype.mpr (hf.holAt.comp regAt_subtype_val), v,
    regAt_subtype.mpr ((hg.comp (x := y) regAt_subtype_val).congr ev), ?_, ?_⟩
  · filter_upwards [continuous_subtype_val.continuousAt.tendsto.eventually l] with z e
    change g (f z.1) = z.1 at e
    simp [v,e,z.2]
  · filter_upwards [er,ev] with z e ez
    exact Subtype.ext ((congrArg f ez.symm).trans e)

variable {f : X → Y} {g : X → Z}

/-- Local product structure restricts to preimages of subsets of the base. -/
theorem HolIsoAt.subtypeProd {p : X → Prop} {q : Y → Prop}
    {x : Subtype p} (hf : HolIsoAt (fun x => (f x,g x)) x.1)
    (h : ∀ x, p x ↔ q (f x)) :
    HolIsoAt (fun z => ((⟨f z.1, (h z.1).mp z.2⟩ : Subtype q), g z.1)) x := by
  have hs := hf.subtype (q := fun w => q w.1) h
  let u : {w : Y × Z // q w.1} → Subtype q × Z := fun w => (⟨_,w.2⟩,w.1.2)
  refine HolIsoAt.comp (g := u) ?_ hs
  exact ⟨(regAt_subtype.mpr regAt_subtype_val.fst).prodMk regAt_subtype_val.snd,
    fun w => ⟨(w.1.1,w.2),w.1.2⟩, regAt_subtype.mpr (regAt_fst.subtype_val.prodMk regAt_snd),
    .rfl,.rfl⟩

theorem HolIsoAt.fiber {y : Y} {x : {z // f z = y}}
    (hf : HolIsoAt (fun x => (f x,g x)) x.1) :
    HolIsoAt (fun z => g z.1) x := by
  have hs := hf.subtypeProd (q := fun t => t = y) (fun _ => Iff.rfl)
  exact HolIsoAt.comp (g := Prod.snd)
    ⟨regAt_snd,fun z => (⟨y,rfl⟩, z), regAt_const.prodMk regAt_id,
      .of_forall fun w => Prod.ext (Subtype.ext w.1.2.symm) rfl,.rfl⟩ hs

private theorem holIsoAt_sumSplit {ι κ : Type} [Finite ι] [Finite κ] (v : ι ⊕ κ → ℂ) :
    HolIsoAt (fun z => (z ∘ Sum.inl, z ∘ Sum.inr)) v := by
  refine ⟨(RegAt.pi fun _ => regAt_apply _).prodMk (RegAt.pi fun _ => regAt_apply _),
    fun w => Sum.elim w.1 w.2, regAt_pi.mpr ?_, .of_forall (fun _ => funext ?_),.rfl⟩
  · rintro (i|i)
    · exact regAt_fst.apply i
    · exact regAt_snd.apply i
  · rintro (_|_) <;> rfl

end OAI.NumberTheory.Transcendence.Analytic

open OAI.NumberTheory.Transcendence.Analytic
local notation "AChart" => OAI.NumberTheory.Transcendence.Analytic.Chart

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y S : Scheme.{0}} {f : X ⟶ Y} {π : X ⟶ S} {ρ : Y ⟶ S}
    {s : S.pt ℂ} {y : Y.pt ℂ} {ι : Type}

private theorem isoAnOver {Z : Type} [TopologicalSpace Z] [Plots Z] {g : X.pt ℂ → Z}
    {x : π.An s} (hf : HolIsoAt (fun z => (f.pt z,g z)) x.1) (w : f ≫ ρ = π) :
    HolIsoAt (fun z => (f.an w z, g z.1)) x :=
  hf.subtypeProd (q := fun z => ρ.pt z = s) (fun _ => by rw [← pt.pt_comp,w])

namespace Chart

theorem holIsoAt_pt {x : X.pt ℂ} (z : ι → X.Raw)
    (h : f.Chart x.support (fun i => z i x.support))
    (hz : ∀ i, X.RegAt x.support (z i)) :
    HolIsoAt (fun p => (f.pt p, fun i => p.eval (z i))) x := by
  have := h.coord.finite
  obtain ⟨U,hx,a,ha,e,r⟩ := h.exists_affineSpace_raw z hz
  obtain ⟨x,rfl⟩ : ∃ p, U.ι.pt p = x := ⟨_, x.pt_lift U.ι (by rwa [U.range_ι])⟩
  apply (U.ι.holIsoAt_pt x).comp_iff.mp
  refine (((AffineSpace.ptChart ι Y).holIsoAt (by simp)).comp (a.holIsoAt_pt x)).congr ?_
  refine Eventually.of_forall fun p => ?_
  simp only [Function.comp_apply, AffineSpace.coe_ptChart, AffineSpace.ptHomeomorph_apply,
    ← pt.pt_comp, e]
  exact Prod.ext rfl (funext fun i => by
    dsimp only
    rw [← AffineSpace.eval_raw, pt.eval_pt, pt.eval_pt, r])

theorem holIsoAt_an {x : f.An y} (z : ι → X.Raw)
    (h : f.Chart x.1.support (fun i => z i x.1.support))
    (hz : ∀ i, X.RegAt x.1.support (z i)) :
    HolIsoAt (fun p => fun i => p.1.eval (z i)) x :=
  (h.holIsoAt_pt z hz).fiber

theorem holIsoAt_anOver {x : π.An s} (z : ι → X.Raw)
    (h : f.Chart x.1.support (fun i => z i x.1.support))
    (hz : ∀ i, X.RegAt x.1.support (z i)) (w : f ≫ ρ = π) :
    HolIsoAt (fun p => (f.an w p, fun i => p.1.eval (z i))) x :=
  isoAnOver (h.holIsoAt_pt z hz) w

theorem exists_ptChart {x : X.pt ℂ} (z : ι → X.Raw)
    (h : f.Chart x.support (fun i => z i x.support))
    (hz : ∀ i, X.RegAt x.support (z i)) :
    ∃ e : AChart (X.pt ℂ) (Y.pt ℂ × (ι → ℂ)), x ∈ e.source ∧
      ⇑e = (fun p => (f.pt p, fun i => p.eval (z i))) :=
  (h.holIsoAt_pt z hz).exists_chart

theorem exists_anChart {x : f.An y} (z : ι → X.Raw)
    (h : f.Chart x.1.support (fun i => z i x.1.support))
    (hz : ∀ i, X.RegAt x.1.support (z i)) :
    ∃ e : AChart (f.An y) (ι → ℂ), x ∈ e.source ∧
      ⇑e = (fun p => fun i => p.1.eval (z i)) :=
  (h.holIsoAt_an (x := x) z hz).exists_chart

theorem exists_anOverChart {x : π.An s} (z : ι → X.Raw)
    (h : f.Chart x.1.support (fun i => z i x.1.support))
    (hz : ∀ i, X.RegAt x.1.support (z i)) (w : f ≫ ρ = π) :
    ∃ e : AChart (π.An s) (ρ.An s × (ι → ℂ)), x ∈ e.source ∧
      ⇑e = (fun p => (f.an w p, fun i => p.1.eval (z i))) :=
  (h.holIsoAt_anOver (x := x) z hz w).exists_chart

end Chart

namespace Coord

private theorem isoSplit {x : X.pt ℂ} (z : ι → X.Raw)
    (h : f.Coord x.support (fun i => z i x.support))
    (hz : ∀ i, X.RegAt x.support (z i)) :
    ∃ (n : ℕ) (g : X.pt ℂ → Cn n),
      HolIsoAt (fun p => (f.pt p, (fun i => p.eval (z i)), g p)) x := by
  have := h.finite
  obtain ⟨t,ht,hc⟩ := h.exists_chart_raw
  have hc' : f.Chart x.support (fun i => Sum.elim z t i x.support) := by
    convert hc using 1
    funext i
    cases i <;> rfl
  have hi := hc'.holIsoAt_pt (x := x) (Sum.elim z t) (by
    rintro (i|i)
    · exact hz i
    · exact ht i)
  exact ⟨_, (fun p i => p.eval (t i)),
    HolIsoAt.comp (f := fun p => (f.pt p, fun i => p.eval (Sum.elim z t i)))
      (.prodMap .id (holIsoAt_sumSplit _)) hi⟩

theorem exists_ptChart {x : X.pt ℂ} (z : ι → X.Raw)
    (h : f.Coord x.support (fun i => z i x.support))
    (hz : ∀ i, X.RegAt x.support (z i)) :
    ∃ (n : ℕ) (e : AChart (X.pt ℂ) (Y.pt ℂ × (ι → ℂ) × Cn n)), x ∈ e.source ∧
      ∀ p, (e p).1 = f.pt p ∧ ∀ i, (e p).2.1 i = p.eval (z i) := by
  obtain ⟨n,g,hg⟩ := h.isoSplit z hz
  obtain ⟨e,he,r⟩ := hg.exists_chart
  exact ⟨n,e,he,fun p => by rw [r]; exact ⟨rfl,fun _ => rfl⟩⟩

theorem exists_anChart {x : f.An y} (z : ι → X.Raw)
    (h : f.Coord x.1.support (fun i => z i x.1.support))
    (hz : ∀ i, X.RegAt x.1.support (z i)) :
    ∃ (n : ℕ) (e : AChart (f.An y) ((ι → ℂ) × Cn n)), x ∈ e.source ∧
      ∀ p, ∀ i, (e p).1 i = p.1.eval (z i) := by
  obtain ⟨n,g,hg⟩ := h.isoSplit z hz
  obtain ⟨e,he,r⟩ := (hg.fiber (x := x)).exists_chart
  exact ⟨n,e,he,fun p => by rw [r]; exact fun _ => rfl⟩

theorem exists_anOverChart {x : π.An s} (z : ι → X.Raw)
    (h : f.Coord x.1.support (fun i => z i x.1.support))
    (hz : ∀ i, X.RegAt x.1.support (z i)) (w : f ≫ ρ = π) :
    ∃ (n : ℕ) (e : AChart (π.An s) (ρ.An s × (ι → ℂ) × Cn n)), x ∈ e.source ∧
      ∀ p, (e p).1 = f.an w p ∧ ∀ i, (e p).2.1 i = p.1.eval (z i) := by
  obtain ⟨n,g,hg⟩ := h.isoSplit z hz
  obtain ⟨e,he,r⟩ := (isoAnOver (x := x) hg w).exists_chart
  exact ⟨n,e,he,fun p => by rw [r]; exact ⟨rfl,fun _ => rfl⟩⟩

end Coord

namespace «SmoothAt»

theorem exists_ptChart {x : X.pt ℂ} (h : f.SmoothAt x.support) :
    ∃ e : AChart (X.pt ℂ) (Y.pt ℂ × Cn (f.rdim x.support)),
      x ∈ e.source ∧ ∀ p, (e p).1 = f.pt p := by
  obtain ⟨z,hz,hc⟩ := h.exists_chart_raw
  obtain ⟨e,he,r⟩ := hc.exists_ptChart z hz
  exact ⟨e,he,fun _ => by rw [r]⟩

theorem exists_anChart {x : f.An y} (h : f.SmoothAt x.1.support) :
    ∃ e : AChart (f.An y) (Cn (f.rdim x.1.support)),
      x ∈ e.source := by
  obtain ⟨z,hz,hc⟩ := h.exists_chart_raw
  obtain ⟨e,he,_⟩ := hc.exists_anChart (x := x) z hz
  exact ⟨e,he⟩

theorem exists_anOverChart {x : π.An s} (h : f.SmoothAt x.1.support) (w : f ≫ ρ = π) :
    ∃ e : AChart (π.An s) (ρ.An s × Cn (f.rdim x.1.support)),
      x ∈ e.source ∧ ∀ p, (e p).1 = f.an w p := by
  obtain ⟨z,hz,hc⟩ := h.exists_chart_raw
  obtain ⟨e,he,r⟩ := hc.exists_anOverChart (x := x) z hz w
  exact ⟨e,he,fun _ => by rw [r]⟩

theorem hasDim_an {x : f.An y} (h : f.SmoothAt x.1.support) :
    HasDim x (f.rdim x.1.support) :=
  h.exists_anChart

theorem cdim_an {x : f.An y} (h : f.SmoothAt x.1.support) :
    cdim x = f.rdim x.1.support :=
  h.hasDim_an.cdim_eq

end «SmoothAt»

variable (f)

theorem hasDim_an [Smooth f] (x : f.An y) : HasDim x (f.rdim x.1.support) :=
  (f.smoothAt _).hasDim_an

theorem cdim_an [Smooth f] (x : f.An y) : cdim x = f.rdim x.1.support :=
  (f.hasDim_an x).cdim_eq

instance instCManifold_an [Smooth f] (y : Y.pt ℂ) : CManifold (f.An y) :=
  ⟨fun x => ⟨_, f.hasDim_an x⟩⟩

theorem pureDim_an {n : ℕ} (y : Y.pt ℂ) [h : SmoothOfRelativeDimension n f] :
    PureDim (f.An y) n := by
  obtain ⟨_,hr⟩ := smoothOfRelativeDimension_iff_rdim.mp h
  intro x
  simpa only [hr] using f.hasDim_an x

end AlgebraicGeometry.Scheme.Hom
