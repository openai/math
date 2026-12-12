module

public import OAI.NumberTheory.Transcendence.Geo.Cycle.Disk
public import OAI.NumberTheory.Transcendence.Geo.Betti.Normal
import OAI.NumberTheory.Transcendence.Geo.An.TangentManifold
import OAI.NumberTheory.Transcendence.Geo.Betti.Point

/-! # Transverse slices -/

@[expose] public section
noncomputable section

open Set Filter Topology

namespace OAI.NumberTheory.Transcendence.Betti.Conservation

open Analytic

variable {X Y : Type} [TopologicalSpace X] [Plots X] [TopologicalSpace Y] [Plots Y]
  {S : Set X} {a : ℕ} {r : ℝ}
  {R : Type} [CommRing R]

/-- To test in degree 2a, it suffices through each point to show equality
on some transverse disk. -/
lemma eq_of_transverse [Purity] (hs : PureSupport a S)
    {c d : subH R Sᶜ (2*a)}
    (h : ∀ x ∈ S, ∃ (r : ℝ) (w : Disk a r) (g : C(Disk a r, X)), g w = x ∧
      ∃ hg : Transverse a {w} S g, subPull R g hg.compl _ c = subPull R g hg.compl _ d) :
    c = d := by
  have b := hs.thom_bijective R (zero_add _)
  obtain ⟨c,rfl⟩ := b.2 c
  obtain ⟨d,rfl⟩ := b.2 d
  congr 1
  apply value_ext
  rintro ⟨x,hx⟩
  obtain ⟨r,w,g,rfl,hg,e⟩ := h x hx
  have hp := point_pure w
  rw [hp.subPull_thom _ hs hg, hp.subPull_thom _ hs hg] at e
  replace e := (hp.thom_bijective R _).injective e
  let t : ({w} : Set (Disk a r)) := ⟨w,rfl⟩
  exact (value_pull (subMap g hg.mapsTo) c t).symm.trans
    ((congrArg (value t) e).trans (value_pull _ d t))

/-- The projection property for slices. -/
def Projects (S : Set X) (p : X → Y) : Prop :=
  ∀ x, HolIsoAt (fun t : S => p t.val) x

variable {p : X → Y}

namespace Projects

lemma exists_coord (hp : Projects S p) (hs : PureSupport a S)
    {x : X} (hx : x ∈ S) (hh : HolAt p x) {n : ℕ} (hd : HasDim (p x) n) :
    ∃ z : X → Cn a, z x = 0 ∧ HolIsoAt (fun t => (z t, p t)) x := by
  let s : S := ⟨x,hx⟩
  have hd' : HasDim x (a+n) := by
    obtain ⟨z,hz⟩ := hs.normal x hx
    obtain ⟨q,hq,e⟩ := hz.split (x := s)
    apply hq.hasDim_iff.mpr
    rw [show q x = s from e.self_of_nhds]
    exact (pureDim_cn a _).prod ((hp s).hasDim_iff.mpr hd)
  have surj : Function.Surjective (dHol p x) := by
    have h := (hp s).bijective_dHol.surjective
    rw [dHol_comp (x := s) hh regAt_subtype_val] at h
    intro y
    obtain ⟨z,hz⟩ := h y
    exact ⟨_,hz⟩
  have h := hd'.exists_split hd hh surj
  rw [Nat.add_sub_cancel] at h
  obtain ⟨z,e,hz⟩ := h
  refine ⟨z,e, HolIsoAt.comp (g := Prod.swap) ?_ hz⟩
  exact .ofHomeomorph (Homeomorph.prodComm _ _)
    (regAt_snd.prodMk regAt_fst) (regAt_snd.prodMk regAt_fst)

lemma isolated (hp : Projects S p) {x : X} (hx : x ∈ S) :
    ∀ᶠ y in 𝓝 x, y ∈ S → p y = p x → y = x := by
  let s : S := ⟨x,hx⟩
  obtain ⟨U,hU,i⟩ := (hp s).holImmersionAt.injOn
  obtain ⟨V,hV,h⟩ := mem_comap.mp ((nhds_subtype S s) ▸ hU)
  filter_upwards [hV] with y hy hy' e
  exact congrArg Subtype.val (i (x₁ := ⟨y,hy'⟩) (h hy) (mem_of_mem_nhds hU) e)

lemma normal (hp : Projects S p) {x : X} (hx : x ∈ S)
    {z : X → Cn a} (hz : HolIsoAt (fun t => (z t, p t)) x) :
    ∃ b : Y → Cn a, NormalCoord S x (fun t => z t - b (p t)) := by
  let s : S := ⟨x,hx⟩
  obtain ⟨u,hu,l,r⟩ := (hp s).exists_inverse
  have es : u (p x) = s := l.self_of_nhds
  let b y := z (u y)
  have vb : HolAt (fun y => (u y).val) (p x) := regAt_subtype.mp hu
  have hb : HolAt b (p x) := by
    apply RegAt.comp (f := fun y => (u y).val) _ vb
    rw [es]; exact hz.holAt.fst
  have ha : HolIsoAt (fun v : Cn a × Y => (v.1 - b v.2, v.2)) (z x,p x) :=
    ⟨(regAt_fst.sub (RegAt.comp (f := Prod.snd) (x := (z x,p x)) hb regAt_snd)).prodMk regAt_snd,
      fun v => (v.1 + b v.2,v.2),
      (regAt_fst.add
        (RegAt.comp (f := Prod.snd) (x := (z x - b (p x),p x)) hb regAt_snd)).prodMk regAt_snd,
      .of_forall (fun v => Prod.ext (sub_add_cancel ..) rfl),
      .of_forall (fun v => Prod.ext (add_sub_cancel_right ..) rfl)⟩
  refine ⟨b, NormalCoord.mk (p := p) (ha.comp (f := fun t => (z t,p t)) hz) ?_⟩
  obtain ⟨U,hU,i⟩ := hz.holImmersionAt.injOn
  have tp := hz.holAt.snd.continuousAt.tendsto
  have tv := vb.continuousAt.tendsto
  rw [es] at tv
  rw [EventuallyEq,nhds_subtype,eventually_comap] at l
  filter_upwards [hU,(tv.comp tp) hU, tp.eventually r, l] with y hy hv hr hl
  rw [sub_eq_zero]
  constructor
  · intro hs
    have e : u (p y) = ⟨y,hs⟩ := hl ⟨y,hs⟩ rfl
    simp only [b,e]
  · intro h
    have e : y = u (p y) := i hy hv (Prod.ext h hr.symm)
    rw [e]
    exact Subtype.property _

/-- A slice of a product coordinate system with second component p
is transverse to the support, if p restricts to a local isomorphism on it. -/
lemma transverse (hp : Projects S p) (g : C(Disk a r,X)) (z : X → Cn a)
    (hz : ∀ w, HolIsoAt (fun t => (z t, p t)) (g w))
    (eg : ∀ w, z (g w) = w.val) (y : Y) (ep : ∀ w, p (g w) = y) :
    Transverse a (g ⁻¹' S) S g := by
  refine ⟨rfl, fun w hw => ?_⟩
  obtain ⟨b,hb⟩ := hp.normal hw (hz w)
  let c t := z t - b (p t)
  have h : HolIsoAt (c ∘ g) w := by
    have e : c ∘ g = fun v => v.val - b y := by funext v; simp [c,eg,ep]
    rw [e]
    have hs := HolIsoAt.ofHomeomorph (x := w.val) (Homeomorph.subRight (b y))
      (regAt_id.sub regAt_const) (regAt_id.add regAt_const)
    exact hs.comp (f := Subtype.val) (.subtype_val (Metric.isOpen_ball.mem_nhds w.2))
  obtain ⟨_,_,_,_,i⟩ := (NormalCoord.singleton h (hb.zero hw)).iso
  exact ⟨c,hb, NormalCoord.mk i (g.continuous.continuousAt.eventually hb.equations)⟩

end Projects

section Good

variable {G : Type} [TopologicalSpace G] [Plots G]

/-- Equation and geometry on the good locus. -/
structure Good (a : ℕ) (p : X → Y) (S : Set X) (c : subH R Sᶜ (2*a))
    (i : C(G,X)) : Prop where
  embed : IsEmbedding i
  iso : ∀ x, HolIsoAt i x
  pure : PureSupport a (i ⁻¹' S)
  projects : Projects (i ⁻¹' S) (p ∘ i)
  eq : subPull R i (s := (i ⁻¹' S)ᶜ) (mapsTo_preimage _ Sᶜ) _ c = theta R a (i ⁻¹' S)

lemma Good.pull [ThetaPurity] {c : subH R Sᶜ (2*a)} {i : C(G,X)}
    (h : Good a p S c i) (g : C(Disk a r, X)) (z : X → Cn a)
    (hz : ∀ w, HolIsoAt (fun t => (z t, p t)) (g w))
    (eg : ∀ w, z (g w) = w.val) (y : Y) (ep : ∀ w, p (g w) = y)
    (hf : (g ⁻¹' S).Finite) (hi : ∀ w, g w ∈ range i) :
    subPull R g (s := (g ⁻¹' S)ᶜ) (mapsTo_preimage _ Sᶜ) _ c = theta R a (g ⁻¹' S) := by
  obtain ⟨d,rfl⟩ : ∃ d, g = i.comp d := by
    choose v hv using hi
    exact ⟨⟨v,h.embed.continuous_iff.mpr (g.continuous.congr fun w => (hv w).symm)⟩,
      ContinuousMap.ext (fun w => (hv w).symm)⟩
  have ht := h.projects.transverse d (z ∘ i)
    (fun w => (hz w).comp (f := ⇑i) (x := d w) (h.iso _)) eg y ep
  have hp := PureSupport.of_finite_singleton regular_disk hf (fun v _ => point_pure v)
  refine (subPull_comp_apply R d ht.compl i (mapsTo_preimage _ Sᶜ) c).symm.trans ?_
  rw [h.eq]
  exact hp.subPull_theta R h.pure ht

end Good

end OAI.NumberTheory.Transcendence.Betti.Conservation
