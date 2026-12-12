module

public import OAI.NumberTheory.Transcendence.Deep.Et.Tuft
public import OAI.NumberTheory.Transcendence.Deep.Et.Map
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
import OAI.NumberTheory.Transcendence.Deep.Et.Zar
import OAI.NumberTheory.Transcendence.Geo.Topos.Fiber

/-!
# Sections over tufts

For compact schemes satisfying `IsTuft` (e.g., integral over strictly
local), global sections can be constructed and checked on closed stalks.
Any closed stalk element extends to a global section (for abelian
sheaves), and one can solve problems by clopen patching on the compact
closed-points space.

Thus global sections preserve quasi-isomorphisms; pullback along maps
inducing bijections on closed points preserves global sections.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory Topology
open Function (Bijective)

namespace OAI.NumberTheory.Transcendence

variable {X Y : Scheme.{0}}

namespace EtSite
open OverPoint
variable {A : X.GeomPt → Type*} {a : Sheets (S := EtSite X) A}

lemma extend_clopen (U : X.Opens) (hU : IsClosed (U : Set X))
    {s : ∀ x : X.GeomPt, x.Lift U.ι → A x}
    (hs : a.Good (U := Scheme.EtChart.of U.ι) s)
    (r : a.Sections) :
    ∃ t : a.Sections, (∀ x l, t x () = s x l) ∧
      (∀ x : X.GeomPt, x.center ∉ U → t x () = r x ()) := by
  classical
  let t (x : X.GeomPt) : A x :=
    if h : x.center ∈ U then s x ((x.nonempty_lift_open U).mpr h).some else r x ()
  have ht x l : t x = s x l := by
    dsimp only [t]; rw [dite_eq_left l.mem]; congr! 1; exact Subsingleton.elim _ _
  have ht' (x : X.GeomPt) (he : x.center ∉ U) : t x = r x () := dite_eq_right he
  refine ⟨a.mkGlobal t (fun V => a.locality (fun x l => ?_)), ht, ht'⟩
  by_cases hx : x.center ∈ U
  · obtain ⟨m⟩ := (x.nonempty_lift_open U).mpr hx
    obtain ⟨W, z, f, g, e, -⟩ := (EtSite X).refine_pair
      (V := Scheme.EtChart.of U.ι) l m
    exact ⟨W, z, f, e, (hs.res g).congr fun y _ => (ht y _).symm⟩
  · let U' : X.Opens := ⟨_, hU.isOpen_compl⟩
    obtain ⟨m⟩ := (x.nonempty_lift_open U').mpr hx
    obtain ⟨W, z, f, g, e, -⟩ := (EtSite X).refine_pair
      (V := Scheme.EtChart.of U'.ι) l m
    exact ⟨W, z, f, e, (r.isGlobal W).congr fun y w =>
      (ht' y (Lift.mem ((EtSite X).map g y w))).symm⟩

lemma combine_clopen (s r : a.Sections) {U : Set X} (hU : IsClopen U) :
    ∃ t : a.Sections,
      (∀ x : X.GeomPt, x.center ∈ U → t x () = s x ()) ∧
      (∀ x : X.GeomPt, x.center ∉ U → t x () = r x ()) := by
  obtain ⟨t, h, k⟩ := extend_clopen ⟨_, hU.isOpen⟩ hU.isClosed (s.isGlobal _) r
  exact ⟨t, fun x hx => h x ((x.nonempty_lift_open _).mpr hx).some, k⟩

lemma tuft_surjective [IsTuft X] (r : a.Sections)
    (x : X.GeomPt) (hx : x.center ∈ closedPoints X) :
    Function.Surjective fun s : a.Sections => s x () := by
  intro v
  obtain ⟨V, t, s, hs, rfl⟩ := a.exists_good v
  obtain ⟨U, hc, b, hb, m, hm⟩ := IsTuft.through x hx V.hom t
  let j : Scheme.EtChart.of U.ι ⟶ V := ⟨b, hb⟩
  obtain ⟨s', h, -⟩ := extend_clopen U hc (hs.res j) r
  exact ⟨s', (h x m).trans (congrArg (s x) (Lift.ext hm))⟩

end EtSite

lemma IsTuft.t2 [IsTuft X] : T2Space (closedPoints X) := by
  refine (t2Space_iff _).mpr fun x y h => ?_
  obtain ⟨U, hc, hx, hy⟩ := basis _ x.prop _
    (mem_closedPoints_iff.mp y.prop).isOpen_compl (fun e => h (Subtype.ext e))
  have := hc.preimage (continuous_subtype_val (p := fun z => z ∈ closedPoints X))
  exact ⟨_, _, this.isOpen, this.compl.isOpen, hx, fun he => hy he rfl, disjoint_compl_right⟩

namespace CxSh

variable {A : CxSh (EtSite X)} {i : ℤ}

lemma tuft_surjective [IsTuft X]
    (x : X.GeomPt) (hx : x.center ∈ closedPoints X) :
    Function.Surjective ((A.globalEval x).f i) :=
  EtSite.tuft_surjective (0 : (A.sheets i).Sections) x hx

variable {W : Type*}

lemma ext_closed [CompactSpace X] (p : W → X.GeomPt)
    (hp : closedPoints X ⊆ Set.range (fun w => (p w).center))
    {s t : A.globalCx.E i}
    (e : ∀ w, (A.globalEval (p w)).f i s = (A.globalEval (p w)).f i t) :
    s = t := by
  change (A.sheets i).Sections at s t
  obtain ⟨U, h⟩ := EtSite.eq_global_open s.isGlobal t.isGlobal
  refine Sheets.Hom.ext (funext fun x => funext fun _ => ?_)
  refine (h x).mpr (IsTuft.all_of_closedPoints U.isOpen ?_ _)
  intro z hz
  obtain ⟨w, rfl⟩ := hp hz
  exact (h _).mp (e w)

lemma open_eq [TopologicalSpace W] (p : W → X.GeomPt)
    (hp : Continuous fun w => (p w).center)
    (s t : A.globalCx.E i) :
    IsOpen {w | (A.globalEval (p w)).f i s = (A.globalEval (p w)).f i t} := by
  change (A.sheets i).Sections at s t
  obtain ⟨U, h⟩ := EtSite.eq_global_open s.isGlobal t.isGlobal
  exact (Set.ext (fun w => h (p w)) : _ = (fun w => (p w).center) ⁻¹' (U : Set X))
    |>.symm ▸ (U.isOpen.preimage hp)

lemma tuft_patch [IsTuft X] [TopologicalSpace W] [CompactSpace W]
    (p : W → X.GeomPt)
    (hp : ∀ w, (p w).center ∈ closedPoints X)
    (cont : Continuous fun w => (p w).center)
    (inj : Function.Injective fun w => (p w).center)
    (P : ∀ w, (A.stalk (p w)).E i → Prop)
    (viable : ∀ w, ∃ v, P w v)
    (ho : ∀ s : A.globalCx.E i, IsOpen {w | P w ((A.globalEval (p w)).f i s)}) :
    ∃ s : A.globalCx.E i, ∀ w, P w ((A.globalEval (p w)).f i s) := by
  let c w := (p w).center
  let c' : W → closedPoints X := fun w => ⟨c w, hp w⟩
  have ec : IsEmbedding c := by
    have := IsTuft.t2 (X := X)
    have : Continuous c' := cont.subtype_mk hp
    exact IsEmbedding.subtypeVal.comp
      (this.isClosedEmbedding (fun _ _ h => inj (congrArg Subtype.val h))).isEmbedding
  let Good (K : Set W) := ∃ (U : Set X) (_ : IsClopen U) (s : (A.sheets i).Sections),
    K ⊆ c ⁻¹' U ∧ ∀ w, c w ∈ U → P w (s (p w) ())
  suffices Good Set.univ from
    let ⟨_, _, s, h, e⟩ := this; ⟨s, fun w => e w (h trivial)⟩
  refine isCompact_univ.induction_on (p := Good)
    ⟨_, isClopen_empty, 0, Set.empty_subset _, fun _ h => h.elim⟩ ?_ ?_ ?_
  · rintro _ _ le ⟨U, h, s, k, e⟩
    exact ⟨U, h, s, le.trans k, e⟩
  · rintro _ _ ⟨U, h, s, k, e⟩ ⟨V, h', t, k', e'⟩
    obtain ⟨r, hr, hr'⟩ := EtSite.combine_clopen s t h
    refine ⟨_, h.union h', r, Set.union_subset_union k k', fun w hw => ?_⟩
    by_cases hu : c w ∈ U
    · rw [hr _ hu]; exact e w hu
    · rw [hr' _ hu]; exact e' w (Or.resolve_left hw hu)
  · intro w _
    obtain ⟨v, hv⟩ := viable w
    obtain ⟨s, rfl⟩ := tuft_surjective _ (hp w) v
    obtain ⟨V, hV, h⟩ := ec.isOpen_iff.mp (ho s)
    obtain ⟨U, hU, hx, le⟩ := IsTuft.basis _ (hp w) _ hV (h.ge hv)
    exact ⟨c ⁻¹' U, mem_nhdsWithin_of_mem_nhds ((hU.isOpen.preimage cont).mem_nhds hx),
      U, hU, s, subset_rfl, fun _ k => h.le (le k)⟩

lemma tuft_finite [IsTuft X] [Finite W] (p : W → X.GeomPt)
    (hp : Set.BijOn (fun w => (p w).center) Set.univ (closedPoints X)) :
    Bijective (fun s w => (A.globalEval (p w)).f i s) := by
  refine ⟨fun _ _ e => ext_closed p (hp.surjOn.trans (Set.image_subset_range ..)) (congrFun e),
    fun v => ?_⟩
  let : TopologicalSpace W := ⊥
  have : DiscreteTopology W := ⟨rfl⟩
  obtain ⟨s, h⟩ := tuft_patch (A := A) p (fun _ => hp.mapsTo trivial)
    continuous_of_discreteTopology (fun _ _ => hp.injOn trivial trivial)
    (fun w u => u = v w) (fun _ => ⟨_, rfl⟩) (fun _ => isOpen_discrete _)
  exact ⟨s, funext h⟩

lemma tuft_pull [IsTuft X] [CompactSpace Y] (f : Y ⟶ X)
    (hf : Set.BijOn f (closedPoints Y) (closedPoints X)) :
    Bijective (((EtSite.map f).pullCxArrow A).global.f i) := by
  have : CompactSpace (closedPoints Y) := isCompact_iff_compactSpace.mp IsTuft.closedCompact
  choose q hq using fun y : closedPoints Y => OverPoint.center_surjective y.val
  have cq : Continuous (fun y => (q y).center) :=
    continuous_subtype_val.congr fun y => (hq y).symm
  let p y := (q y).push f
  have hp y : (p y).center = f y := by simp [p, hq]
  let B := (EtSite.map f).pullCx A
  constructor
  · intro s t e
    refine ext_closed p (fun x hx => ?_) (fun y =>
      congrArg ((B.globalEval (q y)).f i) e)
    obtain ⟨y, hy, rfl⟩ := hf.surjOn hx
    exact ⟨⟨y, hy⟩, hp _⟩
  · intro t
    obtain ⟨s, h⟩ := tuft_patch (A := A) (i := i) p
      (fun y => (hp y).symm ▸ hf.mapsTo y.prop)
      (f.continuous.comp cq)
      (fun y z e => Subtype.ext (hf.injOn y.prop z.prop
        ((hp y).symm.trans (e.trans (hp z)))))
      (fun y v => v = (B.globalEval (q y)).f i t)
      (fun _ => ⟨_, rfl⟩)
      (fun s => open_eq q cq (((EtSite.map f).pullCxArrow A).global.f i s) t)
    exact ⟨s, ext_closed q (fun y hy => ⟨⟨y, hy⟩, hq _⟩) h⟩

lemma tuft_exact [IsTuft X]
    (he : ∀ x, Subsingleton ((A.stalk x).H i)) :
    Subsingleton (A.globalCx.H i) := by
  have : CompactSpace (closedPoints X) := isCompact_iff_compactSpace.mp IsTuft.closedCompact
  choose p hp using fun x : closedPoints X => OverPoint.center_surjective x.val
  have cp : Continuous (fun x => (p x).center) :=
    continuous_subtype_val.congr fun x => (hp x).symm
  refine Cx.exact_iff.mpr fun t ht => ?_
  obtain ⟨s, h⟩ := tuft_patch (A := A) p
    (fun x => (hp x).symm ▸ x.prop) cp
    (fun x y e => Subtype.ext ((hp x).symm.trans (e.trans (hp y))))
    (fun x v => (A.stalk (p x)).d (sub_add_cancel i 1) v = (A.globalEval (p x)).f i t)
    (fun x => Cx.exact_iff.mp (he _) _ (ht.map _))
    (fun s => open_eq p cp (A.globalCx.d (sub_add_cancel i 1) s) t)
  exact ⟨s, ext_closed p (fun x hx => ⟨⟨x, hx⟩, hp _⟩) h⟩

lemma tuft_qiso [IsTuft X] {B : CxSh (EtSite X)}
    {u : A.Hom B} (h : u.Qiso) : u.arrow.global.Qiso :=
  (fiber.acyclic_section_iff (u := u) (U := Sh.const _ Unit)).mp
    (fun i => tuft_exact (A := fiber u) (fun x => (Cx.fiber.acyclic_iff.mpr (h x)) i))

end CxSh

end OAI.NumberTheory.Transcendence
