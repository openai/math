module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.WeightBounds
import OAI.NumberTheory.Transcendence.Geo.TopSite.Local
import OAI.NumberTheory.Transcendence.Geo.Topos.PushBCSingle
import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Lowest weight

For a good pair the lowest weight of the cohomology of the open
is the image from the compactification. This file reduces to
the elementary connectivity property of the open immersion.
-/

public section

open CategoryTheory AlgebraicGeometry Function TopologicalSpace

namespace OAI.NumberTheory.Transcendence

namespace TopSite

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))

/-- Arbitrarily small neighborhoods with connected (in particular nonempty)
preimage. -/
@[expose]
def ConnectedPreimageBasis : Prop :=
  ∀ (U : Opens Y) (y : Y), y ∈ U → ∃ V : Opens Y, y ∈ V ∧ V ≤ U ∧
    IsConnected (f ⁻¹' (V : Set Y))


variable {f}

namespace ConnectedPreimageBasis

variable {A : Type}

private lemma bijectivePush (hf : ConnectedPreimageBasis f)
    (a : (Sheets.const (TopSite Y) A).Hom ((map f).pushSheets (Sheets.const (TopSite X) A)))
    (e : ∀ x v, (map f).counit _ x (a (f x) v) = v)
    (y : Y) : Bijective (a y) := by
  let c (U : Opens Y) (v : A) : ((map f).over U).Hom (Sheets.const (TopSite X) A) :=
    ⟨fun _ _ => v, fun {_} _ _ => Sheets.global_const (TopSite X) v _⟩
  have ha {U : Opens Y} (hy : y ∈ U) (v : A) :
      a y v = (map f).pushGerm (U := U) (q := y) ⟨hy⟩ (c U v) := by
    let σ : (Sheets.const (TopSite Y) A).Sec U :=
      Sheets.mkSec _ _ (Sheets.global_const (TopSite Y) v U)
    have m := (map f).pushGerm_fromPushSec (q := y) ⟨hy⟩ (a.comp σ)
    rwa [show (map f).fromPushSec (a.comp σ) = c U v from by ext x _; exact e x v,
      eq_comm] at m
  constructor
  · intro v w h
    rw [ha (U := ⊤) trivial v, ha (U := ⊤) trivial w, Geom.pushGerm_eq] at h
    obtain ⟨U,hy,i,_,eq⟩ := h
    obtain ⟨_,_,le,hc⟩ := hf U y hy.down
    obtain ⟨x,hx⟩ := hc.nonempty
    exact congrArg (fun s => Sheets.Hom.app s x ⟨le hx⟩) eq

  · intro z
    obtain ⟨U,hy,σ,rfl⟩ := (map f).pushGerm_surj z
    obtain ⟨V,hy',le,hc⟩ := hf U y hy.down
    obtain ⟨x,hx⟩ := hc.nonempty
    refine ⟨σ x ⟨le hx⟩, ?_⟩
    rw [ha hy.down, Geom.pushGerm_eq]
    refine ⟨V, ⟨hy'⟩, homOfLE le, Subsingleton.elim .., ?_⟩
    let W := Opens.comap f V
    have loc := Sheets.good_const_iff.mp (σ.map (U := W) (s := fun _ hz => ⟨le hz.down⟩)
      trivial)
    have : PreconnectedSpace W := Subtype.preconnectedSpace hc.isPreconnected
    ext b hb
    exact loc.apply_eq_of_preconnectedSpace ⟨x,hx⟩ ⟨b,hb.down⟩

lemma adjoint_qiso (hf : ConnectedPreimageBasis f) (A : Cx.{0}) :
    ((map f).adjoint (.const (map f) (.id A)) rfl).Qiso := by
  intro y
  apply Cx.Hom.qiso_of_bijective
  intro i
  let a := (map f).adjoint (.const (map f) (.id A)) rfl
  exact hf.bijectivePush (A := A.E i) ⟨fun z => (a.app z).f i, a.map i⟩
    (fun x v =>
      congrArg (fun u : (CxSh.const (TopSite Y) A).Arrow (CxSh.const (TopSite X) A) => ((CxSh.Arrow.app u x).f i) v)
        ((map f).counit_adjoint (.const (map f) (.id A)) rfl)) y

lemma Radjoint_qisoLE (hf : ConnectedPreimageBasis f)
    {A : Cx.{0}} {n} (hA : A.IsGE n) :
    ((map f).Radjoint (.const (map f) (.id A)) rfl).QisoLE n :=
  ((map f).pushToR_qisoLE (fun _ => hA)).comp (fun y i _ => hf.adjoint_qiso A y i)

end ConnectedPreimageBasis
end TopSite

namespace Geom


attribute [local irreducible] leray
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

variable {S : Site} {T : Site} (f : Geom S T) {A : CxSh S} {B : CxSh T}

lemma exists_of_weight (u : B.Arrow A) (e : u.base = f)
    (hA : A.BoundedBelow) (hB : B.IsLE 0)
    (hu : (f.Radjoint u e).QisoLE 0)
    (i) (x) (hx : f.LerayWeight A i i x) :
    ∃ y, u.rg.H i y = x := by
  let g := CxSh.truncLE.lift (f.Radjoint u e) hB
  have hg : g.Qiso := by
    have k : g.QisoLE 0 := CxSh.truncLE.qisoLE.cancel_left hu
    intro p n
    rcases le_or_gt n 0 with h | h
    · exact k p n h
    have := (hB p).H n h
    have := (CxSh.truncLE.isLE (X := f.Rpush A) p).H n h
    exact ⟨fun {_ _} _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩
  rw [LerayWeight, sub_self] at hx
  obtain ⟨z,hz⟩ := hx
  obtain ⟨y,rfl⟩ := (hg.rg i).surjective z
  refine ⟨y, (f.leray_qiso hA i).injective ?_⟩
  rw [leray_Radjoint_H _ hA _ e, ← hz, ← AddMonoidHom.comp_apply,
    ← Cx.Hom.comp_H, ← CxSh.Hom.rg_comp]
  rfl

end Geom

namespace Cell
open Geo

attribute [local irreducible]
  CxSh.sectionCx CxSh.god CxSh.Arrow.rg CxSh.Hom.rg
  Cell.coh Cell.betSh Cx.Hom.H

variable {K : Type} [Field K] [Mixed] (s : K →+* ℂ) (B : SNC K)

private lemma inRange (hj : TopSite.ConnectedPreimageBasis (B.j.an (Sp.pt s))) (i)
    (x) (hx : x ∈ (single B.U).W s ℚ i i) :
    x ∈ LinearMap.range (pullB (Sp.pt s) ℚ i (singleMap B.j)) := by
  have hg := ZigComparison.zigs (single B.U) (Sp.pt s) ℚ i
  have hw := (sn_single_mem_W s (algebraMap ℚ ℂ) i i B
    ((zig_single_iff B.U x _).mp (hg.zig_betSh x))).mp hx
  let f := (anSites s).map B.j
  obtain ⟨z,hz⟩ := f.exists_of_weight (.const f (.id (Cx.single 0 ℚ))) rfl
    ⟨_, fun _ => Cx.single.isGE⟩ (fun _ => Cx.single.isLE)
      (hj.Radjoint_qisoLE Cx.single.isGE) i _ hw
  obtain ⟨z,rfl⟩ := (Cx.isoH (cohSingleIso (anGod s ℚ) B.bar) i).surjective z
  let y := (single B.bar).shBet (SFT.anFunctor (Sp.pt s)) ℚ i z

  refine ⟨y, hg.bijective_betSh.injective ((hg.betSh_eq ..).mpr ?_)⟩
  apply (zig_single_iff B.U ..).mpr
  rw [← hz]
  change Betti.ClassZig (singleB _ ℚ i _ _) _
  rw [singleB_pullB]
  exact ((zig_single_iff B.bar y z).mp
    ((ZigComparison.zigs (single B.bar) _ ℚ i).zig_shBet z)).pull _

theorem sn_W_min_of_connected (hj : TopSite.ConnectedPreimageBasis (B.j.an (Sp.pt s)))
    (k : Type) [Field k] [CharZero k] (i : ℤ) :
    (single B.U).W s k i i = LinearMap.range (pullB (Sp.pt s) k i (singleMap B.j)) := by
  apply le_antisymm
  · rw [← spanMap_W_rat, Submodule.spanMap_le_iff_le_comap]
    intro x hx
    obtain ⟨y,rfl⟩ := inRange s B hj i x hx
    exact ⟨_, (coeffB_pullB ..).symm⟩
  · rintro _ ⟨x,rfl⟩
    apply pullB_mem_W
    rw [projective_W_top _ _ _ le_rfl]
    exact Submodule.mem_top

end Cell
end OAI.NumberTheory.Transcendence
