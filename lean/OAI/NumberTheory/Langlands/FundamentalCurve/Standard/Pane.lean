module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Patch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Record.Chart.Immersion
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Away
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Joint
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SpaceGlue
import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Cartesian

/-!
# Principal opens and open restriction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard

open Sites CategoryTheory PrimeSpectrum

variable {k : Type} [CommRing k]

/-- Zariski locally principal at a point. -/
def SingleAt {S : Aff k} (U : affOpen S) (p : S.space) : Prop :=
  ∃ a b, p ∈ basicOpen a ∧ basicOpen a ⊓ U = basicOpen a ⊓ basicOpen b

variable {S T : Aff k}

theorem SingleAt.change (f : S ⟶ T) (U : affOpen T) (p) :
    SingleAt U (spaceMap f p) → SingleAt (preimage f U) p := by
  rintro ⟨a,b,hp,E⟩
  exact ⟨coeff f a,coeff f b,by rwa [← preimage_basicOpen, mem_preimage],
    by rw [← preimage_basicOpen, ← preimage_basicOpen, ← preimage_inf, E, preimage_inf]⟩

private theorem unit (b : S.unop) : basicOpen b = ⊤ ↔ IsUnit b := by
  rw [← affD_span_singleton, affD_eq_top_iff, Ideal.span_singleton_eq_top]

private theorem clear {f : S ⟶ T} {t} (hf : IsPrincipal f t) (x : S.unop) :
    ∃ a, preimage f (basicOpen a) = basicOpen x := by
  let := affAlg f
  have : IsLocalization.Away t S.unop := hf
  obtain ⟨n,a,h⟩ := IsLocalization.Away.surj t x
  change _ = coeff f a at h
  have u : IsUnit ((algebraMap T.unop S.unop) t) :=
    IsPrincipal.map_unit (f := f.unop) hf
  exact ⟨a, by rw [preimage_basicOpen, ← h, basicOpen_mul,
    (unit (S := S) _).mpr (u.pow n), inf_top_eq]⟩

theorem SingleAt.localize {f : S ⟶ T} {t} (hf : IsPrincipal f t) (U : affOpen T) (p) :
    SingleAt (preimage f U) p → SingleAt U (spaceMap f p) := by
  rintro ⟨a,b,n,e⟩
  obtain ⟨x,ex⟩ := clear hf a
  obtain ⟨y,ey⟩ := clear hf b
  rw [← ex] at n
  rw [← ex, ← ey, ← preimage_inf, ← preimage_inf] at e
  refine ⟨t*x,y, ?_, ?_⟩
  · rw [basicOpen_mul]
    exact ⟨hf.space_range.le ⟨p,rfl⟩, n⟩
  rw [basicOpen_mul, inf_assoc, inf_assoc]
  ext q
  exact and_congr_right fun h => by
    obtain ⟨r,rfl⟩ := hf.space_range.ge h
    erw [← mem_preimage, e]
    rfl

variable {D E : Display k}

def CutPatch (V : E.Patch) : Prop :=
  ∀ X, ∃ x : X.base.unop, V.on X = basicOpen x

/-- Equivalence onto a patch, principal on each test. -/
structure Pane (F : DisplayMap D E) (O : E.Patch) : Prop where
  onto : Record.Chart.Onto F (fun X => O.on X = ⊤)
  cut : CutPatch O

namespace Pane

variable [IsPrest E] {F : DisplayMap D E} {O : E.Patch} (w : Pane F O)
include w

theorem slice (X : E.Test) :
    ∃ Y a, ∃ g : F.obj Y ⟶ X, IsPrincipal (baseMap g) a ∧ O.on X = basicOpen a := by
  obtain ⟨a,e⟩ := w.cut X
  obtain ⟨y,g,-,b⟩ := IsPrest.hasLift X (toAway _ a).op
  obtain ⟨z,h,r⟩ := w.onto.lift ⟨_,y⟩ (by
    rw [← O.map g,b,e,preimage_basicOpen]
    exact (unit (S := .op _) _).mpr (toAway_unit _ a))
  refine ⟨⟨_,z⟩,a,h.hom ≫ g,?_,e⟩
  rw [baseMap_comp,r,Category.id_comp,b]
  exact principal_toAway _ _

theorem check (X : E.Test) {U V : affOpen X.base} (h : U ≤ O.on X)
    (k : ∀ Y (g : F.obj Y ⟶ X), preimage (baseMap g) U ≤ preimage (baseMap g) V) :
    U ≤ V := by
  obtain ⟨Y,a,g,hg,e⟩ := w.slice X
  rw [e] at h
  intro p hp
  obtain ⟨_,rfl⟩ := hg.space_range.ge (h hp)
  exact k Y g hp

private theorem extends_at (W : D.Patch) (X : E.Test) :
    ∃ U, U ≤ O.on X ∧ ∀ Y (f : F.obj Y ⟶ X), preimage (baseMap f) U = W.on Y := by
  obtain ⟨Z,a,g,hg,e⟩ := w.slice X
  let j := spaceMap (baseMap g)
  refine ⟨⟨j '' (W.on Z), hg.space_open _ (W.on Z).isOpen⟩, ?_, fun Y f => ?_⟩
  · rw [e]
    rintro _ ⟨z,-,rfl⟩
    exact hg.space_range.le ⟨z,rfl⟩
  have tu : preimage (baseMap f) (basicOpen a) = ⊤ := by rw [← e,O.map,w.onto.mem]
  rw [preimage_basicOpen, unit] at tu
  obtain ⟨l,b⟩ := IsPrincipal.exists_lift (f := (baseMap g).unop) hg (baseMap f).unop tu
  obtain ⟨h,r,-⟩ := (IsPrest.cartesian g).exists_lift f l.op (congrArg Quiver.Hom.op b.symm)
  obtain ⟨q,rfl⟩ := (w.onto.map _ _).surjective h
  rw [← r,baseMap_comp,F.base_map, ← W.map q]
  have inj : Function.Injective j := by
    let := affAlg (baseMap g)
    have : IsLocalization.Away a Z.base.unop := hg
    exact PrimeSpectrum.localization_comap_injective Z.base.unop (Submonoid.powers a)
  ext p
  change spaceMap (baseMap q ≫ (show Z.base ⟶ X.base from baseMap (X := F.obj Z) g)) p ∈ j '' (W.on Z) ↔ _
  rw [spaceMap_comp]
  exact inj.mem_set_image

theorem extend (W : D.Patch) : ∃ U, U ≤ O ∧ U.restrict F = W := by
  choose u h k using w.extends_at W
  have map {X Y} (f : X ⟶ Y) : preimage (baseMap f) (u Y) = u X := by
    have e Z (g : F.obj Z ⟶ X) :
        preimage (baseMap g) (preimage (baseMap f) (u Y)) = preimage (baseMap g) (u X) := by
      rw [← preimage_comp, ← baseMap_comp, k, k]
    refine (w.check X ?_ (fun Z g => (e Z g).le)).antisymm
      (w.check X (h X) (fun Z g => (e Z g).ge))
    rw [← O.map f]
    exact fun _ hp => h Y hp
  exact ⟨⟨u,map⟩,h, Display.Patch.ext fun Y => by simpa using k (F.obj Y) Y (𝟙 _)⟩

theorem pull_le {U V : E.Patch} (h : U.restrict F ≤ V.restrict F) :
    U ⊓ O ≤ V := by
  intro X
  refine w.check X inf_le_right (fun Y g => ?_)
  rw [Display.Patch.inf_on, preimage_inf, U.map, V.map]
  exact inf_le_left.trans (h Y)

theorem reflects_le {U V : E.Patch} (open_ : V ⊔ O = ⊤)
    (h : U.restrict F ≤ V.restrict F) : U ≤ V := by
  rw [← inf_top_eq U, ← open_, inf_sup_left]
  exact sup_le inf_le_right (w.pull_le h)

theorem lift_above {U : E.Patch} {W : D.Patch} (h : U.restrict F ≤ W) :
    ∃ V, U ≤ V ∧ V.restrict F = W := by
  obtain ⟨z,-,e⟩ := w.extend W
  exact ⟨U ⊔ z, le_sup_left, by rw [Display.Patch.restrict_sup,e,sup_eq_right.mpr h]⟩

theorem single {V : E.Patch} (h : ∀ Y p, SingleAt ((V.restrict F).on Y) p)
    (X) (p) (hp : p ∈ O.on X) : SingleAt (V.on X) p := by
  obtain ⟨Y,a,g,hg,e⟩ := w.slice X
  rw [e] at hp
  obtain ⟨q,rfl⟩ := hg.space_range.ge hp
  apply SingleAt.localize hg
  rw [V.map]
  exact h Y q

end Pane

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard
