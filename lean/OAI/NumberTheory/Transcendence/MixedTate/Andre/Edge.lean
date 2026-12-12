module
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc
public import OAI.NumberTheory.Transcendence.Geo.Topos.Cart
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodAug

/-!
# Left-edge maps

`CxSh.edge` sends hypercohomology to sections of a cohomology sheaf.
It is bijective in the lowest degree. More generally, if a map of
complexes is a cohomology isomorphism below degree n, the edge map
induces a bijection in degree n on kernels.

Proof: apply the exact sequence to the homotopy-cartesian square of
canonical truncations.
-/

@[expose] public section
noncomputable section

open Function
namespace OAI.NumberTheory.Transcendence.CxSh

variable {S T : Site} {A : CxSh S} {B : CxSh S}
  {C : CxSh T} {i : ℤ}

section

variable (A)

def coEdge (U : Sh S) (p : S.pt) (x : U p) : A.cochains U ⟶ₖ A.stalk p :=
  (A.stalkRetraction p).comp (A.god.sectionEval U p x)

lemma coEdge_into (U : Sh S) (p : S.pt) (x : U p) :
    (A.coEdge U p x).comp (A.intoCochains U) = A.sectionEval U p x := by
  have e : (A.god.sectionEval U p x).comp (A.intoCochains U) =
      (A.augment.app p).comp (A.sectionEval U p x) := rfl
  rw [coEdge, Cx.Hom.comp_assoc, e, ← Cx.Hom.comp_assoc, stalkRetraction_augment]
  rfl

lemma coEdge_H_into (U : Sh S) (p : S.pt) (x : U p) (a : (A.sectionCx U).H i) :
    (A.coEdge U p x).H i ((A.intoCochains U).H i a) = A.toH U i a p x := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, coEdge_into, toH_app]

end

lemma Arrow.coEdge_onCochains (f : A.Arrow C)
    {U : Sh S} {V : Sh T} (k : Sh.Piece f.base U V) (p : T.pt) (x : V p) :
    (C.coEdge V p x).comp (f.onCochains k) =
      (f.app p).comp (A.coEdge U _ (k.app p x)) := by
  rw [coEdge, coEdge, onCochains, Cx.Hom.comp_assoc, eval_onSection,
    ← Cx.Hom.comp_assoc, f.stalkRetraction_god, Cx.Hom.comp_assoc]
  rfl

lemma Hom.coEdge_onCochains (f : A.Hom B)
    (U : Sh S) (p : S.pt) (x : U p) :
    (B.coEdge U p x).comp (f.onCochains U) =
      (f.app p).comp (A.coEdge U p x) := by
  have e : (B.god.sectionEval U p x).comp (f.onCochains U) =
      (f.god.app p).comp (A.god.sectionEval U p x) := rfl
  rw [coEdge, coEdge, Cx.Hom.comp_assoc, e, ← Cx.Hom.comp_assoc,
    f.stalkRetraction_god, Cx.Hom.comp_assoc]

lemma Hom.coEdge_H (f : A.Hom B)
    (U : Sh S) (p : S.pt) (x : U p) (a : (A.cochains U).H i) :
    (B.coEdge U p x).H i ((f.onCochains U).H i a) =
      (f.app p).H i ((A.coEdge U p x).H i a) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, f.coEdge_onCochains, Cx.Hom.comp_H]
  rfl

lemma IsGE.into_low (h : A.IsGE i) (U : Sh S) :
    Bijective ((A.intoCochains U).H i) :=
  ⟨(A.intoCochains_H_low U i (fun p _ => h p) (sub_add_cancel i 1) (by omega)).2,
    (A.intoCochains_H_low U i (fun p _ => h p) rfl le_rfl).1⟩

lemma coEdge_sheet (A : CxSh S) (U : Sh S) (a : (A.cochains U).H i) :
    U.sheets.Map (A.H i).sheets (fun p x => (A.coEdge U p x).H i a) := by
  let f : A.Hom (A.truncGE i) := (A.truncGEKer i).π
  obtain ⟨b, hb⟩ := (truncGE.isGE.into_low U).2 ((f.onCochains U).H i a)
  apply (f.H i).map.reflect_map (fun p x => (Cx.truncGE.H_bijective le_rfl).1)
  have e : (fun p x => (f.H i).app p ((A.coEdge U p x).H i a)) =
      ((A.truncGE i).toH U i b).app := by
    funext p x
    rw [Hom.H_app, ← f.coEdge_H, ← hb, coEdge_H_into]
  rw [e]
  exact (toH _ _ _ b).map

def edgeOn (A : CxSh S) (U : Sh S) (i : ℤ) :
    (A.cochains U).H i →+ (A.H i).SectionsOn U where
  toFun a := ⟨_, A.coEdge_sheet U a⟩
  map_zero' := Sheets.Hom.ext (funext₂ fun p x => map_zero ((A.coEdge U p x).H i))
  map_add' a b := Sheets.Hom.ext (funext₂ fun p x => map_add ((A.coEdge U p x).H i) a b)

lemma edgeOn_apply (A : CxSh S) (U : Sh S) (a : (A.cochains U).H i)
    (p : S.pt) (x : U p) : A.edgeOn U i a p x = (A.coEdge U p x).H i a :=
  rfl

lemma edgeOn_into (A : CxSh S) (U : Sh S) (a : (A.sectionCx U).H i) :
    A.edgeOn U i ((A.intoCochains U).H i a) = A.toH U i a :=
  Sheets.Hom.ext (funext₂ fun p x => coEdge_H_into A _ p x _)

lemma Hom.edgeOn (f : A.Hom B) (U : Sh S) (a : (A.cochains U).H i) :
    B.edgeOn U i ((f.onCochains U).H i a) = (f.H i).onSection U (A.edgeOn U i a) :=
  Sheets.Hom.ext (funext₂ fun p x => f.coEdge_H _ p x _)

lemma Arrow.edgeOn (f : A.Arrow C)
    {U : Sh S} {V : Sh T} (k : Sh.Piece f.base U V) (a : (A.cochains U).H i) :
    C.edgeOn V i ((f.onCochains k).H i a) = (f.H i).onSection k (A.edgeOn U i a) := by
  refine Sheets.Hom.ext (funext₂ fun p x => ?_)
  rw [edgeOn_apply, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, f.coEdge_onCochains, Cx.Hom.comp_H]
  rfl

lemma IsGE.toH_low (h : A.IsGE i) (U : Sh S) : Bijective (A.toH U i) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨z, hz, rfl⟩ := Cx.cl_surj a
    have hz0 : z = 0 := by
      refine section_ext fun p x => ?_
      have e : A.toH U i ((A.sectionCx U).cl z) p x = 0 := by rw [ha]; rfl
      rw [toH_app, Cx.Hom.H_cl _ hz, Cx.cl_eq_zero (hz.map _), (h p).bdry_iff] at e
      rw [map_zero]
      exact e
    rw [hz0, Cx.cl_zero]
  · intro s
    have inj (p : S.pt) : Injective ((A.cyclesCl i).app p) := by
      rw [injective_iff_map_eq_zero]
      intro z hz
      rw [cyclesCl_apply, Cx.cl_eq_zero (A.cycle_cyclesVal ..), (h p).bdry_iff] at hz
      exact Subtype.ext hz
    obtain ⟨t, ht⟩ := (A.cyclesCl i).map.exists_map (fun p _ => inj p) s.map
      (fun p x => A.cyclesCl_surjective i p _)
    let z : (A.sectionCx U).E i := (A.cyclesVal i).onSection U t
    have hz : (A.sectionCx U).Cycle z := section_ext fun p x => A.cycle_cyclesVal i p (t p x)
    refine ⟨(A.sectionCx U).cl z, Sheets.Hom.ext (funext₂ fun p x => ?_)⟩
    rw [toH_app, Cx.Hom.H_cl _ hz, ← ht p x, cyclesCl_apply]
    rfl

lemma IsGE.bijective_edgeOn (h : A.IsGE i) (U : Sh S) :
    Bijective (A.edgeOn U i) := by
  have e : A.edgeOn U i ∘ (A.intoCochains U).H i = A.toH U i :=
    funext (edgeOn_into A U)
  rw [← (h.into_low U).of_comp_iff, e]
  exact h.toH_low _

end OAI.NumberTheory.Transcendence.CxSh
namespace OAI.NumberTheory.Transcendence

lemma AbSh.Hom.onSection_injective_over {S : Site} {A : AbSh S} {B : AbSh S}
    (f : A.Hom B) (U : Sh S) (h : ∀ p, U p → Injective (f.app p)) :
    Injective (f.onSection U) :=
  fun _ _ e => Sheets.Hom.ext (funext₂ fun p x =>
    h p x (congrArg (fun s => s.app p x) e))

namespace Cx
variable {X : Cx} {Y : Cx} {i j : ℤ}

lemma truncGEKer.H_bijective (h : j < i) :
    Bijective ((X.truncGEKer i).ι.H j) :=
  ⟨truncGEKer.H_injective j, surj_of_exact_zero
    ((X.truncGEKer i).shortExact.exact_mid j) (truncGE.isGE.H j h)⟩

lemma truncGEKer.restrict_qiso (f : X ⟶ₖ Y) (i : ℤ) :
    (f.restrict (truncGEKer.mapsTo f i)).Qiso ↔ ∀ j, j < i → Bijective (f.H j) := by
  constructor
  · intro hf j h
    exact (bijective_H_iff_square (f.ι_restrict _).symm (truncGEKer.H_bijective h)
      (truncGEKer.H_bijective h)).mp (hf j)
  intro hf j
  rcases lt_or_ge j i with h | h
  · exact (bijective_H_iff_square (f.ι_restrict _).symm (truncGEKer.H_bijective h)
      (truncGEKer.H_bijective h)).mpr (hf j h)
  · exact bijective_of_subsingletons _ (truncGEKer.H_zero h) (truncGEKer.H_zero h)

lemma truncGE.isCart_iff (f : X ⟶ₖ Y) (i : ℤ) :
    IsCart (X.truncGEKer i).π f (f.mapQuot (truncGEKer.mapsTo f i))
        (Y.truncGEKer i).π ↔ ∀ j, j < i → Bijective (f.H j) :=
  (ShortExact.isCart_right_iff _ _ _ (f.ι_restrict _) (f.mapQuot_π _).symm
    (X.truncGEKer i).shortExact (Y.truncGEKer i).shortExact).trans (truncGEKer.restrict_qiso f i)

end Cx

namespace CxSh

variable {S : Site} {A : CxSh S} {B : CxSh S} {i : ℤ}

lemma truncGE.isCart_iff (f : A.Hom B) (i : ℤ) :
    IsCart (A.truncGEKer i).π f (f.mapQuot (truncGEKer.mapsTo' f i))
        (B.truncGEKer i).π ↔ ∀ p j, j < i → Bijective ((f.app p).H j) :=
  forall_congr' fun p => Cx.truncGE.isCart_iff (f.app p) i

/-- For a map inducing stalk cohomology isomorphisms below degree i,
the square of edge maps in degree i is cartesian. -/
lemma Hom.edgeOn_lift (f : A.Hom B)
    (hf : ∀ p j, j < i → Bijective ((f.app p).H j))
    (U : Sh S) (s : (A.H i).SectionsOn U) (b : (B.cochains U).H i)
    (e : (f.H i).onSection U s = B.edgeOn U i b) :
    ∃! a, A.edgeOn U i a = s ∧ (f.onCochains U).H i a = b := by
  let u := (A.truncGEKer i).π
  let v := (B.truncGEKer i).π
  let g := f.mapQuot (truncGEKer.mapsTo' f i)
  have w : IsCart u f g v := (truncGE.isCart_iff f i).mpr hf
  have hi : Injective ((u.H i).onSection U) :=
    AbSh.Hom.onSection_injective_over _ _ fun _ _ => (Cx.truncGE.H_bijective le_rfl).1
  obtain ⟨y, hy⟩ := (truncGE.isGE.bijective_edgeOn U).2 ((u.H i).onSection U s)
  have sq : (g.onCochains U).H i y = (v.onCochains U).H i b := by
    apply (truncGE.isGE.bijective_edgeOn U).1
    rw [Hom.edgeOn, Hom.edgeOn, hy, ← e]
    rw [← AddMonoidHom.comp_apply, ← AbSh.Hom.comp_onSection, ← Hom.comp_H,
      w.comm, Hom.comp_H, AbSh.Hom.comp_onSection, AddMonoidHom.comp_apply]
  obtain ⟨a, ha, ha'⟩ := ((w.onCochains U).mid_exact ..).mp sq
  refine ⟨a, ⟨hi ?_, ha'⟩, ?_⟩
  · rw [← u.edgeOn, ha, hy]
  · rintro a' ⟨h1,h2⟩
    refine (w.onCochains U).joint_inj (sub_add_cancel i 1)
      ((truncGE.isGE.cochains U).H _ (by omega)) ?_ (h2.trans ha'.symm)
    rw [ha]
    apply (truncGE.isGE.bijective_edgeOn U).1
    rw [Hom.edgeOn, h1, hy]

lemma IsHGE.bijective_edgeOn (h : A.IsHGE i) (U : Sh S) :
    Bijective (A.edgeOn U i) := by
  rw [bijective_iff_existsUnique]
  intro s
  have t := (0 : A.Hom A).edgeOn_lift
    (fun p j hj => Cx.bijective_of_subsingletons _ (h p j hj) (h p j hj)) U s 0
    (by rw [Hom.zero_H, AbSh.Hom.zero_onSection, map_zero]; rfl)
  simpa only [Hom.onCochains_zero, Cx.Hom.zero_H, AddMonoidHom.zero_apply,
    and_true] using t

abbrev edge (A : CxSh S) (i : ℤ) : A.Rsections.H i →+ (A.H i).Sections :=
  A.edgeOn (.const _ Unit) i

lemma IsHGE.bijective_edge (h : A.IsHGE i) : Bijective (A.edge i) :=
  h.bijective_edgeOn _

lemma Hom.edge_lift (f : A.Hom B)
    (hf : ∀ p j, j < i → Bijective ((f.app p).H j))
    (s : (A.H i).Sections) (b : B.Rsections.H i)
    (e : ∀ p, (f.app p).H i (s p ()) = B.edge i b p ()) :
    ∃! a, A.edge i a = s ∧ f.rg.H i a = b :=
  f.edgeOn_lift hf (.const _ Unit) s b (Sheets.Hom.ext (funext₂ fun p _ => e p))

lemma Hom.zero_of_edge_zero (f : A.Hom B)
    (hf : ∀ p j, j < i → Bijective ((f.app p).H j))
    (a : A.Rsections.H i) (h : f.rg.H i a = 0)
    (ha : ∀ p, A.edge i a p () = 0) : a = 0 := by
  refine (f.edge_lift hf 0 0 ?_).unique
    ⟨Sheets.Hom.ext (funext₂ fun p _ => ha p), h⟩
    ⟨map_zero _, map_zero _⟩
  intro p
  rw [map_zero]
  exact map_zero _

end CxSh
end OAI.NumberTheory.Transcendence
