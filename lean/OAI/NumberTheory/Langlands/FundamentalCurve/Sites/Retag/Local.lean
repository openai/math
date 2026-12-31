module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.PositionSite
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Display

/-!
# Positioning of decorations
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag

open CategoryTheory

variable {k l : Type} [Field k] [Field l] (e : Retag k l)
  {R S T : CommAlgCat.{0} k}


open Forms

def deco (d : Deco (e.al R)) : Deco R where
  denom := d.denom
  saturated := d.saturated
  trust f := d.trust (e.via f)
  trust_map f g := d.trust_map (e.via f) (e.via g)
  unitBills := d.unitBills

variable {n : Type} [Field n]

theorem deco_refl (d : Deco R) : (refl k).deco d = d := rfl

theorem deco_trans (i : Retag l n) (d : Deco ((e.trans i).al R)) :
    (e.trans i).deco d = e.deco (i.deco d) := rfl

theorem deco_surjective : Function.Surjective (e.deco (R := R)) := by
  have : Function.Surjective ((e.trans e.symm).deco (R := R)) := by
    rw [trans_symm]; exact Function.surjective_id
  intro d
  obtain ⟨d',rfl⟩ := this d
  exact ⟨e.symm.deco d',rfl⟩

theorem deco_hom {d : Deco (e.al R)} {d' : Deco (e.al S)} {f} :
    (e.deco d).Hom (e.deco d') f ↔ d.Hom d' (e.via f) := by
  constructor
  · intro h
    refine ⟨h.denom, ?_, h.unitBills⟩
    intro T
    obtain ⟨T,rfl⟩ := e.al_bijective.surjective T
    exact fun g => h.trust (e.rev g)
  · intro h
    exact ⟨h.denom, fun g => h.trust (e.via g), h.unitBills⟩


theorem deco_bijective : Function.Bijective (e.deco (R := R)) := by
  refine ⟨?_, e.deco_surjective⟩
  intro d d' h
  exact Deco.Hom.antisymm
    ((e.deco_hom (f := 𝟙 R)).mp (by rw [h]; exact Deco.hom_id _))
    ((e.deco_hom (f := 𝟙 R)).mp (by rw [h]; exact Deco.hom_id _))

theorem deco_push (d : Deco (e.al R)) (f : R ⟶ S) :
    (e.deco d).push f = e.deco (d.push (e.via f)) := rfl

variable {D E : Display l}

def family (F : Deco.Family D) : Deco.Family (e.site D) where
  dec X := e.deco (F.dec ((e.visit D).obj X))
  hom f := e.deco_hom.mpr (F.hom ((e.visit D).map f))

theorem family_refl {D : Display k} (F : Deco.Family D) :
    (refl k).family F = F := rfl

theorem family_exact {F : Deco.Family D} (h : F.Exact) : (e.family F).Exact :=
  fun f => congrArg e.deco (h ((e.visit D).map f))

theorem family_mapping {F : Deco.Family D} {G : Deco.Family E} {p}
    (h : F.Mapping G p) : (e.family F).Mapping (e.family G) (e.siteMap p) :=
  fun X => e.deco_hom.mpr (h ((e.visit E).obj X))

/-- Common presentation of positioned decoration tests. -/
abbrev studio := e.site (Deco.display l)

/-- Matching decoration. -/
def read : View (refl k) e.studio (Deco.display k) where
  data X := e.deco X.data
  map' f := Deco.arrow (f := (baseMap f).unop) (e.deco_hom.mpr (Deco.arrow_hom ((e.visit _).map f)))

  id' _ := rfl
  comp' _ _ := rfl
  base' _ := rfl

theorem read_reindex : e.read.Reindex where
  obj := by
    constructor
    · rintro ⟨R,d⟩ ⟨S,d'⟩ h
      have hh : R = S := congrArg Display.Test.base h
      subst S
      obtain rfl : d = d' := e.deco_bijective.injective (eq_of_heq ((Display.Test.mk.inj h).2))
      rfl
    · rintro ⟨R,d⟩
      obtain ⟨d,rfl⟩ := e.deco_bijective.surjective d
      exact ⟨⟨R,d⟩,rfl⟩
  map {X Y} := by
    let w := e.visit (Deco.display l)
    constructor
    · intro f g h
      change w.map f = w.map g
      exact Deco.arrow_ext (congrArg e.map (congrArg baseMap h))
    · intro f
      have h := e.deco_hom.mp (Deco.arrow_hom f)
      exact ⟨(Deco.arrow (X := w.obj X) (Y := w.obj Y) h), rfl⟩

instance : IsDenseView e.read := e.read_reindex.dense


/-- If an abstract ring map between algebras is compatible with some
pair of maps out of a third algebra, it's compatible with scalars. -/
def under {R S T : CommAlgCat.{0} k} (u : S →+* T) (f : R ⟶ S) (g : R ⟶ T)
    (h : ∀ a, u (f a) = g a) : S ⟶ T :=
  CommAlgCat.ofHom { u with
    commutes' := fun x =>
      (congrArg u (f.hom.commutes x).symm).trans ((h _).trans (g.hom.commutes x)) }

/-- If compatible into an ambient algebra with target embedding, likewise. -/
def over {R S T : CommAlgCat.{0} k} (u : S →+* T) (f : S ⟶ R) (g : T ⟶ R)
    (h : ∀ a, g (u a) = f a) (hg : Function.Injective g) : S ⟶ T :=
  CommAlgCat.ofHom { u with
    commutes' := fun x => hg ((h _).trans ((f.hom.commutes x).trans (g.hom.commutes x).symm)) }

variable (d : Deco (e.al R))

/-- Meromorphic ring. Both ways definitionally the identity. -/
def merIso : e.al (e.deco d).Mer ≅ d.Mer where
  hom := under (.id _) (e.via (e.deco d).mer) d.mer (fun _ => rfl)
  inv := under (.id _) d.mer (e.via (e.deco d).mer) (fun _ => rfl)
  hom_inv_id := rfl
  inv_hom_id := rfl

theorem merIso_under :
    e.via (e.deco d).mer ≫ (e.merIso d).hom = d.mer := rfl

theorem mem_pb {x : R} : x ∈ (e.deco d).pb ↔ (x : e.al R) ∈ d.pb := by
  constructor
  · refine fun h => Algebra.adjoin_induction (p := fun x _ => x ∈ d.pb)
      (fun _ hx => Algebra.subset_adjoin hx)
      (fun a => ?_)
      (fun _ _ _ _ => d.pb.add_mem)
      (fun _ _ _ _ => d.pb.mul_mem) h
    rw [← e.al_scalars]
    exact d.pb.algebraMap_mem _
  · refine fun h => Algebra.adjoin_induction (A := e.al R) (p := fun x _ => x ∈ (e.deco d).pb)
      (fun _ hx => Algebra.subset_adjoin hx)
      (fun b => ?_)
      (fun _ _ _ _ => (e.deco d).pb.add_mem)
      (fun _ _ _ _ => (e.deco d).pb.mul_mem) h
    obtain ⟨a,rfl⟩ := e.equiv.surjective b
    rw [e.al_scalars]
    exact (e.deco d).pb.algebraMap_mem _


def viaOver {R S T : CommAlgCat.{0} k}
    (f : S ⟶ R) (g : T ⟶ R) (u : S → T) (h : ∀ a, g (u a) = f a)
    (hg : Function.Injective g) : S ⟶ T :=
  over {
    toFun := u
    map_one' := hg (by simp [h])
    map_mul' _ _ := hg (by simp [h])
    map_zero' := hg (by simp [h])
    map_add' _ _ := hg (by simp [h]) } f g h hg

def viaOverIso {R S T : CommAlgCat.{0} k}
    (f : S ⟶ R) (g : T ⟶ R) (u : S → T) (v : T → S)
    (hu : ∀ a, g (u a) = f a) (hv : ∀ b, f (v b) = g b)
    (hf : Function.Injective f) (hg : Function.Injective g) :
    {i : S ≅ T // i.hom ≫ g = f} := ⟨{
  hom := viaOver f g u hu hg
  inv := viaOver g f v hv hf
  hom_inv_id := CommAlgCat.hom_ext (AlgHom.ext fun _ => hf ((hv _).trans (hu _)))
  inv_hom_id := CommAlgCat.hom_ext (AlgHom.ext fun _ => hg ((hu _).trans (hv _))) }, CommAlgCat.hom_ext (AlgHom.ext hu)⟩

@[no_expose] def pbData :
    {i : e.al (e.deco d).Pb ≅ d.Pb // i.hom ≫ d.inc = e.via (e.deco d).inc} :=
  viaOverIso (e.via (e.deco d).inc) d.inc
    (fun a => ⟨a.val, (mem_pb e d).mp a.property⟩)
    (fun a => ⟨a.val, (mem_pb e d).mpr a.property⟩)
    (fun _ => rfl) (fun _ => rfl)
    (fun _ _ h => Subtype.ext h) (fun _ _ h => Subtype.ext h)

def pbIso := (e.pbData d).val

theorem pbIso_over : (e.pbIso d).hom ≫ d.inc = e.via (e.deco d).inc := (e.pbData d).property

variable {d} {d' : Deco (e.al S)} {f : R ⟶ S}

theorem pbIso_natural (h : (e.deco d).Hom (e.deco d') f) :
    e.via h.pbMap ≫ (e.pbIso d').hom =
      (e.pbIso d).hom ≫ (e.deco_hom.mp h).pbMap := by
  have : Mono d'.inc := ⟨fun i j hij => CommAlgCat.hom_ext (AlgHom.ext fun x => Subtype.ext
    (congrArg (fun (m : _ ⟶ e.al S) => m x) hij))⟩
  rw [← cancel_mono d'.inc, Category.assoc, Category.assoc, pbIso_over,
    ← via_comp, h.pbMap_inc, (e.deco_hom.mp h).pbMap_inc, via_comp,
    ← Category.assoc, pbIso_over]

theorem merIso_natural (h : (e.deco d).Hom (e.deco d') f) :
    e.via h.merMap ≫ (e.merIso d').hom =
      (e.merIso d).hom ≫ (e.deco_hom.mp h).merMap := by
  rw [← cancel_epi (e.merIso d).inv, Iso.inv_hom_id_assoc, ← cancel_epi d.mer]
  let g := e.deco_hom.mp h
  rw [g.mer_merMap, ← Category.assoc, ← e.merIso_under d, Category.assoc _ (e.merIso d).hom,
    Iso.hom_inv_id, Category.comp_id, ← Category.assoc, ← via_comp, h.mer_merMap,
    via_comp, Category.assoc, e.merIso_under]

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Retag
