module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.ArCenter
public import OAI.NumberTheory.Transcendence.Geo.Deligne.MV
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExcision
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodData
public import OAI.NumberTheory.Transcendence.Geo.Topos.DiagramRG

/-!
# Valuation cohomology presheaves as skyscrapers

If Godement data transport bijectively along the structure morphism.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite AlgebraicGeometry Function

namespace OAI.NumberTheory.Transcendence.Deep

abbrev arSites {B k : Type} [CommRing B] [Field k] (ι : B →+* k) :=
  valSites.pre (arSpace ι)

namespace arSites

variable {B k : Type} [CommRing B] [Field k] {ι : B →+* k}

abbrev Point (ι : B →+* k) (X : SchFT k) := ((arSites ι).obj X).pt
abbrev BasePt (ι : B →+* k) := Point ι (SFT.base (Sp k))

@[implicit_reducible]
def arPt (p : BasePt ι) : ArPt k where
  Ω := p.idx.K
  W := p.idx.large
  emb := (ValPoint.largePt p).toRingHom

variable {X Y : SchFT k}


lemma on_lift (p : BasePt ι) (x : (arPt p).on X) : x.val.hom ≫ X.π = p.hom.left :=
  congrArg (fun z => z.hom) (x.prop.trans (Sp.pt_toRingHom (ValPoint.largePt p)))

@[implicit_reducible]
def lift (p : BasePt ι) (x : (arPt p).on X) : Point ι X := ⟨p.idx,
  Arrow.homMk x.val.hom p.hom.right (by
    change x.val.hom ≫ X.π ≫ Sp.map ι = _
    rw [← Category.assoc, on_lift]
    simpa [arSpace.hom] using! Arrow.w p.hom)⟩

lemma lift_base (p : BasePt ι) (x : (arPt p).on X) :
    (arSites ι).map X.toBase (lift p x) = p :=
  congrArg (OverPoint.mk p.idx) (Arrow.hom_ext _ _ (on_lift p x) (Category.comp_id _))

lemma lift_map (p : BasePt ι) (x : (arPt p).on X) (f : X ⟶ Y) :
    (arSites ι).map f (lift p x) = lift p (f.pt x) :=
  congrArg (OverPoint.mk p.idx) (Arrow.hom_ext _ _ rfl (Category.comp_id _))

lemma lift_injective (p : BasePt ι) : Injective (lift (X := X) p) := by
  intro x y e
  have eh := eq_of_heq (show HEq (lift p x).hom (lift p y).hom by rw [e])
  exact Subtype.ext <| Scheme.pt.ext <| congrArg (·.left) eh

lemma lift_bijective (ι : B →+* k) (X : SchFT k) :
    Bijective (fun s : Σ p : BasePt ι, (arPt p).on X => lift s.1 s.2) := by
  constructor
  · rintro ⟨p,x⟩ ⟨q,y⟩ (e : lift p x = lift q y)
    have : p = q := (lift_base p x).symm.trans ((congrArg _ e).trans (lift_base q y))
    subst q
    cases lift_injective p e
    rfl
  · intro z
    let p := (arSites ι).map X.toBase z
    let x : (arPt p).on X :=
      ⟨ValPoint.largePt z, (Sp.pt_toRingHom (ValPoint.largePt p)).symm⟩
    exact ⟨⟨p,x⟩, congrArg (OverPoint.mk z.idx) (Arrow.hom_ext _ _ rfl (Category.comp_id _))⟩

variable {A : Coeffs (arSites ι)}
variable (h : ∀ X p i, Bijective ((A.map (SFT.toBase X)).dataMap p i))

def fiberInv (z : Point ι X) (p : BasePt ι) (e : (arSites ι).map X.toBase z = p) (i : ℤ) :
    (A.obj X).godData i z ≃+ (A.obj (SFT.base (Sp k))).godData i p :=
  e ▸ (AddEquiv.ofBijective _ (h X z i)).symm

def extract (i : ℤ) (X : SchFT k) :
    (A.obj X).Rsections.E i →+
      ∀ p : BasePt ι, (arPt p).on X → (A.obj (SFT.base (Sp k))).godData i p :=
  AddMonoidHom.pi fun p => AddMonoidHom.pi fun x =>
    (fiberInv h _ p (lift_base p x) i).toAddMonoidHom.comp
      ((A.obj X).dataGlobal (lift p x) i)

lemma extract_bijective (i : ℤ) (X : SchFT k) : Bijective (extract h i X) := by
  let l := Equiv.ofBijective _ (lift_bijective ι X)
  let E := Equiv.piCongrLeft' (fun z => (A.obj X).godData i z) l.symm
  have b := E.bijective.comp ((A.obj X).dataGlobal_bijective i)
  constructor
  · exact fun _ _ e => b.injective (funext fun ⟨p,x⟩ =>
      (fiberInv h _ p (lift_base p x) i).injective (congrFun (congrFun e p) x))
  · intro s
    obtain ⟨t,ht⟩ := b.surjective fun ⟨p,x⟩ =>
      (fiberInv h _ p (lift_base p x) i).symm (s p x)
    exact ⟨t, funext fun p => funext fun x =>
      (fiberInv h _ p (lift_base p x) i).eq_symm_apply.mp (congrFun ht ⟨p,x⟩)⟩

lemma fiberInv_base (z : Point ι X) (p : BasePt ι) (e : (arSites ι).map X.toBase z = p)
    (i : ℤ) (s : (A.obj (SFT.base (Sp k))).Rsections.E i) :
    fiberInv h z p e i ((A.obj X).dataGlobal z i ((A.map X.toBase).rg.f i s)) =
      (A.obj (SFT.base (Sp k))).dataGlobal p i s := by
  subst p
  rw [CxSh.Arrow.dataGlobal_rg]
  exact (AddEquiv.ofBijective _ (h X z i)).symm_apply_apply _

lemma extract_nat (i : ℤ) (f : X ⟶ Y) (t : (A.obj Y).Rsections.E i)
    (p : BasePt ι) (x : (arPt p).on X) :
    extract h i X ((A.map f).rg.f i t) p x = extract h i Y t p (f.pt x) := by
  obtain ⟨s,hs⟩ := (A.obj (SFT.base (Sp k))).dataGlobal_surjective p i
    (extract h i Y t p (f.pt x))
  have he : (A.obj Y).dataGlobal ((A.map f).base (lift p x)) i t =
      (A.obj Y).dataGlobal ((A.map f).base (lift p x)) i ((A.map Y.toBase).rg.f i s) := by
    rw [Coeffs.map_base, lift_map]
    apply (fiberInv h _ p (lift_base p (f.pt x)) i).injective
    exact ((fiberInv_base h _ p _ i s).trans hs).symm
  change fiberInv h _ p _ i ((A.obj X).dataGlobal _ _ _) = _
  rw [CxSh.Arrow.dataGlobal_rg, he, ← CxSh.Arrow.dataGlobal_rg]
  rw [← AddMonoidHom.comp_apply _ _ s, ← Cx.Hom.comp_f, ← CxSh.Arrow.rg_comp, ← Coeffs.map_comp,
    SFT.hom_base (f ≫ _), fiberInv_base, hs]

lemma skyscraper_of_bijective
    (A : Coeffs.{1,0} (arSites ι))
    (h : ∀ X p i, Bijective ((A.map (SFT.toBase X)).dataMap p i)) :
    ArPair.Skyscraper A.Rsections :=
  fun i => ⟨BasePt ι, arPt, _, fun X => AddEquiv.ofBijective _ (extract_bijective h i X),
    fun _ _ f => extract_nat h i f⟩

lemma skyscraper_of_bijective₁
    (A : Coeffs.{1,1} (arSites ι))
    (h : ∀ X p i, Bijective ((A.map (SFT.toBase X)).dataMap p i)) :
    ArPair.Skyscraper A.Rsections :=
  fun i => ⟨BasePt ι, arPt, _, fun X => AddEquiv.ofBijective _ (extract_bijective h i X),
    fun _ _ f => extract_nat h i f⟩

end arSites
end OAI.NumberTheory.Transcendence.Deep
/-! Skyscrapers satisfy MV. -/
namespace OAI.NumberTheory.Transcendence.Deep
open CategoryTheory Opposite AlgebraicGeometry

variable {k : Type} [Field k]

-- As Deligne.excises_val; we don't require a density/refinement hypothesis.
lemma ArPt.excises (p : ArPt k)
    {X Y Z W : SchFT k} {a : W ⟶ Z} {b : W ⟶ Y} {i : Z ⟶ X} {f : Y ⟶ X}
    (e : IsMVExcision i.hom f.hom)
    (h : IsPullback a.hom b.hom i.hom f.hom) :
    Excises a.pt b.pt (i.pt : p.on Z → _) f.pt where
  comm w := Subtype.ext (h.pt_comm w.val)
  mono := by
    have := e.mono
    exact fun _ _ q => Subtype.ext (i.hom.pt_injective (congrArg Subtype.val q))
  mono' := by
    have := e.mono
    have := h.mono_snd_of_mono
    exact fun _ _ q => Subtype.ext (b.hom.pt_injective (congrArg Subtype.val q))
  pull z y q := by
    have q' := congrArg Subtype.val q
    exact ⟨⟨h.ptLift z.val y.val q', by erw [← a.pt_over,h.ptLift_fst,z.property]⟩,
      Subtype.ext (h.ptLift_fst _ _ q'), Subtype.ext (h.ptLift_snd _ _ q')⟩
  lifts x := SFT.existsUnique_pt_of_val e x


lemma ArPair.Skyscraper.mv {A : (SchFT k)ᵒᵖ ⥤ Cx} (ha : ArPair.Skyscraper A) :
    Deligne.MV A where
  empty {X} he n := by
    obtain ⟨I,w,G,v,-⟩ := ha n
    have : Subsingleton ((A.obj (op X)).E n) :=
      ⟨fun _ _ => (v X).injective (funext fun _ => funext fun x => isEmptyElim x.val.support)⟩
    infer_instance
  square {X Y Z W i f a b} e h := by
    apply Cx.IsCart.of_shortExact
    refine { inj := ?_, exact := ?_, surj := ?_ }
    · intro n u u' eq
      obtain ⟨I,w,G,v,nat⟩ := ha n
      refine (v X).injective (funext fun j => funext fun x => ?_)
      rcases ((w j).excises e h).cover x with ⟨z,rfl⟩|⟨y,rfl⟩
      · rw [←nat, ←nat]
        exact congrArg (fun p => v Z (Cx.prod.fst p) j z) eq
      · rw [←nat, ←nat]
        exact congrArg (fun p => v Y (Cx.prod.snd p) j y) eq
    · intro n p
      rw [Cx.MV.diff_f, sub_eq_zero]
      constructor
      · intro eq
        obtain ⟨I,w,G,v,nat⟩ := ha n
        choose s hs hs' using fun j => ((w j).excises e h).glue
          (v Z (Cx.prod.fst p) j) (v Y (Cx.prod.snd p) j) (fun t => by rw [←nat, ←nat, eq])
        obtain ⟨q,hq⟩ := (v X).surjective s
        refine ⟨q, Cx.prod.ext ?_ ?_⟩
        · exact (v Z).injective <| funext fun j => funext fun z =>
            (nat i q _ _).trans ((congrFun (congrFun hq j) _).trans (hs j z))
        · exact (v Y).injective <| funext fun j => funext fun y =>
            (nat f q _ _).trans ((congrFun (congrFun hq j) _).trans (hs' j y))
      · rintro ⟨q,rfl⟩
        exact congrArg (fun u => u.f n q) (Deligne.square_comm A h)
    · intro n t
      obtain ⟨I,w,G,v,nat⟩ := ha n
      obtain ⟨p,hp⟩ := (v Y).surjective fun j => Function.extend b.pt (v W (-t) j) (fun _ => 0)
      have hb : (A.map b.op).f n p = -t := (v W).injective <| funext fun j => funext fun u =>
        (nat b p _ _).trans <| (congrFun (congrFun hp j) _).trans
          (((w j).excises e h).mono'.extend_apply _ _ u)
      exact ⟨Cx.prod.mk 0 p, by simp [hb]⟩

end OAI.NumberTheory.Transcendence.Deep
