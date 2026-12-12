module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.Motive
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Cart

public import OAI.NumberTheory.Transcendence.Modularity.EC.Infinitesimal
public import OAI.NumberTheory.Transcendence.Modularity.EC.Iso
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Lie

/-!
Bridge to `AGp` and abelian varieties.
-/

@[expose] public section
noncomputable section

open AlgebraicGeometry CategoryTheory

namespace OAI.NumberTheory.Transcendence.Modularity.EC

variable {R S T : Type} [CommRing R] [CommRing S] [CommRing T] (E : EC R)



structure Pack (E : EC R) (S : Type) [CommRing S] where
  grp (s : (Sp R).pt S) : AddCommGroup (E.scheme.pt s)
  sp (i : R →+* S) : grp (Sp.pt i) = (E.points i).addCommGroup

lemma packExists (E : EC R) (S : Type) [CommRing S] : Nonempty (Pack E S) := ⟨{
  grp := Equiv.piCongrLeft (fun t => AddCommGroup (E.scheme.pt t)) Sp.ptEquiv.symm
    (fun i => (E.points i).addCommGroup)
  sp i := Equiv.piCongrLeft_apply_apply (fun t => AddCommGroup (E.scheme.pt t)) Sp.ptEquiv.symm
    (fun i => (E.points i).addCommGroup) i
}⟩

def pack (E : EC R) (S : Type) [CommRing S] := Classical.choice (packExists E S)

@[implicit_reducible] def grp := (pack E S).grp

lemma grp_sp (i : R →+* S) :
    E.grp (Sp.pt i) = (E.points i).addCommGroup :=
  (pack E S).sp i

lemma grp_add (i : R →+* S) (x y : E.scheme.pt (Sp.pt i)) :
    let := grp E (Sp.pt i)
    E.points i (x+y) = E.points i x + E.points i y := by
  rw [grp_sp]
  let := (E.points i).addCommGroup
  exact (E.points i).addEquiv.map_add x y

@[implicit_reducible]
def agp : AGp (Sp R) where
  alg := E.scheme
  grp := grp E
  naturality := by
    intro S T _ _ s t j h
    obtain ⟨i,rfl⟩ : ∃ i, Sp.pt i = s := Sp.ptEquiv.symm.surjective s
    obtain rfl : Sp.pt (j.comp i) = t := (Sp.pt_map ..).symm.trans h
    intro x y
    let := grp E (Sp.pt i)
    let := grp E (Sp.pt (j.comp i))
    apply (E.points (j.comp i)).injective
    change E.points _ ((x+y).bmap j) = E.points _ (x.bmap j + y.bmap j)
    rw [grp_add,points_bmap,points_bmap,points_bmap,grp_add,Pt.map_add]
    rfl

lemma agp_alg : E.agp.alg = E.scheme := rfl

def agpPoints (i : R →+* S) : E.agp.pt (Sp.pt i) ≃+ (E.map i).Pt where
  toEquiv := E.points i
  map_add' := grp_add E i


lemma agpPoints_apply (i : R →+* S) (x) :
    E.agpPoints i x = E.points i (E.agp.rawEquiv _ x) := rfl

lemma agpPoints_symm_val (i : R →+* S) (P) :
    ((E.agpPoints i).symm P).val = E.lift i P := rfl

lemma agpPoints_map (i : R →+* S) (j : S →+* T) (x) :
    E.agpPoints (j.comp i) (E.agp.map j (Sp.pt_map ..) x) =
      (E.agpPoints i x).map j :=
  E.points_bmap i (E.agp.rawEquiv _ x) j

lemma agp_map_symm (i : R →+* S) (j : S →+* T) (P) :
    E.agp.map j (Sp.pt_map ..) ((E.agpPoints i).symm P) =
      (E.agpPoints (j.comp i)).symm (P.map j) := by
  apply (E.agpPoints _).injective
  erw [agpPoints_map, AddEquiv.apply_symm_apply]
  exact ((E.agpPoints (j.comp i)).apply_symm_apply _).symm

lemma av : E.agp.AbVar where
  smooth := inferInstanceAs (Smooth E.scheme.π)
  geo := inferInstanceAs (GeometricallyConnected E.scheme.π)
  projective := inferInstanceAs (IsProjective E.scheme.π)

instance : Smooth E.agp.alg.π := E.av.smooth
instance : IsProjective E.agp.alg.π := E.av.projective
instance : GeometricallyConnected E.agp.alg.π := E.av.geo

lemma dim_agp {k : Type} [Field k] (E : EC k) : E.agp.dim = 1 := by
  unfold AGp.dim AGp.ratLie
  rw [(AGp.Lie.tanEquiv ..).finrank_eq,(E.agp.alg.π.smoothAt _).finrank_tangent]
  exact E.rdim _


variable {E} {F : EC R}

lemma agpPoints_act (f : E.scheme ⟶ F.scheme) (i : R →+* S) (x) :
    F.agpPoints i (AGp.act E.agp F.agp f _ x) =
      mapOn f i (E.agpPoints i x) := by
  rw [agpPoints_apply,mapOn,agpPoints_apply,Equiv.symm_apply_apply]
  rfl

namespace Hom

variable (f g : E.Hom F)

lemma additive : AGp.IsAdditive E.agp F.agp f.mor := by
  intro A _ s
  obtain ⟨i,rfl⟩ : ∃ i, Sp.pt i = s := Sp.ptEquiv.symm.surjective s
  intro x y
  apply (F.agpPoints i).injective
  rw [_root_.map_add,agpPoints_act,agpPoints_act,agpPoints_act,_root_.map_add, f.respect]

def agp : E.agp ⟶ F.agp :=
  AGp.ofAlg _ _ f.mor f.additive

lemma agp_alg : f.agp.alg = f.mor :=
  AGp.ofAlg_alg _ _

lemma agpPoints_pt (i : R →+* S) (x) :
    F.agpPoints i (f.agp.pt _ x) = f.act i (E.agpPoints i x) :=
  agpPoints_act f.mor ..

lemma agp_pt (i : R →+* S) (P) :
    f.agp.pt _ ((E.agpPoints i).symm P) = (F.agpPoints i).symm (f.act i P) := by
  apply (F.agpPoints _).injective
  simp [agpPoints_pt]

lemma agp_injective : Function.Injective (agp : E.Hom F → _) := fun _ _ h =>
  mor_injective (by rw [← agp_alg, ← agp_alg,h])

lemma agp_surjective : Function.Surjective (agp : E.Hom F → _) := by
  intro g
  refine ⟨⟨g.alg,?_⟩, AGp.alg_injective (by rw [agp_alg])⟩
  intro A _ i P Q
  obtain ⟨x,rfl⟩ := (E.agpPoints i).surjective P
  obtain ⟨y,rfl⟩ := (E.agpPoints i).surjective Q
  rw [← _root_.map_add, ← agpPoints_act, ← agpPoints_act, ← agpPoints_act,
    AGp.alg_isAdditive, _root_.map_add]

lemma agp_one : (1 : E.End).agp = 𝟙 _ :=
  AGp.alg_injective (by rw [agp_alg,AGp.id_alg,one_mor]; rfl)

lemma agp_comp {G : EC R} (g : F.Hom G) (f : E.Hom F) :
    (g.comp f).agp = f.agp ≫ g.agp :=
  AGp.alg_injective (by rw [agp_alg,AGp.comp_alg,agp_alg,agp_alg,comp_mor])

lemma agp_add : (f + g).agp = f.agp + g.agp := by
  apply AGp.Hom.ext
  intro S _ s
  obtain ⟨i,rfl⟩ : ∃ i, Sp.pt i = s := Sp.ptEquiv.symm.surjective s
  intro x
  apply (F.agpPoints i).injective
  simp [agpPoints_pt]


def agpEquiv : E.Hom F ≃+ (E.agp ⟶ F.agp) where
  __ := Equiv.ofBijective agp ⟨agp_injective,agp_surjective⟩
  map_add' := agp_add

lemma agpEquiv_apply : agpEquiv f = f.agp := rfl

lemma agp_zero : (0 : E.Hom F).agp = 0 := _root_.map_zero agpEquiv

lemma agp_neg : (-f).agp = -f.agp := _root_.map_neg agpEquiv f

lemma agp_mul (f g : E.End) : (f*g).agp = f.agp * g.agp :=
  agp_comp ..

def agpRingEquiv (E : EC R) : E.End ≃+* E.agp.End where
  __ := agpEquiv
  map_mul' := agp_mul

lemma agpRingEquiv_apply (f : E.End) : agpRingEquiv E f = f.agp := rfl

end Hom

def Iso.agp (σ : E.Iso F) : E.agp ≅ F.agp where
  hom := σ.hom.agp
  inv := σ.symm.hom.agp
  hom_inv_id := by rw [← Hom.agp_comp, σ.symm_comp, Hom.agp_one]
  inv_hom_id := by rw [← Hom.agp_comp, σ.comp_symm, Hom.agp_one]

lemma Iso.agp_hom (σ : E.Iso F) : σ.agp.hom = σ.hom.agp := rfl

lemma negIso_agp_hom (E : EC R) : E.negIso.agp.hom = -𝟙 _ := by
  rw [Iso.agp_hom,negIso_hom,Hom.agp_neg,Hom.agp_one]

lemma Iso.trans_agp {G : EC R} (σ : E.Iso F) (τ : F.Iso G) :
    (σ.trans τ).agp = σ.agp ≪≫ τ.agp :=
  CategoryTheory.Iso.ext (by rw [agp_hom,trans_hom,Hom.agp_comp]; rfl)

variable (E) (i : R →+* S)


def cartAlg : SFT.Cart (Sp.map i) (E.map i).scheme E.scheme :=
  ⟨E.bc i,E.pullback i⟩

lemma cartRaw_symm (j : S →+* T) (P) :
    AGp.cartRaw (E.map i).agp E.agp (E.cartAlg i) (t := Sp.pt (j.comp i)) (by simp)
      (((E.map i).agpPoints j).symm P) =
        (E.agpPoints (j.comp i)).symm P :=
  AGp.pt.ext ((AGp.cartRaw_val ..).trans (bc_lift E i j P))

def cart : AGp.Cart (Sp.map i) (E.map i).agp E.agp where
  alg := E.cartAlg i
  additive := by
    intro T _ s t e
    obtain ⟨j,rfl⟩ : ∃ j, Sp.pt j = s := Sp.ptEquiv.symm.surjective s
    obtain rfl : Sp.pt (j.comp i) = t := by simpa using e
    intro x y
    obtain ⟨P,rfl⟩ := ((E.map i).agpPoints j).symm.surjective x
    obtain ⟨Q,rfl⟩ := ((E.map i).agpPoints j).symm.surjective y
    rw [← map_add,cartRaw_symm,cartRaw_symm,cartRaw_symm]
    exact map_add (E.agpPoints _).symm ..

lemma cart_pt (j : S →+* T) (P) :
    (E.cart i).pt (by simp) (((E.map i).agpPoints j).symm P) =
      (E.agpPoints (j.comp i)).symm P :=
  cartRaw_symm ..

variable {E}

lemma Hom.agp_comm (f : E.Hom F) :
    (E.cart i).Comm (F.cart i) (f.map i).agp f.agp := by
  unfold AGp.Cart.Comm
  rw [Hom.agp_alg,Hom.agp_alg]

  exact (f.bc_mor i).symm

lemma Iso.agp_comm (σ : E.Iso F) :
    (E.cart i).Comm (F.cart i) (σ.map i).agp.hom σ.agp.hom := by
  rw [agp_hom,agp_hom,map_hom]
  exact Hom.agp_comm ..

variable {E' F' : EC S}

def cartTo (E : EC R) (i : R →+* S) {E'} (h : E.map i = E') :
    AGp.Cart (Sp.map i) E'.agp E.agp :=
  h ▸ E.cart i

lemma Hom.agp_comm_to (f : E.Hom F) (hE : E.map i = E') (hF : F.map i = F') :
    (E.cartTo i hE).Comm (F.cartTo i hF) (f.mapTo i hE hF).agp f.agp := by
  subst E' F'
  exact Hom.agp_comm ..

lemma Iso.agp_comm_to (σ : E.Iso F) (hE : E.map i = E') (hF : F.map i = F') :
    (E.cartTo i hE).Comm (F.cartTo i hF) (σ.mapTo i hE hF).agp.hom σ.agp.hom := by
  subst E' F'
  exact Iso.agp_comm ..


variable (E)

lemma bc_comp (j : S →+* T) :
    E.bc (j.comp i) = (E.map i).bc j ≫ E.bc i := by
  apply Scheme.Hom.ext_pt
  intro U _ x
  obtain ⟨k,P,rfl⟩ := ((E.map i).map j).exists_lift x
  erw [Scheme.pt.pt_comp]
  exact (bc_lift E (j.comp i) k P).trans <|
    ((bc_lift E i (k.comp j) P).symm.trans <|
      congrArg (E.bc i).pt (bc_lift (E.map i) j k P).symm)

lemma bc_id : E.bc (RingHom.id _) = 𝟙 _ := by
  apply Scheme.Hom.ext_pt
  intro S _ x
  obtain ⟨k,P,rfl⟩ := (E.map (RingHom.id _)).exists_lift x
  erw [Scheme.pt.pt_id,bc_lift]
  rfl


lemma cart_id :
    E.cart (RingHom.id _) = (AGp.Cart.id E.agp).cast (Sp.map_id.symm) :=
  AGp.Cart.ext (SFT.Cart.ext E.bc_id)

lemma cart_comp (j : S →+* T) :
    E.cart (j.comp i) =
      (((E.map i).cart j).comp (E.cart i)).cast ((Sp.map_comp j i).symm) :=
  AGp.Cart.ext (SFT.Cart.ext (E.bc_comp i j))

lemma cartTo_id :
    E.cartTo (RingHom.id _) rfl = (AGp.Cart.id E.agp).cast (Sp.map_id.symm) :=
  E.cart_id

lemma cartTo_comp (j : S →+* T) {E''} (hi : E.map i = E') (hj : E'.map j = E'') :
    E.cartTo (j.comp i) (by rw [← hj,← hi]; rfl) =
      ((E'.cartTo j hj).comp (E.cartTo i hi)).cast ((Sp.map_comp j i).symm) := by
  subst E' E''
  exact E.cart_comp i j

lemma cartTo_congr {i i' : R →+* S} (hi : E.map i = E') (he : i = i') :
    E.cartTo i hi =
      (E.cartTo i' (he ▸ hi)).cast (congrArg _ he.symm) := by
  subst i'; rfl

end OAI.NumberTheory.Transcendence.Modularity.EC
