module

public import OAI.NumberTheory.Transcendence.Geo.Topos.AssocCx
public import OAI.NumberTheory.Transcendence.Geo.Cx.Sum

/-!
# Derived sums on a site

Direct sums of presheaves preserve stalkwise quasi-isomorphisms.
We include some mixed universe wrappers for `sumF`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence
namespace Cx.sumF

variable {C : Type*} [Category* C] {I : Type*}
  {P : I → C ⥤ Cx} {Q : I → C ⥤ Cx}
  {F : C ⥤ Cx}

def ιX (P : I → C ⥤ Cx) (i : I) : NatX (P i) (sumF P) where
  app c := sum.ι (fun j => (P j).obj c) i
  naturality g := sum.map_ι (fun j => (P j).map g)

def πX (P : I → C ⥤ Cx) (i : I) : NatX (sumF P) (P i) where
  app _ := sum.π _ _
  naturality _ := rfl

def mapX (f : ∀ i, NatX (P i) (Q i)) : NatX (sumF P) (sumF Q) where
  app c := sum.map fun i => (f i).app c
  naturality g := by
    simp only [sumF_map, ← sum.map_comp]
    congr 1
    funext i
    exact (f i).naturality g

def descX (f : ∀ i, NatX (P i) F) : NatX (sumF P) F where
  app c := sum.desc fun i => (f i).app c
  naturality g := by
    apply sum.hom_ext
    intro i
    simp only [sumF_map, Hom.comp_assoc,sum.desc_ι,sum.map_ι]
    rw [← Hom.comp_assoc,sum.desc_ι]
    exact (f i).naturality g

lemma mapX_ιX (f : ∀ i, NatX (P i) (Q i)) (i : I) :
    (mapX f).comp (ιX P i) = (ιX Q i).comp (f i) :=
  NatX.ext fun _ => sum.map_ι _

lemma descX_ιX (f : ∀ i, NatX (P i) F) (i : I) :
    (descX f).comp (ιX P i) = f i :=
  NatX.ext fun _ => sum.desc_ι _ _

lemma extX {a b : NatX (sumF P) F}
    (h : ∀ i, a.comp (ιX P i) = b.comp (ιX P i)) : a = b :=
  NatX.ext fun c => sum.hom_ext fun i => congrArg (fun u => NatX.app u c) (h i)

end Cx.sumF

namespace Site

open Cx

variable (S : Site) {I : Type*}
  (P : I → S.Objᵒᵖ ⥤ Cx)

def assocSum (p : S.pt) :
    (sum fun i => (S.assocCx (P i)).stalk p) ⟶ₖ (S.assocCx (sumF P)).stalk p :=
  sum.desc fun i => (S.assocMap _ (sumF.ιX P i)).app p

lemma assocSum_ι_f (p : S.pt) (i : I) (n : ℤ) (x) :
    (S.assocSum P p).f n ((sum.ι (fun i => (S.assocCx (P i)).stalk p) i).f n x) =
      ((S.assocMap _ (sumF.ιX P i)).app p).f n x :=
  sum.desc_ι_f _ _

lemma assocSum_germ (p : S.pt) {U} (x : S.ptOver U p) (n : ℤ) (t) :
    (S.assocSum P p).f n ((sum.map fun i => S.cxGerm (P i) x).f n t) =
      (S.cxGerm (sumF P) x).f n t := by
  induction t using sum.induction with
  | zero => simp
  | incl i s => rw [sum.map_ι_f,assocSum_ι_f]; rfl
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]

lemma π_assocSum (p : S.pt) (i : I) (n : ℤ) (t) :
    ((S.assocMap _ (sumF.πX P i)).app p).f n ((S.assocSum P p).f n t) =
      (sum.π (fun i => (S.assocCx (P i)).stalk p) i).f n t := by
  induction t using sum.induction with
  | zero => simp
  | incl j s =>
    obtain ⟨U,x,s,rfl⟩ := S.cxGerm_surj (P j) _ s
    rw [← sum.map_ι_f (fun i => S.cxGerm (P i) x),assocSum_germ]
    rfl
  | add _ _ h k => rw [map_add,map_add,map_add,h,k]

lemma assocSum_bijective (p : S.pt) (n : ℤ) :
    Function.Bijective ((S.assocSum P p).f n) := by
  constructor
  · intro a b h
    refine sum.ext fun i => ?_
    rw [← S.π_assocSum P, ← S.π_assocSum P,h]
  · intro s
    obtain ⟨U,x,t,rfl⟩ := S.cxGerm_surj (sumF P) n s
    exact ⟨_, S.assocSum_germ P p x n t⟩

lemma assocSum_qiso (p : S.pt) : (S.assocSum P p).Qiso :=
  Hom.qiso_of_bijective _ (S.assocSum_bijective P p)

variable {P} {Q : I → S.Objᵒᵖ ⥤ Cx}

lemma assocSum_naturality (f : ∀ i, NatX (P i) (Q i)) (p : S.pt) :
    ((S.assocMap _ (sumF.mapX f)).app p).comp (S.assocSum P p) =
      (S.assocSum Q p).comp (sum.map fun i => (S.assocMap _ (f i)).app p) := by
  refine sum.hom_ext fun i => ?_
  unfold assocSum
  rw [Hom.comp_assoc,sum.desc_ι,Hom.comp_assoc,sum.map_ι]
  conv_rhs => rw [← Hom.comp_assoc,sum.desc_ι]
  have h := congrArg (S.assocMap _) (sumF.mapX_ιX f i)
  rw [S.assocMap_comp,S.assocMap_comp] at h
  exact congrArg (fun v => CxSh.Hom.app v p) h

lemma qiso_assocSum_map {f : ∀ i, NatX (P i) (Q i)} (p : S.pt)
    (h : ∀ i, ((S.assocMap _ (f i)).app p).Qiso) :
    ((S.assocMap _ (sumF.mapX f)).app p).Qiso := by
  apply (S.assocSum_qiso P p).cancel_right
  rw [S.assocSum_naturality]
  exact (S.assocSum_qiso Q p).comp (sum.qiso_map _ h)

end Site
end OAI.NumberTheory.Transcendence
