module

public import OAI.NumberTheory.Transcendence.MixedTate.Nori.JacTransport
public import OAI.NumberTheory.Transcendence.Geo.Along.An
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! # Families of based maps -/

@[expose] public section
noncomputable section
open AlgebraicGeometry CategoryTheory
open scoped unitInterval

namespace OAI.NumberTheory.Transcendence.MixedTate.Based
open Betti
variable {S : Scheme.{0}} {D X : SchFT qbar} {Y : SFT S}
  {d : D ⟶ X} {p : SFT.base S ⟶ Y} {s : S.pt ℂ}
  {b : S ⟶ Sp qbar} (m : X.baseChange b ⟶ Y)
  (w : d.baseChange b ≫ m = (D.baseChange b).toBase ≫ p)

def family (w : d.baseChange b ≫ m = (D.baseChange b).toBase ≫ p) (hs : b.pt s = qfiber) :
    Based d p s where
  map := (m.an s).comp
    ⟨((X.cart b).ptHomeo hs).symm, ((X.cart b).ptHomeo hs).symm.continuous⟩
  based x := by
    obtain ⟨z,rfl⟩ := ((D.cart b).ptHomeo hs).surjective x
    have : (X.cart b).ptHomeo hs ((d.baseChange b).pt z) =
        d.pt ((D.cart b).ptHomeo hs z) :=
      by
        have h := congrArg Subtype.val ((SFT.comm_baseChange d b).pt z)
        exact Subtype.ext h
    change m.pt (((X.cart b).ptHomeo hs).symm _) = _
    rw [← this, Homeomorph.symm_apply_apply]
    change (d.baseChange b ≫ m).pt z = _
    rw [w]
    exact congrArg p.pt (SFT.basePt_unique ((D.baseChange b).toBase.pt z))

lemma map_family (hs : b.pt s = qfiber) (x : (X.baseChange b).pt s) :
    (family m w hs).map ((X.cart b).ptHomeo hs x) = m.pt x :=
  congrArg m.pt (((X.cart b).ptHomeo hs).symm_apply_apply _)


lemma family_constant [StiffGeometry] (s : C(I,S.pt ℂ))
    (hs : ∀ t, b.pt (s t) = qfiber)
    (h : ((SFT.anOver S).obj Y).Rigid s) (t t' : I) :
    (family m w (hs t)).inv = (family m w (hs t')).inv := by
  apply inv_constant s h (fun t => family m w (hs t)) _ t t'
  let e (t : I) := (X.cart b).ptHomeo (hs t)
  let g (z : I × X.pt qfiber) := ((e z.1).symm z.2).val
  suffices Continuous g from m.hom.continuous_pt.comp this
  apply (X.cart b).pb.isEmbedding_pt.continuous_iff.mpr
  refine ((continuous_subtype_val.comp continuous_snd).prodMk
    (s.continuous.comp continuous_fst)).congr ?_
  intro z
  exact Prod.ext (congrArg Subtype.val ((e z.1).apply_symm_apply z.2).symm)
    (((e z.1).symm z.2).property.symm)


lemma inv_eq_family {T : Scheme.{0}} {u : T ⟶ S} {A Z : SFT T}
    {t : T.pt ℂ} (hs : b.pt (u.pt t) = qfiber)
    (xc : SFT.Cart u A (X.baseChange b)) (yc : SFT.Cart u Z Y)
    {n : A ⟶ Z} {q : SFT.base T ⟶ Z}
    (hn : xc.Comm yc n m) (hq : (SFT.Cart.base u).Comm yc q p)
    (f : Based d q t)
    (hf : ∀ x, f.map ((X.cart b).ptHomeo hs (xc.pt x)) = n.pt x) :
    f.inv = (family m w hs).inv := by
  apply inv_eq _ _ (yc.ptHomeo rfl)
  · change yc.pt _ = _
    rw [hq.pt]
    exact congrArg p.pt (SFT.basePt_unique ((SFT.Cart.base u).pt (SFT.basePt t)))
  · intro x
    obtain ⟨x,rfl⟩ := ((X.cart b).ptHomeo hs).surjective x
    obtain ⟨x,rfl⟩ := xc.pt_bijective.2 x
    rw [hf, map_family]
    exact hn.pt x

private lemma q_cart (A : SchFT qbar) (t : Sp qbar ⟶ S) (ht : t ≫ b = 𝟙 _) :
    ∃ c : SFT.Cart t A (A.baseChange b), c.hom ≫ (A.cart b).hom = 𝟙 _ := by
  have w : (𝟙 _) ≫ A.π = (A.π ≫ t) ≫ b := by simp [ht]
  refine ⟨⟨(A.cart b).pb.lift _ _ w, IsPullback.of_right ?_ ((A.cart b).pb.lift_snd ..)
    (A.cart b).pb⟩,(A.cart b).pb.lift_fst ..⟩
  rw [IsPullback.lift_fst, ht]
  exact .id_horiz _


lemma family_rational (t : Sp qbar ⟶ S) (ht : t ≫ b = 𝟙 _)
    (hs : b.pt (t.pt qfiber) = qfiber) :
    ∃ (q : SFT.base (Sp qbar) ⟶ Y.baseChange t) (n : X ⟶ Y.baseChange t)
      (e : d ≫ n = D.toBase ≫ q),
      (ofMor d q n e).inv = (family m w hs).inv := by
  obtain ⟨xc,hx⟩ := q_cart X t ht
  obtain ⟨dc,hd⟩ := q_cart D t ht
  have hx' : dc.Comm xc d (d.baseChange b) := by
    unfold SFT.Cart.Comm
    apply (X.cart b).pb.hom_ext
    · rw [Category.assoc, hx, Category.assoc, SFT.baseChange_cart, ← Category.assoc, hd]
      simp
    · simp
  have hn := xc.comm_liftMap (Y.cart t) m
  have hq := (SFT.Cart.base t).comm_liftMap (Y.cart t) p
  have e := (hx'.comp hn)
  rw [w] at e
  have hw := e.unique (dc.comm_toBase.comp hq)
  refine ⟨_,_,hw,inv_eq_family m w hs xc _ hn hq _ ?_⟩
  intro x
  have : (X.cart b).ptHomeo hs (xc.pt x) = x := by
    refine Subtype.ext ?_
    change (xc.hom ≫ (X.cart b).hom).pt x.val = x.val
    rw [hx]
    rfl
  rw [this]; rfl

end OAI.NumberTheory.Transcendence.MixedTate.Based
