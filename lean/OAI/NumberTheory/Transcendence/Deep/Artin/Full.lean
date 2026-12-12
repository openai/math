module

import OAI.NumberTheory.Transcendence.Geo.Deligne.MV
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
public import OAI.NumberTheory.Transcendence.Deep.Artin.Proper
public import OAI.NumberTheory.Transcendence.Deep.Artin.EB
public import OAI.NumberTheory.Transcendence.Deep.PBC.ExcSpec
public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.SmoothSpec
public import OAI.NumberTheory.Transcendence.Geo.Betti.AnRegular
public import OAI.NumberTheory.Transcendence.Geo.Betti.Excision
import OAI.NumberTheory.Transcendence.Geo.Betti.Comparison
import OAI.NumberTheory.Transcendence.Geo.An.Affine

/-!
# The general Artin comparison

Here we use geometric dévissage to deduce Artin's theorem from the proper
case, homotopy invariance and excision.

* Formal step: for any natural transformation of two contravariant
  functors from separated finite type schemes over a characteristic zero
  field to cochain complexes, if the functors enjoy homotopy invariance
  and proper/Nisnevich excision, the transformation is a quasi-isomorphism
  as soon as it is so on smooth projective varieties.
* We apply this over an algebraically closed subfield of ℂ, for étale
  and Betti (Godement) cohomology with finite cyclic coefficients.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence

open Opposite

variable {k : Type} [Field k]

namespace SchFTInduction

structure Theory (F : (SchFT k)ᵒᵖ ⥤ Cx) : Prop where
  excision {X Z Y W : SchFT k} (i : Z ⟶ X) (f : Y ⟶ X) (g : W ⟶ Z) (j : W ⟶ Y) :
    IsExcision i.hom f.hom → IsPullback g.hom j.hom i.hom f.hom →
      Cx.IsCart (F.map i.op) (F.map f.op) (F.map g.op) (F.map j.op)
  homotopy {X Y : SchFT k} (f : X ⟶ Y) (e : X.X ≅ 𝔸(Unit; Y.X)) :
    e.hom ≫ 𝔸(Unit; Y.X) ↘ Y.X = f.hom → (F.map f.op).Qiso

private lemma isom {X Y : Cx} (f : X ⟶ Y) [IsIso f] : f.Qiso :=
  Cx.Hom.qiso_of_bijective f fun _ =>
    ⟨(Function.LeftInverse.injective (g := (inv f).f _)
      (fun _ => Cx.Hom.congr_f (IsIso.hom_inv_id f) _)),
     fun x => ⟨(inv f).f _ x, Cx.Hom.congr_f (IsIso.inv_hom_id f) x⟩⟩

variable {F : (SchFT k)ᵒᵖ ⥤ Cx} {G : (SchFT k)ᵒᵖ ⥤ Cx}

lemma acyclic [SchFTInduction] [CharZero k] (hf : Theory F)
    (hp : ∀ X : SchFT k, Smooth X.π → IsProjective X.π → (F.obj (op X)).Acyclic)
    (X : SchFT k) :
    (F.obj (op X)).Acyclic := by
  have hb := hp (SFT.base _) (inferInstanceAs (Smooth (𝟙 _)))
    (show IsProjective (𝟙 _) from IsProjective.of_isClosedImmersion _)
  refine Cx.Hom.Qiso.acyclic_iff (f := F.map X.toBase.op) ?_ |>.mp hb
  refine complete (fun _ _ f => (F.map f.op).Qiso) ?_ X.toBase
  exact {
    isom f _ := isom _
    excision i f g j h sq := (hf.excision i f g j h sq).horiz_iff
    homotopy := hf.homotopy
    twoThree := {
      comp_mem f g := by
        rw [op_comp, F.map_comp]
        exact fun h h' => h.comp h'
      of_postcomp f g := by
        rw [op_comp, F.map_comp]
        exact fun h => h.cancel_right
      of_precomp f g := by
        rw [op_comp, F.map_comp]
        exact fun h => h.cancel_left }
    projective := by
      intro X Y f h q s i
      have := hp Y s q i
      have := hp X inferInstance (IsProjective.of_isClosedImmersion _) i
      exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩ }

lemma qiso [SchFTInduction] [CharZero k] (a : Cx.NatX F G)
    (hf : Theory F) (hg : Theory G)
    (hp : ∀ X : SchFT k, Smooth X.π → IsProjective X.π → (a.app (op X)).Qiso) :
    a.Qiso := by
  have h : Theory a.fiberX := {
    excision i f g j e sq := Cx.IsCart.fibers (a.naturality _).symm
      (a.naturality _).symm (a.naturality _).symm (a.naturality _).symm
      (hf.excision i f g j e sq) (hg.excision i f g j e sq)
    homotopy f e w := Cx.fiber.qiso_map (a.naturality _).symm
      (hf.homotopy f e w) (hg.homotopy f e w) }
  exact fun X => Cx.fiber.acyclic_iff.mp
    (acyclic h (fun Y s q => Cx.fiber.acyclic_iff.mpr (hp Y s q)) X.unop)

lemma transfer (a : Cx.NatX F G) (ha : a.Qiso) : Theory F ↔ Theory G := by
  constructor
  · intro h
    constructor
    · intro X Z Y W i f g j e sq
      have w : g ≫ i = j ≫ f := SFT.Hom.ext sq.w
      refine (a.isCart_iff ?_ (ha _) (ha _) (ha _) (ha _)).mp (h.excision i f g j e sq)
      rw [← op_comp, ← op_comp, w]
    · intro X Y f e w
      exact (Cx.qiso_iff_square (a.naturality _) (ha _) (ha _)).mp (h.homotopy f e w)
  · intro h
    constructor
    · intro X Z Y W i f g j e sq
      have w : g ≫ i = j ≫ f := SFT.Hom.ext sq.w
      refine (a.isCart_iff ?_ (ha _) (ha _) (ha _) (ha _)).mpr (h.excision i f g j e sq)
      rw [← op_comp, ← op_comp, w]
    · intro X Y f e w
      exact (Cx.qiso_iff_square (a.naturality _) (ha _) (ha _)).mpr (h.homotopy f e w)

lemma et [EtHomotopy] [EtExcision.{0}] [IsAlgClosed k]
    (n : ℕ) (hn : (n : k) ≠ 0) :
    Theory (Et.via (SFT.forget (Sp k)) (ZMod n)) where
  excision _ _ _ _ e sq := by
    have : NeZero n := ⟨fun h => hn (by rw [h, Nat.cast_zero])⟩
    exact EtExcision.isCart sq e isAddTorsion_of_finite
  homotopy {X Y} f e w := by
    change (Et.pull _ f.hom).Qiso
    rw [← w, Et.pull_comp]
    exact Cx.Hom.Qiso.comp (isom ((Et.cochains (ZMod n)).mapIso e.op |>.hom))
      (EtHomotopy.qiso Y.π hn)

/-- A trivial vector space projection on absolute points
remains a homotopy equivalence on fibers. -/
lemma betti_trivial (s : (Sp k).pt ℂ) {X Y : SchFT k} (f : X ⟶ Y)
    {V : Type} [TopologicalSpace V] [ContractibleSpace V]
    (e : X.X.pt ℂ ≃ₜ (Y.X.pt ℂ × V))
    (he : ∀ x, (e x).1 = f.hom.pt x)
    (A : Type) [AddCommGroup A] :
    (Betti.pull A (f.an s)).Qiso := by
  let d : X.pt s ≃ₜ (Y.pt s × V) :=
    (((Homeomorph.subtype (q := fun z => z ∈ {y | Y.π.pt y = s} ×ˢ Set.univ)
        e (fun x => by
          simp only [Set.mem_prod, Set.mem_ofPred_eq, he, ← Scheme.pt.pt_comp,
            f.over, Set.mem_univ, and_true])).trans
      (Homeomorph.Set.prod _ _)).trans
    (Homeomorph.prodCongr (Homeomorph.refl _) (Homeomorph.Set.univ _)))

  let p := d.toHomotopyEquiv.trans <|
    ((ContinuousMap.HomotopyEquiv.refl _).prodCongr
      (ContractibleSpace.hequiv_unit V).some).trans
      (Homeomorph.prodUnique _ _).toHomotopyEquiv
  have w : p.toFun = f.an s := ContinuousMap.ext fun x => Subtype.ext (he x.val)
  rw [← w]
  exact Betti.pull_qiso_equiv p

lemma betti [BettiExcision] (s : (Sp k).pt ℂ) (A : Type) [AddCommGroup A] :
    Theory ((SFT.anFunctor s).op ⋙ Betti.cochains A) where
  excision := BettiExcision.excision s A
  homotopy {X Y} f e w := by
    let d : X.X.pt ℂ ≃ₜ 𝔸(Unit; Y.X).pt ℂ := {
      toFun := e.hom.pt, invFun := e.inv.pt
      continuous_toFun := e.hom.continuous_pt
      continuous_invFun := e.inv.continuous_pt
      left_inv _ := by rw [← Scheme.pt.pt_comp, e.hom_inv_id, Scheme.pt.pt_id]
      right_inv _ := by rw [← Scheme.pt.pt_comp, e.inv_hom_id, Scheme.pt.pt_id] }
    refine betti_trivial s f (d.trans (AffineSpace.ptHomeomorph _ _)) ?_ A
    intro x
    rw [← w, Scheme.pt.pt_comp]
    rfl

lemma sheaf [BettiExcision] [Betti.AnRegular] (s : (Sp k).pt ℂ)
    (A : Type) [AddCommGroup A] :
    Theory ((SFT.anFunctor s).op ⋙ Betti.sheafTheory A) :=
  (transfer ((Betti.constToMiddle A).whisker (SFT.anFunctor s).op)
    (fun X => (X.unop.bettiRegular s).qiso_constToMiddle)).mpr
    ((transfer ((Betti.toMiddle A).whisker (SFT.anFunctor s).op)
      (fun X => (X.unop.bettiRegular s).qiso_toMiddle)).mp (betti s A))

end SchFTInduction

lemma Arch.relCompare_proper [ArtinProper.{0}] [EtaleAnFacts]
    {S X : Scheme.{0}} (π : X ⟶ S) [IsProper π]
    (s : S.pt ℂ) (hs : IsStrictCenter s.support)
    (n : ℕ) [NeZero n] :
    (relCompare π s (ZMod n)).Qiso := by
  rw [relCompare_eq]
  have hk : (Et.coeff (ZMod n) X).KilledBy n := .of_scalar
  exact (ArtinProper.compare π s hs ⟨0, Et.coeff_isGE _ _⟩
      (hk.isTorsion (NeZero.pos n))).arrow
    (CxSh.Arrow.const _ (.id _)) rfl (fun _ _ => Function.bijective_id)

theorem ArtinComparison.assemblyStep [SchFTInduction]
    [EtHomotopy] [EtExcision.{0}] [Betti.AnRegular] [BettiExcision]
    [EtaleAnFacts] [ArtinProper.{0}] :
    ArtinComparison := by
  constructor
  intro k _ _ X s n _
  have : CharZero k := s.toRingHom.charZero
  have hn : (n : k) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine SchFTInduction.qiso (Arch.cmp s (ZMod n)) (SchFTInduction.et n hn)
    (SchFTInduction.sheaf s (ZMod n)) ?_ (op X)
  intro Y _ _
  have := IsProjective.isProper Y.π
  exact Arch.relCompare_proper Y.π s (isStrictCenter_field _) n

end OAI.NumberTheory.Transcendence
