module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.KLocal
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Root
public import OAI.NumberTheory.Transcendence.MixedTate.DA.Monoidal

/-! DA probes on rings satisfy homotopy invariance, hence are geometric. -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open DAgm

variable {k : Type} [Field k] (S : System k) (A : Cell (SmFT k))

namespace Cylinder
open MonoidalCategory Cell SmFT

lemma points (a b : k) :
    (Q k).map (singleMap (linePt a)) = (Q k).map (singleMap (linePt b)) := by
  have e : (Q k).map (singleMap (SmFT.pair (𝟙 _) (linePt a))) =
      (Q k).map (singleMap (SmFT.pair (𝟙 _) (linePt b))) := by
    rw [← cancel_mono ((Q k).map (singleMap (fst _ _)))]
    simp only [← Functor.map_comp, ← singleMap_comp, pair_fst]
  have := congrArg (· ≫ (Q k).map (singleMap (snd _ _))) e
  simpa only [← Functor.map_comp, ← singleMap_comp, pair_snd] using this

abbrev path (k : Type) [Field k] := Plus.left (line k)

def seat (a : k) (X : SmFT k) : X ⟶ (path k).obj X :=
  (λ_ X).inv ≫ prodMap (linePt a) (𝟙 _)

lemma seat_snd (a : k) (X) : seat a X ≫ snd _ _ = 𝟙 X := by
  rw [seat, Category.assoc, prodMap_snd, Category.comp_id]
  exact (λ_ X).inv_hom_id

def point (a : k) : A ⟶ A.map (path k) :=
  (λ_ A).inv ≫ singleMap (linePt a) ▷ A ≫ (tensorSingleLeft (prodFunctor k) _ A).hom

lemma Q_point (a b : k) : (Q k).map (point A a) = (Q k).map (point A b) := by
  have : (Q k).map (singleMap (linePt a) ▷ A) = (Q k).map (singleMap (linePt b) ▷ A) := by
    simpa only [whiskerRight_Q_map] using! congrArg (· ▷ (Q k).obj A) (points a b)
  let τ : single (line k) ⊗ A ⟶ A.map (path k) :=
    (tensorSingleLeft (prodFunctor k) _ A).hom
  change (Q k).map ((λ_ A).inv ≫ singleMap (linePt a) ▷ A ≫ τ) =
    (Q k).map ((λ_ A).inv ≫ singleMap (linePt b) ▷ A ≫ τ)
  simp only [Functor.map_comp, this]

lemma point_spot (a : k) (i) :
    (point A a).Spot i i (FreeAbelianGroup.of (seat a (A.X i))) := by
  refine ((A.leftUnitor_inv_spot i).comp (((singleMap_spot (linePt a)).whiskerRight A i).comp
    (tensorSingleLeft_hom_spot (prodFunctor k) _ A i))).congr ?_
  simp +instances [seat, tensorObj_prod,whiskerRight_prod,tensorUnit_base]
  exact (congrArg _ (ZArrow.comp_id _)).trans (ZArrow.of_comp_of ..)

variable {P R : (SmFT k)ᵒᵖ ⥤ Cx.{0}} {i : ℤ}

def EndAt (H : P ⟶ (path k).op ⋙ R) (a : k) (f : P ⟶ R) : Prop :=
  ∀ X, H.app (op X) ≫ R.map (seat a X).op = f.app (op X)

lemma endpoint {H : P ⟶ (path k).op ⋙ R} {a f} (e : EndAt H a f) (x) :
    (S.probe A).map f i (S.cl _ _ i x) =
      S.pull ((Q k).map (point A a)) R i
        (S.cl _ _ i ((A.cohAlong _ (.ofNatTrans H)).H i x)) := by
  have w : A.cohTrans f =
      A.cohAlong _ (.ofNatTrans H) ≫ pull R (point A a) := by
    refine Cx.Hom.ext fun _ y => ?_
    ext j q
    rw [val_cohTrans, ← e, Cx.comp_f, Cx.comp_f,
      AddMonoidHom.comp_apply, AddMonoidHom.comp_apply,
      (point_spot A a j).toRow.val_pull, val_cohAlong, ZArrow.act_of]
    rfl
  rw [System.map_cl, System.pull_cl, w, Cx.comp_H]
  rfl

lemma endpoints (H : P ⟶ (path k).op ⋙ R) {a b f g}
    (e : EndAt H a f) (d : EndAt H b g) (x) :
    (S.probe A).map f i x = (S.probe A).map g i x := by
  obtain ⟨B,u,h,y,w⟩ := S.raw x
  apply (S.pull_w h _ _).1
  rw [System.pull_map,System.pull_map, ← w, endpoint S B e, endpoint S B d,
    Q_point _ a b]

open Space

def coordinate (X : SmFT k) : Reg ((path k).obj X) := reg (fst _ _) (A1.coord k)

lemma coordinate_nat {X Y : SmFT k} (f : X ⟶ Y) :
    reg ((path k).map f) (coordinate Y) = coordinate X := by
  rw [coordinate, ← RingHom.comp_apply, ← reg_comp]
  change reg (prodMap _ _ ≫ _) _ = _
  rw [prodMap_fst, Category.comp_id]; rfl

lemma coordinate_seat (j : ℤ) (X : SmFT k) :
    reg (seat (j:k) X) (coordinate X) = j := by
  rw [coordinate, ← RingHom.comp_apply, ← reg_comp, seat, Category.assoc, prodMap_fst,
    ← Category.assoc, reg_comp,RingHom.comp_apply]
  rw [show reg (linePt (j:k)) (A1.coord k) = Sp.global (j:k) from A1.sectionOf_coord _,
    map_intCast, map_intCast]

abbrev pullγ {X Y : SmFT k} (f : X ⟶ Y) := (gammaF k).map f.op

lemma act_comp (Z : RingSpace) {X Y T : SmFT k} (f : X ⟶ Y) (g : Y ⟶ T) (x) :
    Z.map (pullγ f) (Z.map (pullγ g) x) = Z.map (pullγ (f ≫ g)) x :=
  (ConcreteCategory.congr_hom (Z.map_comp _ _) x).symm

def graph (Z : RingSpace) :
    gammaF k ⋙ Z ⟶ (path k).op ⋙ gammaF k ⋙ (interval ×ₚ Z) :=
  hom (fun X x => (coordinate X.unop, Z.map (pullγ (snd _ _)) x))
    (fun _ _ f _ => Prod.ext (coordinate_nat f.unop).symm ((act_comp ..).trans (by
      rw [← prodMap_snd (𝟙 (line k))]
      exact (act_comp ..).symm)))

lemma compose {U V W : Type} {f : U → V} {g : V → W} {t : U → W}
    (h : ∀ x, g (f x) = t x) (n) :
    qcell.map n f ≫ qcell.map n g = qcell.map n t :=
  qcell.ext (by simp [h])

def qGraph (Z : RingSpace) (n) :
    globalize k (qfree Z n) ⟶ (path k).op ⋙ globalize k (qfree (interval ×ₚ Z) n) :=
  qfree.map (graph Z) n

lemma endAt_graph (Z : RingSpace) (n j : ℤ) :
    EndAt (qGraph Z n) (j : k) (globalizeMap k (qfree.map (DAK.endpoint j Z) n)) := by
  intro X
  refine compose (fun x => Prod.ext (coordinate_seat j X) ((act_comp ..).trans ?_)) _
  rw [seat_snd, show pullγ (𝟙 X) = 𝟙 _ from rfl]
  exact ConcreteCategory.congr_hom (Z.map_id _) x

end Cylinder

open Cylinder Space

lemma paths (Z : RingSpace) (n i) :
    (S.probe A).rings.push (DAK.endpoint 0 Z) n i =
      (S.probe A).rings.push (DAK.endpoint 1 Z) n i :=
  DFunLike.ext _ _ fun x => endpoints S A _ (endAt_graph Z n 0) (endAt_graph Z n 1) x

theorem System.geometric [CharZero k] : Geometric (S.probe A).rings := by
  refine (S.etProbe A).geometric fun Z n i => ?_
  let Y := interval ×ₚ Z
  let m : interval ×ₚ Y ⟶ Y :=
    hom (fun R x => (Mul.mul (α := ↥R) x.1 x.2.1,x.2.2))
      (fun _ _ f _ => Prod.ext (map_mul f.hom _ _).symm rfl)
  have e : DAK.endpoint 0 Y ≫ m = p2 _ Z ≫ DAK.endpoint 0 Z :=
    Space.ext fun R x => Prod.ext
      (show Mul.mul (α := ↥R) ((0:ℤ):R) x.1 = ((0:ℤ):R) by
        rw [Int.cast_zero]
        change (0 : R) * (show R from x.1) = 0
        exact zero_mul _) rfl
  have d : DAK.endpoint 1 Y ≫ m = 𝟙 Y :=
    Space.ext fun R x => Prod.ext
      (show Mul.mul (α := ↥R) ((1:ℤ):R) x.1 = x.1 by
        rw [Int.cast_one]
        change (1 : R) * (show R from x.1) = (show R from x.1)
        exact one_mul _) rfl
  refine Function.bijective_iff_has_inverse.mpr
    ⟨(S.probe A).rings.push (DAK.endpoint 0 Z) n i, fun x => ?_, fun x => ?_⟩
  · rw [Probe.push_push, ← e, ← Probe.push_push, paths, Probe.push_push, d, Probe.push_id]
    rfl
  · rw [Probe.push_push, show DAK.endpoint 0 Z ≫ p2 _ _ = 𝟙 _ from rfl, Probe.push_id]
    rfl

end OAI.NumberTheory.Transcendence.MixedTate.DAK
