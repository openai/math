module

public import OAI.NumberTheory.Transcendence.Geo.Betti.RelExtCup
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces
public import OAI.NumberTheory.Transcendence.Geo.Betti.SubH
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart
public import OAI.NumberTheory.Transcendence.Geo.Cx.Kunneth
public import Mathlib.RingTheory.Flat.Basic
import OAI.NumberTheory.Transcendence.Geo.Cx.KunnethExact
import OAI.NumberTheory.Transcendence.Geo.Betti.Interior
import OAI.NumberTheory.Transcendence.Geo.Betti.Point
import OAI.NumberTheory.Transcendence.Geo.Betti.CrossFlip

/-!
# Betti Künneth

When one space is of finite type via Mayer-Vietoris and one cohomology
is flat (suitably matched), the external cup product exhibits product
cohomology as the graded tensor. Also when one factor is relative.

We use Mayer-Vietoris induction in an absolute space with any fixed
relative factor.
-/

@[expose] public section
noncomputable section

open Function Set Topology

namespace OAI.NumberTheory.Transcendence.Cx

lemma IsCart.kunnethLeft
    {R : Type*} [CommRing R]
    {A B C D A' B' C' D' W : Cx}
    [A.Scalar R] [B.Scalar R] [C.Scalar R] [D.Scalar R]
    [A'.Scalar R] [B'.Scalar R] [C'.Scalar R] [D'.Scalar R] [W.Scalar R]
    {t : A ⟶ₖ B} {l : A ⟶ₖ C} {r : B ⟶ₖ D} {b : C ⟶ₖ D}
    {t' : A' ⟶ₖ B'} {l' : A' ⟶ₖ C'} {r' : B' ⟶ₖ D'} {b' : C' ⟶ₖ D'}
    (s : IsCart t l r b) (s' : IsCart t' l' r' b')
    {p : Pairing A W A'} {q : Pairing B W B'} {u : Pairing C W C'} {v : Pairing D W D'}
    (flat : ∀ i, Module.Flat R (W.H i))
    (hp : p.Bilinear R) (hq : q.Kunneth R) (hu : u.Kunneth R) (hv : v.Kunneth R)
    (mt : p.Maps q t (.id W) t') (ml : p.Maps u l (.id W) l')
    (mr : q.Maps v r (.id W) r') (mb : u.Maps v b (.id W) b')
    (ht : t.Linear R) (hl : l.Linear R) (hr : r.Linear R) (hb : b.Linear R)
    (ht' : t'.Linear R) (hb' : b'.Linear R) : p.Kunneth R := by
  have := Fact.mk ht
  have := Fact.mk ht'
  have := Fact.mk hb
  have := Fact.mk hb'
  have m : (fiber.pairingLeft p q mt).Maps (fiber.pairingLeft u v mb)
      (fiber.map _ _ s.comm.symm) (.id W) (fiber.map _ _ s'.comm.symm) := by
    intro i j k h x y
    exact fiber.ext (ml h (fiber.fst x) y)
      (mr (show i-1+j=k-1 by omega) (fiber.snd x) y)
  have k := fiber.kunneth_pairingLeft mb flat hu hv
  exact (fiber.pairLeft mt).mid fiber.linear_les flat
    ((m.kunneth_iff (fiber.bilinear_pairingLeft p q mt hp hq.bilinear) k.bilinear
      (fiber.linear_map _ _ _ hl hr) Hom.linear_id s.qiso Hom.qiso_id s'.qiso).mpr k)
    hp hq

end OAI.NumberTheory.Transcendence.Cx

namespace OAI.NumberTheory.Transcendence.Betti

open Cx

variable {X Y T : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace T]

section Cover

variable (A : Type) [AddCommGroup A]
  {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = univ)
include hU hV h

lemma isCart_cover :
    IsCart (pull A (subVal U)) (pull A (subVal V))
      (pull A (.inclusion (inter_subset_left (t := V)))) (pull A (.inclusion inter_subset_right)) :=
  IsCart.flip ⟨by rw [← pull_comp, ← pull_comp]; rfl,
    relPull_inter U V (by rwa [hU.interior_eq, hV.interior_eq])⟩

variable (Y)

lemma isCart_cover_prod :
    IsCart
      (pull A ((subVal U).prodMap (.id Y)))
      (pull A ((subVal V).prodMap (.id Y)))
      (pull A ((ContinuousMap.inclusion (inter_subset_left (t := V))).prodMap (.id Y)))
      (pull A ((ContinuousMap.inclusion inter_subset_right).prodMap (.id Y))) := by
  have ou := hU.isOpenEmbedding_subtypeVal.prodMap (IsOpenEmbedding.id (X := Y))
  have ov := hV.isOpenEmbedding_subtypeVal.prodMap (IsOpenEmbedding.id (X := Y))
  refine ⟨by rw [← pull_comp, ← pull_comp]; rfl, ?_⟩
  refine relPull_opens _ _ _ _ ?_ ou ov ?_
  · refine TopCart.of_isEmbedding
      ((IsEmbedding.inclusion inter_subset_right).prodMap IsEmbedding.id) ou.isEmbedding ov.continuous
      (fun _ => rfl) ?_
    rintro p ⟨q,eq⟩
    have e : q.1.val = p.1.val := congrArg Prod.fst eq
    exact ⟨(⟨p.1.val,e ▸ q.1.property,p.1.property⟩,p.2),rfl⟩
  · rintro ⟨x,y⟩
    have hx : x ∈ U ∪ V := h.ge trivial
    exact Or.imp (fun hu => ⟨(⟨x,hu⟩,y),rfl⟩) (fun hv => ⟨(⟨x,hv⟩,y),rfl⟩) hx

end Cover

section Relative

variable {R : Type} [CommRing R] (g : C(T, Y)) {X' : Type} [TopologicalSpace X']

/-- Pullback in the first variable on a space times a pair. -/
abbrev pullPairRight (R : Type) [AddCommGroup R] (g : C(T, Y)) (f : C(X', X)) :=
  relPull R ((ContinuousMap.id X').prodMap g) ((ContinuousMap.id X).prodMap g)
    (f.prodMap (.id Y)) (f.prodMap (.id T)) rfl

lemma maps_pullPairRight (f : C(X', X)) :
    (relExtCupRightMul X g R).Maps (relExtCupRightMul X' g R)
      (pull R f) (.id _) (pullPairRight R g f) := by
  simpa only [relPull_id] using
    relExtCupRight_pull g g (.id Y) (.id T) rfl (AddMonoidHom.mul : R →+ R →+ R) f

lemma isCart_pullPairRight {U V : Set X} (hU : IsOpen U) (hV : IsOpen V) (h : U ∪ V = univ) :
    IsCart (pullPairRight R g (subVal U)) (pullPairRight R g (subVal V))
      (pullPairRight R g (.inclusion (inter_subset_left (t := V))))
      (pullPairRight R g (.inclusion inter_subset_right)) :=
  (isCart_cover_prod Y R hU hV h).fibers _ _ _ _ (isCart_cover_prod T R hU hV h)

lemma acyclic_empty {A : Type} [AddCommGroup A] [IsEmpty X] : (cochain A X).Acyclic :=
  fun _ => Cx.exact_iff.mpr fun x _ => Subsingleton.elim (0 : (cochain A X).E _) x ▸ Cx.bdry_zero

lemma MVFinite.kunneth_relRight (hX : MVFinite X) (flat : ∀ i, Module.Flat R (relCohom R g i)) :
    (relExtCupRightMul X g R).Kunneth R := by
  induction hX with
  | cover hU hV h _ _ _ i j k =>
    exact (isCart_cover R hU hV h).kunnethLeft (isCart_pullPairRight g hU hV h)
      flat (relExtCupRightMul_bilinear g) i j k
      (maps_pullPairRight g _) (maps_pullPairRight g _) (maps_pullPairRight g _) (maps_pullPairRight g _)
      (pull_linear R _) (pull_linear R _) (pull_linear R _) (pull_linear R _)
      (relPull_linear R _ _ _ _ _) (relPull_linear R _ _ _ _ _)
  | homotopyEquiv _ e ih =>
    exact ((maps_pullPairRight g _).kunneth_iff (relExtCupRightMul_bilinear g) ih.bilinear
      (pull_linear R _) Hom.linear_id (pull_qiso_equiv e) Hom.qiso_id
      (relPull_qiso _ _ _ _ _ (pull_qiso_equiv (e.prodCongr (.refl Y)))
        (pull_qiso_equiv (e.prodCongr (.refl T))))).mpr ih
  | empty =>
    rw [Pairing.kunneth_iff_acyclic_left (relExtCupRightMul_bilinear g) acyclic_empty]
    exact (fiberπ_qiso _).acyclic_iff.mpr acyclic_empty
  | unit =>
    rw [Pairing.kunneth_iff_concentrated_left (relExtCupRightMul_bilinear g)
      (fun _ => cohom_subsingleton_unit)]
    intro i j e
    obtain rfl : i = j := by simpa using e
    rw [Pairing.kunnethPiece_bijective_iff_left _ (constEquiv Unit R R), constEquiv_apply]
    change Bijective (fun y => relExtCupRightH e (constClass Unit (1 : R)) y)
    simp only [relExtCupRightH_eq, pullH_constClass, relCupRightH_one]
    exact relPull_qiso _ _ _ _ _
      (pull_qiso_equiv (Homeomorph.uniqueProd Unit Y).toHomotopyEquiv)
      (pull_qiso_equiv (Homeomorph.uniqueProd Unit T).toHomotopyEquiv) i

set_option backward.isDefEq.respectTransparency false in
lemma prodComm_relExtCupLeftH {i j k : ℤ} (h : i+j=k)
    (x : relCohom R g i) (y : cohom R X j) :
    relPullH R ((ContinuousMap.id X).prodMap g) _
      (Homeomorph.prodComm X Y) (Homeomorph.prodComm X T) rfl k
      (relExtCupLeftH h x y) =
    sign (i*j) • relExtCupRightH (by omega) y x := by
  rw [relExtCupLeftH_eq,relExtCupRightH_eq,relPullH_relCupLeftH,relPullH_comp_apply,
    ← pullH_comp_apply,relCupLeftH_comm]
  rfl

lemma kunneth_relLeft_iff :
    (relExtCupLeftMul g X R).Kunneth R ↔ (relExtCupRightMul X g R).Kunneth R := by
  refine Iff.trans ?_ Pairing.flip_kunneth_iff
  refine Pairing.kunneth_iff_of_bijective
    (relExtCupLeftMul_bilinear g) (relExtCupRightMul_bilinear g).flip
    (fun _ => .id) (fun _ => .id)
    (relPull R ((ContinuousMap.id X).prodMap g) (g.prodMap (.id X))
      (Homeomorph.prodComm X Y) (Homeomorph.prodComm X T) rfl).H ?_
    (fun _ => bijective_id) (fun _ => bijective_id)
    (relPull_qiso ((ContinuousMap.id X).prodMap g) (g.prodMap (.id X))
      (Homeomorph.prodComm X Y) (Homeomorph.prodComm X T) rfl
      (pull_qiso_equiv (Homeomorph.prodComm X Y).toHomotopyEquiv)
      (pull_qiso_equiv (Homeomorph.prodComm X T).toHomotopyEquiv))
  intro i j k h x y
  rw [Pairing.flip_H_apply]
  exact prodComm_relExtCupLeftH g h x y

lemma MVFinite.kunneth_relLeft (hX : MVFinite X) (flat : ∀ i, Module.Flat R (relCohom R g i)) :
    (relExtCupLeftMul g X R).Kunneth R :=
  (kunneth_relLeft_iff g).mpr (hX.kunneth_relRight g flat)

lemma kunneth_relRight_iff_empty [IsEmpty T] :
    (relExtCupRightMul X g R).Kunneth R ↔ (extCupMul X Y R).Kunneth R :=
  (extCup_pull (AddMonoidHom.mul : R →+ R →+ R) (.id X) g).relRight_π.kunneth_iff
    (relExtCupRightMul_bilinear g) extCupMul_bilinear
    Hom.linear_id fiber.linear_π Hom.qiso_id (fiberπ_qiso _) (fiberπ_qiso _)

lemma MVFinite.kunneth_of_flat (hX : MVFinite X) (flat : ∀ i, Module.Flat R (cohom R Y i)) :
    (extCupMul X Y R).Kunneth R := by
  apply (kunneth_relRight_iff_empty (subVal (∅ : Set Y))).mp
  exact hX.kunneth_relRight _ fun i => Module.Flat.of_linearEquiv
    (LinearEquiv.ofBijective (πH R _ i) (fiberπ_qiso _ i))

lemma kunneth_swap :
    (extCupMul X Y R).Kunneth R ↔ (extCupMul Y X R).Kunneth R := by
  refine Iff.trans ?_ Pairing.flip_kunneth_iff
  refine Pairing.kunneth_iff_of_bijective extCupMul_bilinear extCupMul_bilinear.flip
    (fun _ => .id) (fun _ => .id) (pull R (Homeomorph.prodComm Y X).toHomotopyEquiv.toFun).H ?_
    (fun _ => bijective_id) (fun _ => bijective_id)
    (pull_qiso_equiv (Homeomorph.prodComm Y X).toHomotopyEquiv)
  intro i j k h x y
  rw [Pairing.flip_H_apply]
  exact prodComm_extCupH h x y

lemma MVFinite.kunneth (K : Type) [Field K] (hX : MVFinite X) :
    (extCupMul X Y K).Kunneth K :=
  hX.kunneth_of_flat fun _ => inferInstance

lemma kunneth_pair_left (hY : MVFinite Y) (hT : MVFinite T)
    (flat : ∀ i, Module.Flat R (cohom R X i)) :
    (relExtCupLeftMul g X R).Kunneth R := by
  rw [relExtCupLeftMul,relExtCupLeft,Pairing.Maps.relLeft]
  exact fiber.kunneth_pairingLeft _ flat (hY.kunneth_of_flat flat)
    ((Pairing.pre_kunneth_iff extCupMul_bilinear Hom.linear_id (pull_linear R _)
      Hom.qiso_id (by rw [pull_id]; exact Hom.qiso_id)).mpr (hT.kunneth_of_flat flat))

lemma kunneth_pair_right (hY : MVFinite Y) (hT : MVFinite T)
    (flat : ∀ i, Module.Flat R (cohom R X i)) :
    (relExtCupRightMul X g R).Kunneth R :=
  (kunneth_relLeft_iff g).mp (kunneth_pair_left g hY hT flat)

end Relative
end OAI.NumberTheory.Transcendence.Betti
