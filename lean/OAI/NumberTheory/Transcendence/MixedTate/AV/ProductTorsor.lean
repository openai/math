module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeRigidity
public import OAI.NumberTheory.Transcendence.Geo.Point.Section
import OAI.NumberTheory.Transcendence.MixedTate.AV.GeomProof
import OAI.NumberTheory.Transcendence.MixedTate.AV.AffineTorsor
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda
import OAI.NumberTheory.Transcendence.MixedTate.AV.Standard

/-!
# Vector torsors on products

If X,Y are integral proper pointed varieties and a vector torsor
on X × Y has sections over each axis, then it has a global section.
We give a direct Čech argument.

* Choose a single affine cover of X, ring C, double overlap D.
* As y varies, normalize the choice of section over this cover
  using Čech linear algebra. Its boundary is an algebraic function
  of y with values in D.
* Thus a constant by rigidity of Y; thus zero; thus descent.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k] {X Y : SFT (Sp k)} {G : AGp (Sp k)}
  {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
  [Algebra k R] [Algebra k S] [Algebra k T]

namespace ProductTorsor

abbrev q (X : SFT (Sp k)) (R : Type) [CommRing R] [Algebra k R] :=
  X.pt (Sp.pt (algebraMap k R))

lemma base (φ : R →ₐ[k] S) :
    (Sp.pt (algebraMap k R)).map φ.toRingHom = Sp.pt (algebraMap k S) := by simp

def move (φ : R →ₐ[k] S) (x : q X R) : q X S := transferPt X φ.toRingHom (base φ) x

@[simp] lemma pt_move (f : X ⟶ Y) (φ : R →ₐ[k] S) (x : q X R) :
    f.pt (move φ x) = move φ (f.pt x) :=
  pt_transferPt ..

@[simp] lemma move_move (φ : R →ₐ[k] S) (ψ : S →ₐ[k] T) (x : q X R) :
    move ψ (move φ x) = move (ψ.comp φ) x := transferPt_comp ..

@[simp] lemma move_id (x : q X R) : move (.id k R) x = x := transferPt_id ..

@[simp] lemma move_pair (φ : R →ₐ[k] S) (x : q X R) (y : q Y R) :
    move φ (SFT.pairPt x y) = SFT.pairPt (move φ x) (move φ y) := by
  rw [← SFT.pairPt_fst_snd (move _ _)]
  simp

omit [Algebra k R] in
lemma exists_alg (s : (Sp k).pt R) : ∃ _ : Algebra k R, s = Sp.pt (algebraMap k R) :=
  ⟨s.toRingHom.toAlgebra, (Sp.pt_toRingHom s).symm⟩

lemma ext (f g : X ⟶ Y)
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R] (x : q X R),
      f.pt x = g.pt x) : f = g :=
  SFT.Hom.ext_local_pt _ _ (by
    intro _ _ _ s
    obtain ⟨_, rfl⟩ := exists_alg s
    exact h)

lemma yoneda
    (F : ∀ {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R], q X R → q Y R)
    (hF : ∀ {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      [Algebra k R] [Algebra k S] (φ : R →ₐ[k] S) (x : q X R), F (move φ x) = move φ (F x)) :
    ∃ f : X ⟶ Y, ∀ {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R] (x : q X R),
      f.pt x = F x := by
  have aux {R : Type} [CommRing R] [IsLocalRing R] (s : (Sp k).pt R) :
      ∃ p : X.pt s → Y.pt s, ∀ [Algebra k R], s = Sp.pt (algebraMap k R) →
        p ≍ (F : q X R → _) := by
    obtain ⟨a,rfl⟩ := exists_alg s
    refine ⟨F, ?_⟩
    intro b e
    have : a = b := Algebra.algebra_ext _ _ (DFunLike.congr_fun (Sp.ptEquiv.symm.injective e))
    subst b
    rfl
  choose p hp using @aux
  have eq {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R] :
      p (Sp.pt (algebraMap k R)) = F := eq_of_heq (hp _ rfl)
  have nat {R S : Type} [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S]
      {s : (Sp k).pt R} {t : (Sp k).pt S} (φ : R →+* S) (e : s.map φ = t) (x : X.pt s) :
      p t (transferPt _ φ e x) = transferPt _ φ e (p s x) := by
    obtain ⟨_,rfl⟩ := exists_alg s
    obtain ⟨_,rfl⟩ := exists_alg t
    rw [eq, eq]
    have h : φ.comp (algebraMap k R) = algebraMap k S :=
      Sp.ptEquiv.symm.injective ((Sp.pt_map ..).symm.trans e)
    exact hF ⟨φ,DFunLike.congr_fun h⟩ x
  obtain ⟨f,hf⟩ := SFT.exists_hom_of_localPt (fun x => p _ x) (fun x φ => nat φ rfl x)
  exact ⟨f, fun x => (hf x).trans (congrFun eq x)⟩

lemma rigidity [IsProper X.π] [IsIntegral X.X] [IsLocalRing R]
    (F : ∀ {S : Type} [CommRing S] [IsLocalRing S] [Algebra k S], q X S → S)
    (hF : ∀ {S T : Type} [CommRing S] [CommRing T] [IsLocalRing S] [IsLocalRing T]
      [Algebra k S] [Algebra k T] (φ : S →ₐ[k] T) (x : q X S), F (move φ x) = φ (F x))
    (o : q X k) (ho : F o = 0) (x : q X R) :
    F x = 0 := by
  obtain ⟨f,hf⟩ := yoneda (fun x =>
    (GaGroup k).rawEquiv _ ((gaPt _).symm (F x))) (by
      intro _ _ _ _ _ _ _ _ φ x
      unfold move
      rw [transferPt_rawEquiv]
      congr 1
      apply (gaPt _).injective
      rw [gaPt_map, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
      exact hF φ x)
  have : IsAffine (GaGroup k).alg.X := by rw [GaGroup_alg]; infer_instance
  have eq : f = X.toBase ≫ (GaGroup k).zeroHom := affine_rigid o (by simp [hf,ho])
  simpa [eq] using (hf x).symm

open Algebra.TensorProduct
local notation "tensor" => Algebra.TensorProduct.map

lemma tensor_rigidity [IsProper X.π] [IsIntegral X.X] [IsLocalRing R]
    {D : Type} [CommRing D] [Algebra k D]
    (F : ∀ {S : Type} [CommRing S] [Algebra k S], q X S → S ⊗[k] D)
    (hF : ∀ {S T : Type} [CommRing S] [CommRing T] [Algebra k S] [Algebra k T]
      (φ : S →ₐ[k] T) (x : q X S), F (move φ x) = tensor φ (.id k D) (F x))
    (o : q X k) (ho : F o = 0) (x : q X R) :
    F x = 0 := by
  let b := Module.Free.chooseBasis k D
  apply (b.baseChange R).repr.injective
  rw [map_zero]
  ext i
  refine rigidity (fun x => (b.baseChange _).repr (F x) i) ?_ o (by simp [ho]) x
  intro S T _ _ _ _ _ _ φ x
  rw [hF]
  induction F x with
  | tmul => simp [Module.Basis.baseChange_repr_tmul]
  | add _ _ h h' => simp [h,h']


def hom (x : q X R) := x.val.hom

lemma hom_pi (x : q X R) : hom x ≫ X.π = Sp.map (algebraMap k R) :=
  congrArg Scheme.pt.hom x.property

lemma hom_inj : Function.Injective (hom (X := X) (R := R)) :=
  fun _ _ h => Subtype.ext (Scheme.pt.ext h)

lemma hom_move (φ : R →ₐ[k] S) (x : q X R) :
    hom (move φ x) = Sp.map φ.toRingHom ≫ hom x := rfl

lemma as_alg {x : q X R} {y : q X S} (f : Sp S ⟶ Sp R) (h : f ≫ hom x = hom y) :
    ∃ φ : R →ₐ[k] S, move φ x = y ∧ Sp.map φ.toRingHom = f := by
  have e : (Sp.pre f).comp (algebraMap k R) = algebraMap k S := by
    apply Function.LeftInverse.injective Sp.pre_map
    rw [Sp.map_comp,Sp.map_pre,← hom_pi x,← Category.assoc,h,hom_pi]
  refine ⟨⟨Sp.pre f, DFunLike.congr_fun e⟩, hom_inj ?_, Sp.map_pre _⟩
  rw [hom_move]
  exact (congrArg (· ≫ _) (Sp.map_pre f)).trans h

lemma as_q {A : Type} [CommRing A] (f : Sp A ⟶ X.X) :
    ∃ (_ : Algebra k A) (x : q X A), hom x = f :=
  ⟨(Sp.pre (f ≫ X.π)).toAlgebra, ⟨⟨f⟩, Scheme.pt.ext (Sp.map_pre _).symm⟩, rfl⟩

open Limits

def Covers (x : q X R) : Prop :=
  ∀ {S : Type} [CommRing S] [Algebra k S] [IsLocalRing S] (y : q X S), ∃ φ, move φ x = y

lemma exists_cover (X : SFT (Sp k)) :
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra k C) (x : q X C), Covers x := by
  let U := X.X.affineCover.finiteSubcover
  have : ∀ i, IsAffine (U.X i) := fun i => by infer_instance
  let e := (∐ U.X).isoSpec
  obtain ⟨_, x, hx⟩ := as_q (X := X) (e.inv ≫ Sigma.desc U.f)
  refine ⟨_,_,_,x, ?_⟩
  intro S _ _ _ y
  obtain ⟨i,z,hz⟩ := Scheme.OpenCover.exists_pt U y.val
  obtain ⟨φ,hφ,-⟩ := as_alg (x := x) (y := y) (z.hom ≫ Sigma.ι _ i ≫ e.hom) (by
    rw [hx, Category.assoc, Category.assoc, e.hom_inv_id_assoc, Sigma.ι_comp_desc]
    exact congrArg Scheme.pt.hom hz)
  exact ⟨φ,hφ⟩

structure Cover (x₀ : q X k) (C D : Type) [CommRing C] [CommRing D] [Algebra k C] [Algebra k D] where
  x : q X C
  covers : Covers x
  ε : C →ₐ[k] k
  aug : move ε x = x₀
  l : C →ₐ[k] D
  r : C →ₐ[k] D
  agree : move l x = move r x
  overlap {R : Type} [CommRing R] [Algebra k R] {φ ψ : C →ₐ[k] R} (h : move φ x = move ψ x) :
    ∃ χ : D →ₐ[k] R, χ.comp l = φ ∧ χ.comp r = ψ

lemma Cover.exists (x₀ : q X k) :
    ∃ (C D : Type) (_ : CommRing C) (_ : CommRing D) (_ : Algebra k C) (_ : Algebra k D),
      Nonempty (Cover x₀ C D) := by
  obtain ⟨C,_,_,x,hx⟩ := exists_cover X
  obtain ⟨ε,hε⟩ := hx x₀
  have := IsAffineHom.of_comp (hom x) X.π
  have := isAffine_of_isAffineHom (pullback.snd (hom x) (hom x))
  let e := (pullback (hom x) (hom x)).isoSpec
  obtain ⟨_,y,hy⟩ := as_q (X := X) (e.inv ≫ pullback.fst _ _ ≫ hom x)
  obtain ⟨l,hl,el⟩ := as_alg (x := x) (y := y) (e.inv ≫ pullback.fst _ _) (by rw [hy,Category.assoc])
  obtain ⟨r,hr,er⟩ := as_alg (x := x) (y := y) (e.inv ≫ pullback.snd _ _) (by
    rw [hy,Category.assoc,pullback.condition])
  refine ⟨_,_,_,_,_,_,⟨⟨x,hx,ε,hε,l,r,hl.trans hr.symm,?_⟩⟩⟩
  intro R _ _ φ ψ h
  have w := congrArg hom h
  rw [hom_move, hom_move] at w
  obtain ⟨χ,-,hc⟩ := as_alg (x := y) (y := move φ x) (pullback.lift _ _ w ≫ e.hom) (by
    rw [hy, hom_move, Category.assoc, e.hom_inv_id_assoc, pullback.lift_fst_assoc])
  refine ⟨χ, ?_, ?_⟩ <;>
    apply AlgHom.coe_ringHom_injective <;> apply Function.LeftInverse.injective Sp.pre_map
  · change Sp.map (χ.toRingHom.comp l.toRingHom) = _
    rw [Sp.map_comp,hc,el,Category.assoc,e.hom_inv_id_assoc,pullback.lift_fst]
    rfl
  · change Sp.map (χ.toRingHom.comp r.toRingHom) = _
    rw [Sp.map_comp,hc,er,Category.assoc,e.hom_inv_id_assoc,pullback.lift_snd]
    rfl

variable {x₀ : q X k} {C D : Type} [CommRing C] [CommRing D] [Algebra k C] [Algebra k D]

namespace Cover

variable (U : Cover x₀ C D)

def pick [IsLocalRing R] (x : q X R) := (U.covers x).choose

@[simp] lemma pick_x [IsLocalRing R] (x : q X R) : move (U.pick x) U.x = x :=
  (U.covers x).choose_spec

def e : C →ₐ[k] C := (Algebra.ofId k C).comp U.ε

def d : C →ₗ[k] D × k := (U.r.toLinearMap - U.l.toLinearMap).prod U.ε.toLinearMap

lemma inj [IsProper X.π] [IsIntegral X.X] : U.d.ker = ⊥ := by
  refine LinearMap.ker_eq_bot'.mpr fun c h => ?_
  have he : U.ε c = 0 := congrArg Prod.snd h
  have hδ : U.l c = U.r c := (sub_eq_zero.mp (congrArg Prod.fst h)).symm
  have unique {R : Type} [CommRing R] [Algebra k R] {φ ψ : C →ₐ[k] R}
      (h : move φ U.x = move ψ U.x) : φ c = ψ c := by
    obtain ⟨χ,rfl,rfl⟩ := U.overlap h
    simp [hδ]
  have zero {R : Type} [CommRing R] [IsLocalRing R] [Algebra k R] (φ : C →ₐ[k] R) :
      φ c = 0 := by
    rw [← unique (U.pick_x (move φ U.x))]
    refine rigidity (fun x => U.pick x c) ?_ x₀ ?_ _
    · intro _ _ _ _ _ _ _ _ ψ x
      change _ = (ψ.comp (U.pick x)) c
      apply unique
      rw [← move_move,U.pick_x,U.pick_x]
    · exact (unique ((U.pick_x x₀).trans U.aug.symm)).trans he
  refine Module.eq_zero_of_localization_maximal (fun P _ => Localization.AtPrime P)
    (fun _ _ => Algebra.linearMap C _) c ?_
  intro P _
  exact zero (IsScalarTower.toAlgHom k C (Localization.AtPrime P))

def σ : D →ₗ[k] C := U.d.leftInverse ∘ₗ LinearMap.inl _ _ _

lemma split [IsProper X.π] [IsIntegral X.X] (c : C) :
    U.σ (U.r c - U.l c) = c - U.e c := by
  have h : U.d (c - U.e c) = (U.r c - U.l c,0) := by
    change (U.r _ - U.l _, U.ε _) = _
    simp [e]
  change U.d.leftInverse (U.r c - U.l c,0) = _
  rw [← h]
  exact LinearMap.leftInverse_apply_of_inj U.inj _

lemma split_tensor [IsProper X.π] [IsIntegral X.X] (c : R ⊗[k] C) :
    U.σ.lTensor R (tensor (.id k R) U.r c - tensor (.id k R) U.l c) =
      c - tensor (.id k R) U.e c := by
  induction c with
  | tmul =>
    rw [map_tmul,map_tmul,← TensorProduct.tmul_sub,LinearMap.lTensor_tmul,U.split,
      TensorProduct.tmul_sub,map_tmul]
    rfl
  | add _ _ h h' =>
    rw [map_add,map_add,add_sub_add_comm,map_add,h,h',map_add,add_sub_add_comm]

lemma σ_nat (φ : R →ₐ[k] S) (d : R ⊗[k] D) :
    U.σ.lTensor S (tensor φ (.id k D) d) = tensor φ (.id k C) (U.σ.lTensor R d) := by
  induction d <;> simp_all

end Cover

structure Axes (H : G.Torsor (X.prod Y)) (x₀ : q X k) (y₀ : q Y k) where
  a : X ⟶ H.E
  b : Y ⟶ H.E
  xaxis {R : Type} [CommRing R] [Algebra k R] (x : q X R) :
    H.p.pt (a.pt x) = SFT.pairPt x (move (Algebra.ofId k R) y₀)
  yaxis {R : Type} [CommRing R] [Algebra k R] (y : q Y R) :
    H.p.pt (b.pt y) = SFT.pairPt (move (Algebra.ofId k R) x₀) y
  origin : a.pt x₀ = b.pt y₀

def pair (x : q X C) (y : q Y R) : q (X.prod Y) (R ⊗[k] C) :=
  SFT.pairPt (move includeRight x) (move includeLeft y)

lemma move_pair_tensor (ψ : C →ₐ[k] D) (φ : R →ₐ[k] S) (x : q X C) (y : q Y R) :
    move (tensor φ ψ) (pair x y) = pair (move ψ x) (move φ y) := by
  simp [pair,map_comp_includeLeft,map_comp_includeRight]

variable {H : G.Torsor (X.prod Y)} {y₀ : q Y k} {ι : Type}
  (U : Cover x₀ C D) (v : G.VectorCoords ι) (A : Axes H x₀ y₀)

variable (H) in
def Lift (y : q Y R) (z : q H.E (R ⊗[k] C)) : Prop :=
  H.p.pt z = pair U.x y

variable {U} {y : q Y R} {z : q H.E (R ⊗[k] C)}

namespace Lift

variable (h : Lift H U y z)

include h in
lemma act (g) : Lift H U y (H.act z g) :=
  (H.p_act ..).trans h

include h in
lemma push (φ : R →ₐ[k] S) : Lift H U (move φ y) (move (tensor φ (.id k C)) z) := by
  unfold Lift at *
  rw [pt_move,h,move_pair_tensor,move_id]

def δ (h : Lift H U y z) (i : ι) : R ⊗[k] D :=
  v.pt _ (H.diff (move (tensor (.id k R) U.l) z) (move (tensor (.id k R) U.r) z) (by
    unfold Lift at h
    rw [pt_move,pt_move,h,move_pair_tensor,move_pair_tensor,U.agree])) i

def η (h : Lift H U y z) (i : ι) : R ⊗[k] C :=
  v.pt _ (H.diff (move includeLeft (A.b.pt y)) (move (tensor (.id k R) U.e) z) (by
    unfold Lift at h
    rw [pt_move,pt_move,h,A.yaxis,move_pair_tensor,move_id,move_pair,
      Cover.e,← move_move _ _ U.x,U.aug,pair,move_move,move_move]
    congr 2
    exact Subsingleton.elim ..)) i

lemma move_act (φ : R →ₐ[k] S) (z : q H.E R) (g) :
    move φ (H.act z g) = H.act (move φ z) (G.map _ (base φ) g) :=
  H.transfer_act ..

lemma act_δ (g) (i : ι) :
    (h.act g).δ v i =
      h.δ v i + (tensor (.id k R) U.r (v.pt _ g i) - tensor (.id k R) U.l (v.pt _ g i)) := by
  simp only [δ,move_act,Torsor.diff_act,Torsor.diff_act_left,map_add,map_sub,
    Pi.add_apply,Pi.sub_apply,v.naturality]
  abel!

lemma act_η (g) (i : ι) :
    (h.act g).η v A i = h.η v A i + tensor (.id k R) U.e (v.pt _ g i) := by
  simp only [η,move_act,Torsor.diff_act,map_add,Pi.add_apply,v.naturality]
  rfl

lemma map_diff (φ : R →ₐ[k] S) (x y : q H.E R) (e : H.p.pt x = H.p.pt y) (i : ι) :
    φ (v.pt _ (H.diff x y e) i) =
      v.pt _ (H.diff (move φ x) (move φ y) (by simp [e])) i := by
  change φ.toRingHom _ = _
  rw [← v.naturality _ (base φ), H.map_diff]
  rfl

lemma push_δ (φ : R →ₐ[k] S) (i : ι) :
    (h.push φ).δ v i = tensor φ (.id k D) (h.δ v i) := by
  simp only [δ,map_diff,move_move,← map_comp,AlgHom.id_comp,AlgHom.comp_id]

lemma push_η (φ : R →ₐ[k] S) (i : ι) :
    (h.push φ).η v A i = tensor φ (.id k C) (h.η v A i) := by
  simp only [η,map_diff,pt_move,move_move,← map_comp,map_comp_includeLeft,
    AlgHom.id_comp,AlgHom.comp_id]

/-- Gauge used to normalize the choice of section, from the Čech splitting. -/
def gauge (h : Lift H U y z) (i : ι) : R ⊗[k] C :=
  U.σ.lTensor R (h.δ v i) + h.η v A i

lemma act_gauge [IsProper X.π] [IsIntegral X.X] (g) :
    (h.act g).gauge v A = h.gauge v A + v.pt _ g := by
  funext i
  rw [Pi.add_apply,gauge,gauge,h.act_δ,h.act_η,map_add,U.split_tensor]
  abel

lemma push_gauge (φ : R →ₐ[k] S) (i : ι) :
    (h.push φ).gauge v A i = tensor φ (.id k C) (h.gauge v A i) := by
  rw [gauge,push_δ,push_η,Cover.σ_nat,gauge,map_add]

end Lift

variable (U) [IsProper X.π] [IsIntegral X.X] [Finite ι]

lemma exists_clean (y : q Y R) : ∃ z, ∃ h : Lift H U y z, h.gauge v A = 0 := by
  obtain ⟨z,h⟩ := H.surj_vector v.isVector (pair U.x y)
  change Lift H U y z at h
  exact ⟨_, h.act ((v.pt _).symm (-h.gauge v A)), by rw [h.act_gauge]; simp⟩

def Z (y : q Y R) := (exists_clean U v A y).choose

lemma hZ (y : q Y R) : Lift H U y (Z U v A y) :=
  (exists_clean U v A y).choose_spec.choose

lemma gauge_Z (y : q Y R) : (hZ U v A y).gauge v A = 0 :=
  (exists_clean U v A y).choose_spec.choose_spec

lemma Z_unique (h : Lift H U y z) (h' : h.gauge v A = 0) :
    Z U v A y = z := by
  obtain ⟨g,rfl⟩ := H.transitive (Eq.trans (hZ U v A y) (Eq.symm h))
  rw [(hZ U v A y).act_gauge,gauge_Z,zero_add] at h'
  simp at h'
  simp [h']

lemma Z_move (φ : R →ₐ[k] S) (y : q Y R) :
    Z U v A (move φ y) = move (tensor φ (.id k C)) (Z U v A y) :=
  Z_unique U v A ((hZ U v A y).push φ) (by
    funext i
    rw [(hZ U v A y).push_gauge,gauge_Z]
    simp)

lemma δ_origin (i : ι) : (hZ U v A y₀).δ v i = 0 := by
  let z : q H.E (k ⊗[k] C) := move includeRight (A.a.pt U.x)
  have h : Lift H U y₀ z := by
    unfold Lift z
    rw [pt_move,A.xaxis,move_pair,pair,move_move]
    congr 2
    exact Subsingleton.elim ..
  have hd (i : ι) : h.δ v i = 0 := by
    have eq : move U.l (A.a.pt U.x) = move U.r (A.a.pt U.x) := by
      rw [← pt_move,← pt_move,U.agree]
    simp only [Lift.δ,z,move_move,map_comp_includeRight]
    simp only [← move_move,eq,Torsor.diff_self,map_zero,Pi.zero_apply]
  have hz : Z U v A y₀ = z := by
    apply Z_unique U v A h
    have eq : move (tensor (.id k k) U.e) z = move includeLeft (A.b.pt y₀) := by
      rw [← A.origin,show z = move _ _ from rfl,move_move,map_comp_includeRight,
        ← move_move,← pt_move,Cover.e,← move_move _ _ U.x,U.aug,pt_move,move_move]
      congr 1
      exact Subsingleton.elim ..
    funext j
    simp [Lift.gauge,hd,Lift.η,eq]
  simpa only [hz] using hd i

variable [IsProper Y.π] [IsIntegral Y.X]

lemma Z_agree [IsLocalRing R] (y : q Y R) :
    move (tensor (.id k R) U.l) (Z U v A y) = move (tensor (.id k R) U.r) (Z U v A y) := by
  apply (H.diff_eq_zero (by
    rw [pt_move,pt_move,show H.p.pt _ = _ from hZ U v A y,
      move_pair_tensor,move_pair_tensor,U.agree])).mp
  apply (v.pt _).injective
  rw [map_zero]
  funext i
  refine tensor_rigidity (fun y => (hZ U v A y).δ v i) ?_ y₀ (δ_origin U v A i) y
  intro _ _ _ _ _ _ φ y
  simpa only [Z_move] using (hZ U v A y).push_δ v φ i

def eval (φ : C →ₐ[k] R) : R ⊗[k] C →ₐ[k] R :=
  lift (.id k R) φ (fun _ _ => mul_comm ..)

@[simp] lemma eval_tmul (φ : C →ₐ[k] R) (r : R) (c : C) :
    eval φ (r ⊗ₜ[k] c) = r * φ c := lift_tmul ..

lemma eval_tensor (φ : D →ₐ[k] R) (ψ : C →ₐ[k] D) :
    (eval φ).comp (tensor (.id k R) ψ) = eval (φ.comp ψ) := by
  refine AlgHom.ext fun x => ?_
  induction x <;> simp_all

lemma comp_eval (φ : C →ₐ[k] R) (ψ : R →ₐ[k] S) :
    ψ.comp (eval φ) = (eval (ψ.comp φ)).comp (tensor ψ (.id k C)) := by
  refine AlgHom.ext fun x => ?_
  induction x <;> simp_all

omit [IsProper X.π] [IsProper Y.π] [IsIntegral X.X] [IsIntegral Y.X] in
lemma eval_pair (φ : C →ₐ[k] R) (x : q X C) (y : q Y R) :
    move (eval φ) (pair x y) = SFT.pairPt (move φ x) y := by
  have l : (eval φ).comp includeLeft = .id k R := lift_comp_includeLeft ..
  have r : (eval φ).comp includeRight = φ := lift_comp_includeRight (.id k R) φ (fun _ _ => mul_comm ..)
  rw [pair,move_pair,move_move,move_move,l,r,move_id]

def sectionPt [IsLocalRing R] (x : q X R) (y : q Y R) : q H.E R :=
  move (eval (U.pick x)) (Z U v A y)

lemma sectionPt_move [IsLocalRing R] [IsLocalRing S] (φ : R →ₐ[k] S) (x : q X R) (y : q Y R) :
    sectionPt U v A (move φ x) (move φ y) = move φ (sectionPt U v A x y) := by
  unfold sectionPt
  rw [move_move,comp_eval,← move_move,← Z_move]
  obtain ⟨χ,h,h'⟩ := U.overlap (show move (U.pick (move φ x)) U.x =
    move (φ.comp (U.pick x)) U.x by rw [← move_move,U.pick_x,U.pick_x])
  simpa only [move_move,eval_tensor,h,h'] using
    congrArg (move (eval χ)) (Z_agree U v A (move φ y))

include A in
lemma section_exists (hv : G.IsVector) : ∃ s, s ≫ H.p = 𝟙 _ := by
  obtain ⟨C,D,_,_,_,_,⟨U⟩⟩ := Cover.exists x₀
  obtain ⟨ι,_,⟨v⟩⟩ := hv
  obtain ⟨s,hs⟩ := yoneda (fun z =>
    sectionPt U v A ((SFT.fst _ _).pt z) ((SFT.snd _ _).pt z)) (by
      intros; rw [pt_move,pt_move,sectionPt_move])
  refine ⟨s, ext _ _ ?_⟩
  intros
  rw [SFT.pt_comp,hs,sectionPt,pt_move,show H.p.pt _ = _ from hZ U v A _,
    eval_pair,U.pick_x,SFT.pairPt_fst_snd,SFT.pt_id]

end ProductTorsor

open ProductTorsor

namespace Code

public lemma Split.interpolate {c : G.Code X} (h : c.Split) (x : X.ratPt)
    (t : G.pt (Sp.pt (.id k))) :
    ∃ r : G.Cochain X, r.d = c ∧ r.val x = t := by
  obtain ⟨r,rfl⟩ := h
  let f := X.toBase ≫ G.alg.sectionEquiv (G.rawEquiv _ (t - r.val x))
  exact ⟨r + .ofHom f, by simp, by simp [f,run]⟩

/-- Splitting a vector code over a product. -/
public lemma split_product [IsProper X.π] [IsProper Y.π] [IsIntegral X.X] [IsIntegral Y.X]
    {c : G.Code (X.prod Y)} (hv : G.IsVector) (hc : c.ZLT)
    (x : SFT.base (Sp k) ⟶ X) (y : SFT.base (Sp k) ⟶ Y)
    (h : (c.pull (SFT.pair (𝟙 X) (X.toBase ≫ y))).Split)
    (h' : (c.pull (SFT.pair (Y.toBase ≫ x) (𝟙 Y))).Split) : c.Split := by
  let x₀ : X.ratPt := x.pt (SFT.basePt _)
  let y₀ : Y.ratPt := y.pt (SFT.basePt _)
  obtain ⟨_,h,e⟩ := h.interpolate x₀ 0
  obtain ⟨_,h',e'⟩ := h'.interpolate y₀ 0
  obtain ⟨H,⟨r⟩⟩ := hc.exists_rep
  obtain ⟨a,ha,rfl⟩ := r.exists_lift _ h
  obtain ⟨b,hb,rfl⟩ := r.exists_lift _ h'
  have ax : Nonempty (Axes H x₀ y₀) := by
    refine ⟨⟨a,b,?_,?_,r.ext_pt ?_ (e.trans e'.symm)⟩⟩
    · intro _ _ _ t
      rw [← SFT.pt_comp,ha,SFT.pair_pt,SFT.pt_id,SFT.pt_comp,← pt_move]
      congr 2
      exact Subsingleton.elim ..
    · intro _ _ _ t
      rw [← SFT.pt_comp,hb,SFT.pair_pt,SFT.pt_id,SFT.pt_comp,← pt_move]
      congr 2
      exact Subsingleton.elim ..
    · rw [← SFT.pt_comp,ha,← SFT.pt_comp b,hb]
      simp [x₀,y₀]
      congr 2 <;> exact Subsingleton.elim ..
  obtain ⟨A⟩ := ax
  obtain ⟨s,hs⟩ := section_exists A hv
  simpa using r.split_pull s hs

variable {A : AGp (Sp k)} {c : G.Code A.alg}

public lemma split_defect (hA : A.AbVar) (hv : G.IsVector) (hc : c.ZLT) : c.defect.Split := by
  have := hA.proper
  have := hA.toGood.integral_domain
  obtain ⟨T,⟨r⟩⟩ := hc.exists_rep
  have : IsAffine (SFT.base (Sp k)).X := inferInstanceAs (IsAffine (Sp k))
  obtain ⟨s,hs⟩ := T.exists_lift hv A.zeroHom
  let z := A.alg.toBase ≫ A.zeroHom
  have hz : (-(c.pull z)).Split := by
    simpa only [pull_comp] using ((r.split_pull s hs).pull A.alg.toBase).neg
  apply split_product hv hc.defect A.zeroHom A.zeroHom
  · refine (congrArg Split ?_).mp hz
    ext1
    simp [defect,z]
  · refine (congrArg Split ?_).mp hz
    ext1
    simp [defect,z]

/-- A Zariski locally trivial vector torsor over an AV, with a
chosen point above zero, can be made an extension. -/
public lemma exists_vector_ext (hA : A.AbVar) (hv : G.IsVector) (hc : c.ZLT)
    (t : G.pt (Sp.pt (.id k))) :
    ∃ (E : AGp (Sp k)) (i : G ⟶ E) (p : E ⟶ A) (r : c.ExtRep i p), r.val 0 = t := by
  obtain ⟨b,hb,h⟩ := (split_defect hA hv hc).interpolate (A.duo 0 0) (-t)
  have := hv.goodAffine.2
  have := isAffine_of_isAffineHom G.alg.π
  obtain ⟨E,i,p,r,hr⟩ := (law hA hb).exists_extRep hc
  exact ⟨E,i,p,r,by rw [hr.zero,Cochain.binary,h,neg_neg]⟩

end Code

end OAI.NumberTheory.Transcendence.AGp
