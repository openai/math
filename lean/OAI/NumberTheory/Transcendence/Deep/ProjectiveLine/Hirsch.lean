module

public import OAI.NumberTheory.Transcendence.Deep.Et.Cup
public import OAI.NumberTheory.Transcendence.Deep.Et.Detect
public import OAI.NumberTheory.Transcendence.Deep.PBC.Constant
public import OAI.NumberTheory.Transcendence.Geo.Topos.ScalarPairing
public import OAI.NumberTheory.Transcendence.Geo.Topos.ToStalk
public import OAI.NumberTheory.Transcendence.Geo.Topos.SkySplit

/-!
# Leray-Hirsch

Constant coefficients in a torsion ring. Given a complex K and a map
`k : K → RΓ(X)`, and `f : X → S`, get a Leray-Hirsch type map
`H(S,K) → H(X)`, linear over `H(S)`. For proper f this map is
bijective if k is a quasi-isomorphism on geometric fibers.
From this derive

* a slant-product tool for proper schemes over algebraically closed
  fields;
* a local-global criterion for 1 and c to split the cohomology
  O(1)-style.

No flatness of K is needed for the Leray-Hirsch type result.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Et

universe u

open CxSh

attribute [local irreducible] CxSh.god CxSh.Arrow.rg CxSh.Hom.rg

variable {X S X' S' : Scheme.{0}}
variable {K : Cx} {L : Cx} {M : Cx}
variable {R : Type u} [CommRing R] {i j m : ℤ}

namespace Hirsch

section
variable (X)

abbrev coeH (K : Cx) (i : ℤ) := (const (EtSite X) K).Rsections.H i

def constant : K.H i →+ coeH X K i :=
  (constRUnit _ _).H i

def pushK (a : K ⟶ₖ L) : coeH X K i →+ coeH X L i :=
  (Hom.const _ a).rg.H i

lemma pushK_constant (a : K ⟶ₖ L) (x : K.H i) :
    pushK X a (constant X x) = constant X (a.H i x) := by
  rw [pushK, constant, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    constRUnit_hom, Cx.Hom.comp_H]
  rfl

lemma pushK_comp (a : K ⟶ₖ L) (b : L ⟶ₖ M) (x : coeH X K i) :
    pushK X b (pushK X a x) = pushK X (b.comp a) x := by
  rw [pushK, pushK, pushK, Hom.const_comp, Hom.rg_comp, Cx.Hom.comp_H]
  rfl

lemma pushK_id (x : coeH X K i) : pushK X (.id K) x = x := by
  simp [pushK]

lemma pushK_zero (x : coeH X K i) : pushK X (0 : K ⟶ₖ L) x = 0 := by
  simp [pushK]

lemma pushK_add (a b : K ⟶ₖ L) (x : coeH X K i) :
    pushK X (a + b) x = pushK X a x + pushK X b x := by
  simp [pushK, Hom.const_add, Hom.rg_add]

open Cx.prod in
lemma bijective_join (i : ℤ) :
    Function.Bijective (fun x : coeH X K i × coeH X L i =>
      pushK X (inl _ _) x.1 + pushK X (inr _ _) x.2) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨fun y => (pushK X (π₁ _ _) y, pushK X (π₂ _ _) y), ?_, ?_⟩
  · intro x
    simp [pushK_comp, inl, inr, pushK_id, pushK_zero]
  · intro x
    dsimp only
    rw [pushK_comp, pushK_comp, ← pushK_add, show _ + _ = Cx.Hom.id _ from ?_, pushK_id]
    ext <;> simp

variable {X}

lemma qiso_constant (hk : K.BoundedBelow) {p : X.GeomPt} (hp : (EtSite X).IsCenter p) :
    (constRUnit (EtSite X) K).Qiso :=
  ((const (EtSite X) K).god.globalEval_qiso hp).cancel_left
    (by
      have e : ((const (EtSite X) K).god.globalEval p).comp (constRUnit (EtSite X) K) =
          (const (EtSite X) K).augment.app p := Cx.Hom.ext fun _ _ => rfl
      rw [e]
      exact (const (EtSite X) K).augment_qiso (hk.const _) p)

def act [K.Scalar R] (h : i+j=m) :
    cohom R X i →+ coeH X K j →+ coeH X K m :=
  (scalarPair R (const (EtSite X) K)).rg.H h

lemma pushK_act [K.Scalar R] [L.Scalar R]
    (a : K ⟶ₖ L) (ha : a.Linear R) (h : i+j=m) (x : cohom R X i) (y : coeH X K j) :
    pushK X a (act h x y) = act h x (pushK X a y) := by
  have m := (show (Hom.const (EtSite X) a).Linear R from fun _ => ha)
    |>.maps_scalarPair.rg.H h x y
  rwa [Hom.rg_id, Cx.Hom.id_H, AddMonoidHom.id_apply] at m

def one (R : Type*) [CommRing R] (i : ℤ) : (Cx.single i R).H i :=
  (Cx.single.HEquiv i R).symm 1

lemma act_bijective (R : Type*) [CommRing R] (X : Scheme.{0}) (h : i+j=m) :
    Function.Bijective
      (fun x : cohom R X i => act h x (constant X (one R j))) :=
  scalarPair_bijective ..

lemma scalarPair_coeff :
    scalarPair R (coeff R X) = coeffCupMul X R :=
  scalarPair_self R

end

/-! ## The Leray-Hirsch map -/

section

variable (f : X ⟶ S) (k : K ⟶ₖ cochain R X)

def alpha :
    (const (EtSite S) K).Hom ((EtSite.map f).Rpush (coeff R X)) :=
  constCounit _ |>.comp (.const _ (((EtSite.map f).globalToPush _).comp k))

def beta : (const (EtSite S) K).Arrow (coeff R X).god :=
  ((EtSite.map f).Rcounit _).comp (alpha f k).arrow

lemma alpha_app (p : S.GeomPt) :
    (alpha f k).app p = ((EtSite.map f).toStalk _ p).comp k := rfl

lemma beta_app (p : X.GeomPt) :
    (beta f k).app p = ((coeff R X).god.globalEval p).comp k := by
  rw [← (EtSite.map f).Rcounit_toStalk]
  rfl

lemma beta_linear [K.Scalar R] (hk : k.Linear R) :
    (beta f k).Linear R := by
  intro p
  rw [beta_app]
  exact ((coeff R X).god.globalEval_linear p).comp hk

lemma beta_unit :
    (beta f k).rg.comp (constRUnit _ K) =
      (coeff R X).god.intoRsections.comp k := by
  rw [constRUnit, ← Cx.Hom.comp_assoc, ← Arrow.intoRsections, Cx.Hom.comp_assoc]
  congr 1
  exact Cx.Hom.ext fun i x => section_ext fun p _ =>
    congrArg (fun u => u.f i x) (beta_app f k p)

/-- Leray-Hirsch operation. -/
def send (i : ℤ) : coeH S K i →+ cohom R X i :=
  (AddEquiv.ofBijective _
    (((coeff R X).augment_qiso (coeff_isGE R X).boundedBelow).rg i)).symm.toAddMonoidHom.comp
      ((beta f k).rg.H i)

lemma send_eq (x : coeH S K i) (y) :
    send f k i x = y ↔
      (beta f k).rg.H i x = (coeff R X).augment.rg.H i y :=
  (AddEquiv.ofBijective _
    (((coeff R X).augment_qiso (coeff_isGE R X).boundedBelow).rg i)).symm_apply_eq

lemma send_constant (x : K.H i) :
    send f k i (constant S x) = k.H i x := by
  rw [send_eq, constant, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    beta_unit, Cx.Hom.comp_H, (coeff R X).augment_rg_H (coeff_isGE R X).boundedBelow]
  rfl

lemma aug_cupH (h : i+j=m) (x : cohom R X i) (y : cohom R X j) :
    (coeff R X).augment.rg.H m (cupH h x y) =
      (scalarPair R (coeff R X).god).rg.H h x ((coeff R X).augment.rg.H j y) := by
  have a := ((coeff R X).augment_linear (K := R)).maps_scalarPair.rg.H h x y
  rw [Hom.rg_id, Cx.Hom.id_H, AddMonoidHom.id_apply, scalarPair_coeff] at a
  exact a

lemma send_act [K.Scalar R] (hk : k.Linear R) (h : i+j=m)
    (x : cohom R S i) (y : coeH S K j) :
    send f k m (act h x y) = cupH h (pullH R f i x) (send f k j y) := by
  have t := (beta_linear f k hk).maps_scalarPair.rg.H h x y
  rw [show (beta f k).base = EtSite.map f from Geom.id_comp _] at t
  rw [send_eq, aug_cupH, ← (send_eq f k y _).mp rfl]
  exact t

lemma bijective_send_of_stalk
    (h : ∀ (p : S.GeomPt), [IsAlgClosed p.Ω] →
      (((EtSite.map f).toStalk _ p).comp k).Qiso) (i : ℤ) :
    Function.Bijective (send f k i) := by
  have a : (alpha f k).Qiso := Hom.qiso_of_algClosed _ (by intro p _; exact h p)
  have b : (beta f k).rg.Qiso := by
    rw [beta, Arrow.rg_comp, Hom.rg_arrow]
    exact ((EtSite.map f).Rcounit_rg_qiso (coeff_isGE R X).boundedBelow).comp a.rg
  exact (AddEquiv.ofBijective _
    (((coeff R X).augment_qiso (coeff_isGE R X).boundedBelow).rg i)).symm.bijective.comp (b i)

end


section

variable [EtProperBaseChange.{u}]
    {f : X ⟶ S} [IsProper f] {g : X' ⟶ S'} {l : X' ⟶ X} {r : S' ⟶ S}

lemma stalk_test (t : IsAddTorsion R) (sq : IsPullback l g f r)
    (k : K ⟶ₖ cochain R X) (p : S'.GeomPt) :
    (((EtSite.map g).toStalk _ p).comp ((pull R l).comp k)).Qiso ↔
    (((EtSite.map f).toStalk _ (p.push r)).comp k).Qiso := by
  rw [pull, ← Cx.Hom.comp_assoc, ← Arrow.toStalk _ (EtSite.cart sq), Cx.Hom.comp_assoc]
  have e := EtProperBaseChange.bc_const sq t p
  exact ⟨e.cancel_left, e.comp⟩

/-- Over a base with field-like center property (e.g., spectrum of
an algebraically closed field), base change gives the special
Leray-Hirsch isomorphism with K the cochains on X. -/
lemma bijective_send_pull (t : IsAddTorsion R) (sq : IsPullback l g f r)
    (h : ∀ p, (EtSite S).IsCenter p) (i : ℤ) :
    Function.Bijective (send g (pull R l) i) := by
  refine bijective_send_of_stalk _ _ (fun p _ => ?_) i
  have := stalk_test t sq (.id _) p
  rw [Cx.Hom.comp_id, Cx.Hom.comp_id] at this
  exact this.mpr ((EtSite.map f).toStalk_qiso _ (h _))

/-- Detect one factor in an external-product relation using a
slant functional. The two outputs need only be 1 and 0. -/
lemma slant_detect (t : IsAddTorsion R) (sq : IsPullback l g f r)
    (hs : ∀ p, (EtSite S).IsCenter p)
    {i' j' : ℤ} (h : i+j=m) (h' : i'+j'=m)
    (a : cohom R S' i) (b : cohom R S' i')
    (x : cohom R X j) (y : cohom R X j')
    (τ : cochain R X ⟶ₖ Cx.single j R) (hτ : τ.Linear R)
    (hx : τ.H j x = one R j) (hy : τ.H j' y = 0)
    (e : cupH h (pullH R g i a) (pullH R l j x) =
      cupH h' (pullH R g i' b) (pullH R l j' y)) :
    a = 0 := by
  have e' : act h a (constant S' x) = act h' b (constant S' y) := by
    apply (bijective_send_pull t sq hs m).1
    rw [send_act _ _ (pull_linear R R l), send_constant,
      send_act _ _ (pull_linear R R l), send_constant]
    exact e
  have E := congrArg (pushK S' τ) e'
  rw [pushK_act _ hτ, pushK_act _ hτ, pushK_constant, pushK_constant, hx, hy,
    map_zero, map_zero] at E
  exact (act_bijective R S' h).1 (E.trans (by simp))

/-- Fiberwise test. -/
lemma bijective_send_of_fiber (t : IsAddTorsion R)
    (k : K ⟶ₖ cochain R X)
    (h : ∀ {L : Type} [Field L] [IsAlgClosed L] (z : Sp L ⟶ S),
      ∃ (X' : Scheme.{0}) (g : X' ⟶ Sp L) (l : X' ⟶ X),
        IsPullback l g f z ∧ ((pull R l).comp k).Qiso)
    (i : ℤ) :
    Function.Bijective (send f k i) := by
  refine bijective_send_of_stalk f k (fun p hΩ => ?_) i
  obtain ⟨Y,g,l,sq,hq⟩ := h p.hom
  let v : p.Lift p.hom := ⟨𝟙 _,Category.id_comp _⟩
  have e := stalk_test t sq k v.up
  rw [v.push_up] at e
  exact e.mp (((EtSite.map g).toStalk_qiso _ (isStrictCenter_field _).etCenter).comp hq)

end

end Hirsch

/-- Cohomology splits freely over the base, on 1 and c. -/
def LineSplit {d : ℤ} (f : X ⟶ S) (c : cohom R X d) : Prop :=
  ∀ ⦃i j : ℤ⦄ (h : j+d=i),
    Function.Bijective (fun v : cohom R S i × cohom R S j =>
      pullH R f i v.1 + cupH h (pullH R f j v.2) c)

namespace Hirsch

variable {d : ℤ}

set_option backward.isDefEq.respectTransparency false in
lemma realize_one [K.Scalar R] (x : K.H d) :
    ∃ k : Cx.single d R ⟶ₖ K, k.Linear R ∧ k.H d (one R d) = x := by
  obtain ⟨a,ha,rfl⟩ := Cx.cl_surj x
  let p : R →+ K.E d := .mk' (fun r => r • a) (fun _ _ => add_smul _ _ _)
  refine ⟨Cx.single.desc p (fun _ => ha.smul _),
    AbSh.single.semilinear_desc (σ := RingHom.id R) _ (fun _ _ => mul_smul _ _ _), ?_⟩
  rw [one, Cx.single.HEquiv_symm_apply, Cx.Hom.H_cl _ (Cx.single.cycle _),
    Cx.single.desc_f, AddMonoidHom.comp_apply, Cx.single.val_mk]
  exact congrArg K.cl (one_smul R _)

abbrev basisTwo (R : Type*) [CommRing R] (d : ℤ) :=
  (Cx.single 0 R).prod (Cx.single d R)

lemma basisTwo_bounded : (basisTwo R d).BoundedBelow :=
  ⟨min 0 d, fun _ h => ⟨fun _ _ => Cx.prod.ext
    ((Cx.single.isGE _ (lt_min_iff.mp h).1).elim _ _)
    ((Cx.single.isGE _ (lt_min_iff.mp h).2).elim _ _)⟩⟩

open Cx.prod

structure IsFrame (c : cohom R X d) (k : basisTwo R d ⟶ₖ cochain R X) : Prop where
  linear : k.Linear R
  unit : k.comp (inl _ _) = augMap X R
  gen : (k.comp (inr _ _)).H d (one R d) = c

lemma exists_frame (c : cohom R X d) : ∃ k, IsFrame c k := by
  obtain ⟨v,hv,ev⟩ := realize_one (R := R) c
  refine ⟨(augMap X R).comp (π₁ _ _) + v.comp (π₂ _ _),
    ((augMap_linear X R R).comp linear_π₁).add (hv.comp linear_π₂), ?_, ?_⟩
  · simp [Cx.Hom.add_comp, Cx.Hom.comp_assoc, inl]
  · simpa [Cx.Hom.add_comp, Cx.Hom.comp_assoc, inr] using ev

variable {c : cohom R X d} {k : basisTwo R d ⟶ₖ cochain R X}

lemma IsFrame.pull_frame (hk : IsFrame c k) (l : X' ⟶ X) :
    IsFrame (pullH R l d c) ((pull R l).comp k) := by
  refine ⟨(pull_linear R R l).comp hk.linear, ?_, ?_⟩
  · rw [Cx.Hom.comp_assoc, hk.unit, pull_augMap]
  · rw [Cx.Hom.comp_assoc, Cx.Hom.comp_H, AddMonoidHom.comp_apply, hk.gen]
    rfl

lemma IsFrame.bijective_iff (hk : IsFrame c k) (f : X ⟶ S) :
    LineSplit f c ↔ ∀ i, Function.Bijective (send f k i) := by
  have u {i j : ℤ} (h : j+d=i) :
      Function.Bijective (send f k i) ↔
      Function.Bijective (fun v : cohom R S i × cohom R S j =>
        pullH R f i v.1 + cupH h (pullH R f j v.2) c) := by
    let join (v : cohom R S i × cohom R S j) : coeH S (basisTwo R d) i :=
      pushK S (inl _ _) (act (add_zero i) v.1 (constant S (one R 0))) +
        pushK S (inr _ _) (act h v.2 (constant S (one R d)))
    have hj : Function.Bijective join :=
      (bijective_join S i).comp
        ((act_bijective R S (add_zero i)).prodMap (act_bijective R S h))
    refine (hj.of_comp_iff _).symm.trans ?_
    apply iff_of_eq
    apply congrArg Function.Bijective
    funext v
    rw [Function.comp_apply]
    dsimp only [join]
    rw [map_add,
      pushK_act _ linear_inl, pushK_act _ linear_inr, pushK_constant, pushK_constant,
      send_act _ _ hk.linear, send_act _ _ hk.linear, send_constant, send_constant]
    simp only [← AddMonoidHom.comp_apply (k.H _), ← Cx.Hom.comp_H, hk.unit, hk.gen]
    exact congrArg (· + _) (weightPair_one (EtSite X) R 0 i _)
  exact ⟨fun h i => (u (sub_add_cancel i d)).mpr (h _), fun h _ _ e => (u e).mp (h _)⟩

lemma IsFrame.qiso (hk : IsFrame c k) (f : X ⟶ S)
    {p : S.GeomPt} (hp : (EtSite S).IsCenter p)
    (h : LineSplit f c) : k.Qiso := by
  intro i
  have e : ⇑(k.H i) = (send f k i) ∘ constant S := funext fun _ => (send_constant f k _).symm
  rw [e]
  exact ((hk.bijective_iff f).mp h i).comp (qiso_constant basisTwo_bounded hp i)

end Hirsch

open Hirsch

/-- Test the splitting statement on geometric fibers. -/
lemma LineSplit.of_fiber [EtProperBaseChange.{u}]
    {d : ℤ} (f : X ⟶ S) [IsProper f] (t : IsAddTorsion R)
    (c : cohom R X d)
    (h : ∀ {L : Type} [Field L] [IsAlgClosed L] (z : Sp L ⟶ S),
      ∃ (X' : Scheme.{0}) (g : X' ⟶ Sp L) (l : X' ⟶ X),
        IsPullback l g f z ∧ LineSplit g (pullH R l d c)) :
    LineSplit f c := by
  obtain ⟨k,hk⟩ := exists_frame c
  refine (hk.bijective_iff f).mpr (bijective_send_of_fiber t k ?_)
  intro L _ _ z
  obtain ⟨X',g,l,sq,sp⟩ := h z
  let p := OAI.NumberTheory.Transcendence.OverPoint.ofPoint (default : Sp L)
  exact ⟨X',g,l,sq,(hk.pull_frame l).qiso g (isStrictCenter_field p.center).etCenter sp⟩

namespace Hirsch

/-! ## A primitive detection criterion -/

variable {F : Type u} [Field F] {d : ℤ}

lemma dual_one [K.Scalar F] (x : K.H d) (hx : x ≠ 0) :
    ∃ τ : K ⟶ₖ Cx.single d F, τ.Linear F ∧ τ.H d x = one F d := by
  obtain ⟨a,ha,rfl⟩ := Cx.cl_surj x
  let p : Submodule F (K.E d) :=
    { carrier := {v | K.Bdry v}
      zero_mem' := Cx.bdry_zero
      add_mem' := Cx.Bdry.add
      smul_mem' := Cx.Bdry.smul }
  have h : p.mkQ a ≠ 0 :=
    fun w => hx ((Cx.cl_eq_zero ha).mpr ((Submodule.Quotient.mk_eq_zero p).mp w))
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one F h
  let g := f.comp p.mkQ
  have hz : ∀ b, K.Bdry b → g.toAddMonoidHom b = 0 :=
    fun _ hb => (congrArg f ((Submodule.Quotient.mk_eq_zero p).mpr hb)).trans (map_zero _)
  refine ⟨Cx.single.lift _ hz, AbSh.single.semilinear_lift (σ := RingHom.id F)
    hz (fun r b => g.map_smul r b), ?_⟩
  rw [Cx.Hom.H_cl _ ha, Cx.single.lift_f, AddMonoidHom.comp_apply, one,
    Cx.single.HEquiv_symm_apply, show g.toAddMonoidHom a = 1 from hf]

lemma dual_on_cup (f : X ⟶ S) (c : cohom F X d)
    (τ : cochain F X ⟶ₖ Cx.single d F)
    (hτ : τ.Linear F) (ht : τ.H d c = one F d)
    {p : S.GeomPt} (hp : (EtSite S).IsCenter p)
    (h : j+d=i) :
    Function.Bijective
      (fun a => τ.H i (cupH h (pullH F f j a) c)) := by
  have hs : Function.Bijective (constant (K := Cx.single 0 F) (i := j) S) :=
    qiso_constant ⟨0,Cx.single.isGE⟩ hp j
  rw [← hs.of_comp_iff]
  by_cases hj : j = 0
  · subst j
    obtain rfl : d = i := by omega
    rw [← (Cx.single.HEquiv 0 F).symm.bijective.of_comp_iff]
    refine Function.Bijective.of_comp_iff' (Cx.single.HEquiv d F).bijective _ |>.mp ?_
    suffices ∀ r : F, Cx.single.HEquiv d F (τ.H d
        (cupH (zero_add d) (pullH F f 0 (constClass S r)) c)) = r by
      exact ⟨fun x y h => (this x).symm.trans (h.trans (this y)), fun y => ⟨y,this y⟩⟩
    intro r
    have m := scalarPair_weighted F (coeff F X) r d c
    rw [scalarPair_coeff] at m
    rw [pullH_constClass, show cupH _ (constClass X r) c = r • c from m,
      hτ.H_smul, ht, one, Cx.single.HEquiv_smul, AddEquiv.apply_symm_apply,
      smul_eq_mul, mul_one]
  · have := Cx.single.subsingleton (A := F) hj
    have := Cx.single.subsingleton (A := F) (show i ≠ d by omega)
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨0,Subsingleton.elim _ _⟩⟩

/-- Criterion for splitting over a centered base: primitive classes are
detected by a functional normalized at c. We may assume *any* such
functional is given at chain level. -/
lemma primitive_split (f : X ⟶ S) (c : cohom F X d)
    {p : S.GeomPt} (hp : (EtSite S).IsCenter p) (hc : c ≠ 0)
    (s : S ⟶ X) (hs : s ≫ f = 𝟙 _) (hz : pullH F s d c = 0)
    (det : ∀ τ : cochain F X ⟶ₖ Cx.single d F,
      τ.Linear F → τ.H d c = one F d →
      ∀ i (x : cohom F X i), pullH F s i x = 0 → τ.H i x = 0 → x = 0) :
    LineSplit f c := by
  obtain ⟨τ,hτ,ht⟩ := dual_one (F := F) c hc
  intro i j h
  let pair (u : cohom F S i × cohom F S j) :=
    pullH F f i u.1 + cupH h (pullH F f j u.2) c
  have first (u) : pullH F s i (pair u) = u.1 := by
    unfold pair
    rw [map_add, pullH_cupH, hz, map_zero, add_zero, ← LinearMap.comp_apply,
      ← pullH_comp, hs, pullH_id]
    rfl
  have e := dual_on_cup f c τ hτ ht hp h
  change Function.Bijective pair
  constructor
  · rintro ⟨a,b⟩ ⟨a',b'⟩ w
    obtain rfl : a = a' :=
      (first (a,b)).symm.trans ((congrArg _ w).trans (first (a',b')))
    exact Prod.ext rfl (e.1 (congrArg _ (add_left_cancel w)))
  · intro x
    let a := pullH F s i x
    obtain ⟨b,hb⟩ := e.2 (τ.H i x - τ.H i (pullH F f i a))
    refine ⟨(a,b), sub_eq_zero.mp (det τ hτ ht _ _ ?_ ?_)⟩
    · rw [map_sub, first]; exact sub_self _
    · dsimp only [pair]
      dsimp only at hb
      rw [map_sub, map_add, hb, add_sub_cancel, sub_self]

end Hirsch

namespace LineSplit
variable {d : ℤ} {f : X ⟶ S} {c : cohom R X d}

lemma cup_injective (h : LineSplit f c) (g : i+d=j) :
    Function.Injective (fun x => cupH g (pullH R f i x) c) :=
  fun x y w => congrArg Prod.snd
    ((h g).1 (a₁ := (0,x)) (a₂ := (0,y)) (congrArg (pullH R f j 0 + ·) w))

lemma descent (h : LineSplit f c) {f' : X' ⟶ S'} {c' : cohom R X' d}
    (h' : LineSplit f' c')
    (l : X' ⟶ X) (r : S' ⟶ S) (sq : l ≫ f = f' ≫ r) (hc : pullH R l d c = c')
    (g : i+d=j) (x : cohom R X j) (y : cohom R S' i)
    (e : pullH R l j x = cupH g (pullH R f' i y) c') :
    ∃ z, pullH R r i z = y := by
  obtain ⟨⟨a,b⟩,rfl⟩ := (h g).2 x
  refine ⟨b, congrArg Prod.snd
    ((h' g).1 (a₁ := (pullH R r j a, pullH R r i b)) (a₂ := (0,y)) ?_)⟩
  dsimp only at e ⊢
  rw [map_add, pullH_cupH, hc] at e
  rw [map_zero, zero_add, ← e]
  simp only [← LinearMap.comp_apply, ← pullH_comp, sq]

end LineSplit

end OAI.NumberTheory.Transcendence.Et
