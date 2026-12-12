module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Varieties.LocallyClosed
import OAI.NumberTheory.Transcendence.Geo.Proj.Projective
import OAI.NumberTheory.Transcendence.Geo.Smooth.Reduced
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant

/-! # Products of varieties -/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Varieties

variable {k : Type} [Field k]

-- Reusing the private lemma in Two/Transfers/Cycles/OperationProof.

lemma red_prod [PerfectField k] (X : SchFT k) [AlgebraicGeometry.IsReduced X.X]
    {Z : Scheme} [AlgebraicGeometry.IsReduced Z] (u : Z ⟶ Sp k) :
    AlgebraicGeometry.IsReduced (pullback X.π u) := by
  have := LocallyOfFiniteType.isLocallyNoetherian X.π
  let U := X.π.smoothLocus
  have : IsDominant U.ι := Opens.isDominant_ι X.π.dense_smoothLocus_of_perfectField
  have := IsSchemeTheoreticallyDominant.of_isDominant U.ι
  have hs : Smooth (U.ι ≫ X.π) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq]
    exact top_unique fun x _ => x.prop
  let i := pullback.snd U.ι (pullback.fst X.π u)
  have : Smooth (i ≫ pullback.snd X.π u) := MorphismProperty.of_isPullback
    ((IsPullback.of_hasPullback _ _).paste_vert (IsPullback.of_hasPullback _ _)) hs
  have := Smooth.isReduced (i ≫ pullback.snd X.π u)
  exact IsSchemeTheoreticallyDominant.isReduced i

variable {X Y Z W : Type} [Var X] [Var Y] [Var Z] [Var W]

section Product

theorem prod_qp (X Y : Type) [Var X] [Var Y] :
    IsQuasiProjective ((model X).prod (model Y)).π := by
  change IsQuasiProjective (pullback.fst _ _ ≫ _)
  infer_instance

instance : Var (X × Y) where
  model := (model X).prod (model Y)
  qp := prod_qp X Y
  red := red_prod _ _
  rat := (rat.prodCongr rat).trans (SFT.prodPtEquiv _ _ _).symm

lemma model_prod : model (X × Y) = (model X).prod (model Y) := rfl

lemma rat_prod (x : X × Y) : rat x = SFT.pairPt (rat x.1) (rat x.2) := rfl

@[fun_prop] theorem regular_fst : Regular (fun x : X × Y => x.1) :=
  ⟨SFT.fst .., fun _ => SFT.fst_pairPt ..⟩

@[fun_prop] theorem regular_snd : Regular (fun x : X × Y => x.2) :=
  ⟨SFT.snd .., fun _ => SFT.snd_pairPt ..⟩

@[fun_prop] theorem Regular.pair {f : X → Y} {g : X → Z} (hf : Regular f) (hg : Regular g) :
    Regular (fun x => (f x, g x)) :=
  ⟨SFT.pair hf.arrow hg.arrow, fun _ => by
    rw [SFT.pair_pt, hf.arrow_rat, hg.arrow_rat]; rfl⟩

theorem Regular.fst {f : X → Y × Z} (hf : Regular f) : Regular (fun x => (f x).1) :=
  regular_fst.comp hf

theorem Regular.snd {f : X → Y × Z} (hf : Regular f) : Regular (fun x => (f x).2) :=
  regular_snd.comp hf

@[fun_prop] theorem regular_swap : Regular (fun x : X × Y => x.swap) :=
  regular_snd.pair regular_fst

namespace RegHom

def fst : RegHom (X × Y) X := ⟨_, regular_fst⟩

def snd : RegHom (X × Y) Y := ⟨_, regular_snd⟩

def pair (f : RegHom X Y) (g : RegHom X Z) : RegHom X (Y × Z) :=
  ⟨_, f.regular.pair g.regular⟩

def prodMap (f : RegHom X Z) (g : RegHom Y W) : RegHom (X × Y) (Z × W) :=
  pair (f.comp fst) (g.comp snd)

@[simp] lemma fst_apply (x : X × Y) : fst x = x.1 := rfl
@[simp] lemma snd_apply (x : X × Y) : snd x = x.2 := rfl
@[simp] lemma pair_apply (f : RegHom X Y) (g : RegHom X Z) (x : X) :
    pair f g x = (f x, g x) := rfl
@[simp] lemma prodMap_apply (f : RegHom X Z) (g : RegHom Y W) (x : X × Y) :
    prodMap f g x = (f x.1, g x.2) := rfl

@[simp] lemma fst_comp_pair (f : RegHom X Y) (g : RegHom X Z) : fst.comp (pair f g) = f := rfl
@[simp] lemma snd_comp_pair (f : RegHom X Y) (g : RegHom X Z) : snd.comp (pair f g) = g := rfl

lemma fst_arrow : (fst (X := X) (Y := Y)).arrow = SFT.fst .. :=
  Regular.arrow_eq _ _ fun _ => SFT.fst_pairPt ..

lemma snd_arrow : (snd (X := X) (Y := Y)).arrow = SFT.snd .. :=
  Regular.arrow_eq _ _ fun _ => SFT.snd_pairPt ..

lemma pair_arrow (f : RegHom X Y) (g : RegHom X Z) :
    (pair f g).arrow = SFT.pair f.arrow g.arrow :=
  Regular.arrow_eq _ _ fun _ => by rw [SFT.pair_pt, arrow_rat, arrow_rat]; rfl

lemma prodMap_arrow (f : RegHom X Z) (g : RegHom Y W) :
    (prodMap f g).arrow = SFT.prodMap f.arrow g.arrow := by
  rw [prodMap, pair_arrow, comp_arrow, comp_arrow, fst_arrow, snd_arrow]
  rfl

lemma fst_hom : (fst (X := X) (Y := Y)).hom = pullback.fst (model X).π (model Y).π :=
  congrArg SFT.Hom.hom fst_arrow

lemma snd_hom : (snd (X := X) (Y := Y)).hom = pullback.snd (model X).π (model Y).π :=
  congrArg SFT.Hom.hom snd_arrow

lemma prod_isPullback : IsPullback fst.hom snd.hom (model X).π (model Y).π := by
  rw [fst_hom, snd_hom]
  exact IsPullback.of_hasPullback ..

end RegHom

namespace RegEquiv

def prodCongr (e : RegEquiv X Z) (f : RegEquiv Y W) : RegEquiv (X × Y) (Z × W) where
  toEquiv := e.toEquiv.prodCongr f.toEquiv
  regular' := (e.regular.comp regular_fst).pair (f.regular.comp regular_snd)
  regular_inv' := (e.symm.regular.comp regular_fst).pair (f.symm.regular.comp regular_snd)

@[simp] lemma prodCongr_apply (e : RegEquiv X Z) (f : RegEquiv Y W) (x : X × Y) :
    prodCongr e f x = (e x.1, f x.2) := rfl

@[simp] lemma symm_prodCongr (e : RegEquiv X Z) (f : RegEquiv Y W) :
    (prodCongr e f).symm = prodCongr e.symm f.symm := rfl

variable (X Y Z)

def prodComm : RegEquiv (X × Y) (Y × X) := ⟨.prodComm .., regular_swap, regular_swap⟩

@[simp] lemma prodComm_apply (x : X × Y) : prodComm X Y x = x.swap := rfl
@[simp] lemma symm_prodComm : (prodComm X Y).symm = prodComm Y X := rfl

def prodAssoc : RegEquiv ((X × Y) × Z) (X × Y × Z) where
  toEquiv := .prodAssoc ..
  regular' := regular_fst.fst.pair (regular_fst.snd.pair regular_snd)
  regular_inv' := (regular_fst.pair regular_snd.fst).pair regular_snd.snd

@[simp] lemma prodAssoc_apply (x : (X × Y) × Z) : prodAssoc X Y Z x = (x.1.1, x.1.2, x.2) := rfl

@[simp] lemma prodAssoc_symm_apply (x : X × Y × Z) :
    (prodAssoc X Y Z).symm x = ((x.1, x.2.1), x.2.2) := rfl

end RegEquiv

theorem ZOpen.prod {s : Set X} {t : Set Y} (hs : ZOpen s) (ht : ZOpen t) : ZOpen (s ×ˢ t) :=
  (hs.preimage regular_fst).inter (ht.preimage regular_snd)

theorem ZClosed.prod {s : Set X} {t : Set Y} (hs : ZClosed s) (ht : ZClosed t) : ZClosed (s ×ˢ t) :=
  (hs.preimage regular_fst).inter (ht.preimage regular_snd)

instance {s : Set X} {t : Set Y} [hs : ZLoc s] [ht : ZLoc t] : ZLoc (s ×ˢ t) :=
  (hs.preimage regular_fst).inter (ht.preimage regular_snd)

end Product

theorem RegEquiv.regular_comp_iff (e : RegEquiv X Y) {f : Z → X} :
    Regular (fun x => e (f x)) ↔ Regular f :=
  ⟨fun h => (e.symm.regular.comp h).congr fun _ => e.symm_apply_apply _, e.regular.comp⟩

section Pi

theorem exists_var_pi (ι : Type) [Finite ι] (A : ι → Type) [∀ i, Var (A i)] :
    ∃ (_ : Var (∀ i, A i)), ∀ {X : Type} [Var X] (f : X → ∀ i, A i),
      Regular f ↔ ∀ i, Regular (fun x => f x i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨v,h⟩ := ih (fun i => A (e i))
    let := v
    let u := (Equiv.piCongrLeft A e).symm
    let := Var.ofEquiv u
    refine ⟨inferInstance, fun f => ?_⟩
    rw [← (RegEquiv.ofEquiv u).regular_comp_iff, h]
    symm; exact e.surjective.forall
  | h_empty =>
    let u : (∀ i, A i) ≃ Unit := Equiv.equivPUnit _
    let := Var.ofEquiv u
    exact ⟨inferInstance, fun f => ⟨fun _ i => i.elim, fun _ => .of_subsingleton f⟩⟩

  | h_option ih =>
    obtain ⟨v,h⟩ := ih (fun i => A (some i))
    let := v
    let u := Equiv.piOptionEquivProd (β := A)
    let := Var.ofEquiv u
    refine ⟨inferInstance, fun f => ?_⟩
    rw [← (RegEquiv.ofEquiv u).regular_comp_iff]
    exact ⟨fun hf => Option.forall.mpr ⟨hf.fst, (h _).mp hf.snd⟩,
      fun hf => (hf none).pair ((h _).mpr (fun i => hf (some i)))⟩

variable {ι : Type} [Finite ι] {A B : ι → Type} [∀ i, Var (A i)] [∀ i, Var (B i)]

instance : Var (∀ i, A i) := (exists_var_pi ι A).choose

theorem regular_pi_iff {f : X → ∀ i, A i} :
    Regular f ↔ ∀ i, Regular (fun x => f x i) :=
  (exists_var_pi ι A).choose_spec f

@[fun_prop] theorem Regular.pi {f : X → ∀ i, A i}
    (h : ∀ i, Regular (fun x => f x i)) : Regular (fun x i => f x i) :=
  regular_pi_iff.mpr h

@[fun_prop] theorem regular_apply (i : ι) : Regular (fun x : ∀ i, A i => x i) :=
  regular_pi_iff.mp Regular.id i

theorem Regular.apply {f : X → ∀ i, A i} (hf : Regular f) (i : ι) :
    Regular (fun x => f x i) :=
  regular_pi_iff.mp hf i

namespace RegHom

def eval (i : ι) : RegHom (∀ i, A i) (A i) := ⟨_, regular_apply i⟩

def pi (f : ∀ i, RegHom X (A i)) : RegHom X (∀ i, A i) :=
  ⟨fun x i => f i x, .pi fun i => (f i).regular⟩

@[simp] lemma eval_apply (i : ι) (x : ∀ i, A i) : eval i x = x i := rfl
@[simp] lemma pi_apply (f : ∀ i, RegHom X (A i)) (x : X) (i : ι) : pi f x i = f i x := rfl
@[simp] lemma eval_comp_pi (f : ∀ i, RegHom X (A i)) (i : ι) : (eval i).comp (pi f) = f i := rfl

end RegHom

namespace RegEquiv

def piCongrRight (e : ∀ i, RegEquiv (A i) (B i)) :
    RegEquiv (∀ i, A i) (∀ i, B i) where
  toEquiv := Equiv.piCongrRight (fun i => (e i).toEquiv)
  regular' := .pi fun i => (e i).regular.comp (regular_apply i)
  regular_inv' := .pi fun i => (e i).symm.regular.comp (regular_apply i)

@[simp] lemma piCongrRight_apply (e : ∀ i, RegEquiv (A i) (B i)) (x : ∀ i, A i) (i : ι) :
    piCongrRight e x i = e i (x i) := rfl

@[simp] lemma symm_piCongrRight (e : ∀ i, RegEquiv (A i) (B i)) :
    (piCongrRight e).symm = piCongrRight (fun i => (e i).symm) := rfl

variable (A) {κ : Type} [Finite κ]

def piCongrLeft (e : κ ≃ ι) : RegEquiv (∀ i, A (e i)) (∀ i, A i) where
  toEquiv := Equiv.piCongrLeft A e
  regular' := Regular.pi (by
    intro i
    obtain ⟨j,rfl⟩ := e.surjective i
    exact (regular_apply j).congr fun x => (Equiv.piCongrLeft_apply_apply ..).symm)
  regular_inv' := .pi fun j => regular_apply (e j)

@[simp] lemma piCongrLeft_apply_apply (e : κ ≃ ι) (x : ∀ i, A (e i)) (j : κ) :
    piCongrLeft A e x (e j) = x j :=
  Equiv.piCongrLeft_apply_apply ..

@[simp] lemma piCongrLeft_symm_apply (e : κ ≃ ι) (x : ∀ i, A i) (j : κ) :
    (piCongrLeft A e).symm x j = x (e j) := rfl

end RegEquiv

end Pi

end OAI.NumberTheory.Transcendence.PeriodRelations.Varieties
