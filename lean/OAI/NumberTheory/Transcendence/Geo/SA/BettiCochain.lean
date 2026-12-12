module

public import OAI.NumberTheory.Transcendence.Geo.SA.BettiCompute
public import OAI.NumberTheory.Transcendence.Geo.SA.EffSpace
public import OAI.NumberTheory.Transcendence.Eff.Cochain

/-! # Effective singular cochains

Evaluation, operations, coefficient change and pullback on singular
cochains, also for cells.

`open scoped OAI.NumberTheory.Transcendence.Effective.BettiEff`: representation of
continuous maps by `esa`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Opposite

namespace OAI.NumberTheory.Transcendence.Effective.BettiEff
open Betti


scoped macro "BSpace " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [TopologicalSpace $X] [SACode $X], $t)

scoped instance repCont {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [SACode X] [SACode Y] : ERep C(X,Y) :=
  ⟨fun f => esa f⟩

@[effect low] lemma cont : Can (BSpace X Y, SAINPUT f : C(X,Y), getE f) := by
  eff_intro' X Y f +h
  eff_apply h

@[effect] lemma cont_app [ESACombinators] :
    Can (BSpace X Y, INPUT f : C(X,Y), ECODE Z, SAINPUT g : Z → X,
      esa (fun z => f (g z))) := by
  eff_intro' X Y (f,h) Z g +_
  eff_change esa (fun x => f x) at h
  esa_eff

@[effect] lemma cmk :
    Can (BSpace X Y, SAINPUT f : X → Y, ALL h, getE (⟨f,h⟩ : C(X,Y))) := by
  eff_intro' X Y f +alg h
  eff_apply alg

section
variable [ESABase]

@[effect] lemma cid : Can (BSpace X, getE (ContinuousMap.id X)) := by
  eff_intro' X
  eff_change esa (fun x : X => x)
  eff

@[effect] lemma ccomp :
    Can (BSpace X Y Z, INPUT (f : C(Y,Z)) (g : C(X,Y)), getE (f.comp g)) := by
  eff_intro' X Y Z f g
  eff_change esa (fun x => f (g x))
  esa_eff

@[effect] lemma cconst :
    Can (BSpace X Y, ALL y : Y, esaC y ⟶ₑ getE (ContinuousMap.const X y)) := by
  eff_intro' X Y y +_
  eff_change esa (fun _ : X => y)
  esa_eff

@[effect] lemma ceq :
    Can (BSpace X Y, saQuant X ⟶ₑ saEq Y ⟶ₑ decEqE C(X,Y)) := by
  eff_intro' X Y f g
  rw [ContinuousMap.ext_iff]
  eff_apply esa.decide
  esa_eff

end

local macro "TOP " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : TopCat.{0}) [SACode $X], $t)

@[effect low] lemma top : Can (TOP X Y, SAINPUT f : X ⟶ Y, getE f) := by
  eff_intro' X Y f +h
  eff_apply h

@[effect] lemma top_app [ESACombinators] :
    Can (TOP X Y, INPUT f : X ⟶ Y, ECODE Z, SAINPUT g : Z → X,
      esa (fun z => f (g z))) := by
  eff_intro' X Y (f,h) Z g +_
  eff_change esa (fun x => f x) at h
  esa_eff

@[effect] lemma top_hom : Can (TOP X Y, INPUT f : X ⟶ Y, getE f.hom) := by
  eff_intro' X Y (f,h)
  eff_apply h

@[effect] lemma top_ofHom : Can (BSpace X Y, INPUT f : C(X,Y), getE (TopCat.ofHom f)) := by
  eff_intro' X Y (f,h)
  eff_apply h

@[effect] lemma top_concrete : Can (TOP X Y, INPUT f : X ⟶ Y,
    getE (ConcreteCategory.hom f)) := by
  eff_intro' X Y (f,h)
  eff_apply h

@[effect] lemma top_ofConcrete : Can (TOP X Y, INPUT f : C(X,Y),
    getE (ConcreteCategory.ofHom f : X ⟶ Y)) := by
  eff_intro' X Y (f,h)
  eff_apply h

section
variable [ESABase]

@[effect] lemma top_id : Can (TOP X, getE (𝟙 X)) := by
  eff_intro' X
  eff_change esa (fun x : X => x)
  eff

@[effect] lemma top_comp :
    Can (TOP X Y Z, INPUT (f : X ⟶ Y) (g : Y ⟶ Z), getE (f ≫ g)) := by
  eff_intro' X Y Z f g
  eff_change esa (fun x => g (f x))
  esa_eff

@[effect] lemma top_eq : Can (TOP X Y, saQuant X ⟶ₑ saEq Y ⟶ₑ decEqE (X ⟶ Y)) := by
  eff_intro' X Y f g
  have e : f = g ↔ f.hom = g.hom := ⟨fun h => by rw [h], fun h =>
    TopCat.ext (DFunLike.congr_fun h)⟩
  rw [e]
  eff

/-! ## Simplex -/

local macro "FIDX " Xs:ident+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Type) [Fintype $X] [ERep $X], finData $X ⟶ₑ $t)

@[effect] lemma simplex_mem : Can (FIDX ι, esa (fun x => x ∈ barycentricSimplex ι)) := by
  eff_intro' ι +_
  eff_change esa (fun x : ι → ℝ => (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1)
  esa_eff

@[effect] lemma simplex_space : Can (FIDX ι, spaceData (barycentricSimplex ι)) := by eff

example : Can (INPUT n, spaceData (simplex n)) := by eff

@[effect] lemma simplex_coe : Can (FIDX ι, esa (fun x : barycentricSimplex ι => ⇑x)) := by
  eff_intro' ι +_
  eff_change esa (fun x : barycentricSimplex ι => x.val)
  esa_eff

@[effect] lemma simplex_vertex :
    Can (FIDX ι, ALL [DecidableEq ι], INPUT i, esaC (BarycentricSimplex.vertex i : barycentricSimplex ι)) := by
  eff_intro' ι +_ i eff_stop
  eff_change esa (fun _ : Unit => BarycentricSimplex.vertex i)
  eff_apply esa.of_eval
  eff_intro (q, hq)
  eff_change esaC ((BarycentricSimplex.vertex i : barycentricSimplex ι).val q.1)
  eff_have c : getE q.1
  · eff_apply hq eff_fst
  have h : (BarycentricSimplex.vertex i : barycentricSimplex ι).val q.1 =
      (if i = q.1 then (1 : ℝ) else 0) := by
    simp [BarycentricSimplex.vertex, Pi.single_apply, eq_comm]
  rw [h]
  eff_cases hij : i = q.1
  · eff
  · rw [ite_eq_left hij]
    esa_eff
  · rw [ite_eq_right hij]
    esa_eff

@[effect] lemma simplex_map :
    Can (FIDX ι κ, INPUT f : ι → κ, esa (BarycentricSimplex.map f)) := by
  classical
  eff_intro' ι κ f
  eff_change esa (fun x : barycentricSimplex ι => (FunOnFinite.linearMap ℝ ℝ f) x)
  esa_via fun x => fun j => ∑ i ∈ Finset.univ.filter (fun i => f i = j), x i
  · esa_eff
  · exact funext fun x => funext fun j => (FunOnFinite.linearMap_apply_apply ℝ ℝ f x j).symm

@[effect] lemma get_simplexMap :
    Can (INPUT n m, INPUT f : Fin (n+1) → Fin (m+1), getE (simplexMap f)) := by
  eff_intro' n m f
  eff_change esa (BarycentricSimplex.map f)
  eff

@[effect] lemma get_face : Can (INPUT n, INPUT i : Fin (n+2), getE (face i)) := by
  unfold Betti.face
  eff

@[effect] lemma get_vertex : Can (INPUT n, INPUT i : Fin (n+1), esaC (vertex i)) := by
  unfold Betti.vertex
  eff

end

/-! ## Simplicial cochains -/

scoped macro "BCoef " Bs:ident+ ", " t:term : term =>
  Bs.foldrM (init := t) fun B t =>
    `(ALL ($B:ident : Type) [AddCommGroup $B] [ERep $B], $t)

scoped macro "BSS " Ks:ident+ ", " t:term : term =>
  Ks.foldrM (init := t) fun K t =>
    `(ALL ($K:ident : SSet.{0}) [∀ i, ERep (SS.Gen $K i)], $t)

@[effect] lemma altSum_eff :
    Can (BCoef B, addGroupOps B ⟶ₑ INPUT n, getE (@altSum B _ n)) := by
  unfold altSum
  eff

@[effect] lemma cochain_add :
    Can (BSS K, BCoef B, addGroupOps B ⟶ₑ ALL i, addGroupOps ((SS.cochain B K).E i)) := by
  eff_intro' K B i
  eff_change addGroupOps (SS.Gen K i → B)
  eff

@[effect] lemma cochain_smul :
    Can (BSS K, BCoef B, ALL (R : Type*) [Ring R] [Module R B] [ERep R],
      smulOps R B ⟶ₑ ALL i, smulOps R ((SS.cochain B K).E i)) := by
  eff_intro' K B R i
  eff_change smulOps R (SS.Gen K i → B)
  eff

def genEval {K : SSet.{0}} {B : Type} [AddCommGroup B] {i : ℤ} :
    (SS.cochain B K).E i ≃+ (SS.Gen K i → B) := .refl _

@[effect] lemma genEval_eff : Can (BSS K, BCoef B, ALL i, getE (@genEval K B _ i)) := by
  eff_intro' K B i
  eff_split <;> eff_intro (x,h) <;> eff_apply h

def faceGen (K : SSet.{0}) {n : ℕ} (i : Fin (n+2)) :
    SS.Gen K ((n+1 : ℕ) : ℤ) → SS.Gen K n :=
  K.δ i

@[effect] lemma cochain_ops :
    Can (BSS K, (INPUT n i, getE (@faceGen K n i)) ⟶ₑ
      BCoef B, addGroupOps B ⟶ₑ cxOps (SS.cochain B K)) := by
  eff_intro' K B +_
  eff_split
  · eff
  eff_intro i j h
  subst j
  eff_destruct! i with [n] [n]
  · eff_intro x s
    eff_change getE (altSum fun j => genEval x (faceGen K (n := n) j s))
    eff (full)
  · eff_intro x
    eff_change getE (0 : (SS.cochain B K).E (Int.negSucc n + 1))
    eff

@[effect] lemma cochain_pull :
    Can (BSS K L, ALL f : K ⟶ L, (INPUT i, getE (SS.Gen.map (i := i) f)) ⟶ₑ
      BCoef B, getE (SS.pull B f)) := by
  eff_intro' K L f B i x s
  eff_change getE (genEval x (SS.Gen.map f s))
  eff

@[effect] lemma cochain_post :
    Can (BSS K, BCoef A B, INPUT f : A →+ B, getE (SS.post K f)) := by
  eff_intro' K A B f i x s
  eff_change getE (f (genEval x s))
  eff

@[effect] lemma cochain_aug : Can (BSS K, BCoef A, getE (SS.aug (A := A) K)) := by
  eff_intro' K A (a,h) s
  eff_apply h

/-! ## Singular cochains -/

/-- Singular simplices as generators. -/
def gen (X : Type) [TopologicalSpace X] (n : ℕ) {i : ℤ} (h : (n : ℤ) = i) :
    C(simplex n, X) ≃ SS.Gen (sing X) i := by subst i; exact .refl _

@[effect] lemma gen_eff : Can (BSpace X, ALL n i h, getE (@gen X _ n i h)) := by
  eff_intro' X n i h
  subst i
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma eval_sing :
    Can (BSpace X, BCoef A, ALL n i h, getE (@Betti.eval A _ X _ i n h)) := by
  eff_intro' X A n i h
  subst i
  eff_split <;> eff_intro (x,h) <;> eff_apply h

@[effect] lemma aug : Can (BSpace X, BCoef A, getE (Betti.aug (A := A) X)) := by
  unfold Betti.aug
  eff

@[effect] lemma const_class : Can (BSpace X, BCoef A, getE (constClass (A := A) X)) := by
  eff_intro' X A x
  rw [← cl_aug]
  have := cycle_aug (X := X) x
  eff

section

variable [ESABase]

@[effect] lemma gen_face :
    Can (BSpace X, INPUT n i, getE (@faceGen (sing X) n i)) := by
  eff_intro' X n i s
  eff_change getE (((gen X _ rfl).symm s).comp (face i))
  eff

@[effect] lemma gen_map :
    Can (BSpace X Y, INPUT f : C(X,Y), INPUT i, getE (SS.Gen.map (i := i) (singMap f))) := by
  eff_intro' X Y f i s
  eff_destruct! i with [n] [n]
  · eff_change getE (f.comp ((gen X n (i := Int.ofNat n) rfl).symm s))
    eff
  · eff_abort
    exact isEmptyElim s

@[effect] lemma gen_eq :
    Can (BSpace X, saEq X ⟶ₑ INPUT i, decEqE (SS.Gen (sing X) i)) := by
  eff_intro' X i
  eff_destruct! i with [n] [n]
  · eff_change decEqE C(simplex n, X)
    eff
  · eff_intro s
    eff_abort
    exact isEmptyElim s

@[effect] lemma pull_sing :
    Can (BSpace X Y, BCoef A, INPUT f : C(X,Y), getE (Betti.pull A f)) := by eff

example : Can (BSpace X, BCoef A, addGroupOps A ⟶ₑ cxOps (cochain A X)) := by eff

end


/-! ## Cells -/

scoped macro "BDiag " C:ident Fs:(ppSpace ident)+ ", " t:term : term =>
  `(ALL ($C:ident : Type*) [Category* $C] ($[$Fs:ident]* : $C ⥤ TopCat.{0}), $t)

scoped macro "BRing " Bs:ident+ ", " t:term : term =>
  Bs.foldrM (init := t) fun B t => `(ALL ($B:ident : Type) [Ring $B] [ERep $B], $t)

section

variable [ESABase]

omit [ESABase] in
@[effect] lemma op_unop :
    Can (TOP X Y, INPUT f : X ⟶ Y, getE f.op.unop) := by
  simp
  eff

@[effect] lemma cochains_map :
    Can (ALL (X Y : TopCat.{0}ᵒᵖ) [SACode X.unop] [SACode Y.unop],
      BCoef A, ALL f : X ⟶ Y, getE f.unop ⟶ₑ getE ((cochains A).map f)) := by
  eff_intro' X Y A f +_
  eff_change getE (Betti.pull A f.unop.hom)
  eff

@[effect] lemma via_obj_ops :
    Can (BDiag C F, ALL (X : Cᵒᵖ) [SACode (F.obj X.unop)],
      BCoef A, addGroupOps A ⟶ₑ cxOps ((via F A).obj X)) := by
  eff_intro' C F X A +_
  eff_change cxOps (cochain A (F.obj X.unop))
  eff

variable [FreeAbAPI]

@[effect] lemma via_act :
    Can (BDiag C F, ALL (X Y : C) [SACode (F.obj X)] [SACode (F.obj Y)],
      BCoef A, addGroupOps A ⟶ₑ
      ALL z : X ⟶ℤ Y, esaZ F z ⟶ₑ getE (ZArrow.act (via F A) z)) := by
  eff_intro' C F X Y A z +_
  have h : ZArrow.act (via F A) z = ZArrow.act (cochains A) (ZArrow.mapZ F z) :=
    (ZArrow.act_mapZ (cochains A) F z).symm
  rw [h]
  eff_change getE (ZArrow.act (cochains A) (ZArrow.mapZ F z))
  eff

lemma via_cell_ops : Can (BDiag C F, ESING C F X, BCoef A,
    addGroupOps A ⟶ₑ cxOps (X.CS F A)) := by eff

/-- Cell indices represented, spaces with SACode. -/
scoped macro "BCell " C:term:max ppSpace F:term:max Xs:(ppSpace ident)+ ", " t:term : term =>
  Xs.foldrM (init := t) fun X t =>
    `(ALL ($X:ident : Cell $C) [ERep (Cell.ι $X)]
         [∀ i, SACode (Functor.obj $F (Cell.X $X i) : TopCat.{0})], $t)

@[effect 1100] lemma via_pull :
    Can (BDiag C F, BCell C F X Y, BCoef A, finData Y.ι ⟶ₑ addGroupOps A ⟶ₑ
      ALL f : X ⟶ Y, cellSAMap F f ⟶ₑ getE (Cell.pull (via F A) f)) := by eff

@[effect] lemma pullS :
    Can (BDiag C F, BCell C F X Y, BRing R, finData Y.ι ⟶ₑ addGroupOps R ⟶ₑ
      ALL f : X ⟶ Y, cellSAMap F f ⟶ₑ INPUT i, getE (Cell.pullS F R i f)) := by
  unfold Cell.pullS
  eff

end

example :
    Can (BDiag C F, BCell C F X, BRing R, smulOps R R ⟶ₑ
      ALL i, smulOps R (X.HS F R i)) := by eff

@[effect] lemma viaPost_app :
    Can (BDiag C F, ALL (X : Cᵒᵖ) [SACode (F.obj X.unop)],
      BCoef A B, INPUT f : A →+ B, getE ((viaPost F f).app X)) := by
  eff_intro' C F X A B f
  eff_change getE (Betti.post (F.obj X.unop) f)
  eff

@[effect] lemma postS :
    Can (BDiag C F, BCell C F X, BCoef A B,
      INPUT (f : A →+ B) (i : ℤ), getE (X.postS F i f)) := by
  unfold Cell.postS
  eff

@[effect] lemma postSLinear :
    Can (BDiag C F, BCell C F X, BCoef A B,
      ALL (R : Type*) (S : Type*) [Ring R] [Ring S] [Module R A] [Module S B] (σ : R →+* S),
      INPUT (f : A →ₛₗ[σ] B) (i : ℤ), getE (X.postSLinear F i f)) := by
  eff_intro' C F X A B R S σ f i
  eff_change getE (X.postS F i f.toAddMonoidHom)
  eff

@[effect] lemma coeffS :
    Can (BDiag C F, BCell C F X, BRing R S,
      INPUT (σ : R →+* S) (i : ℤ), getE (X.coeffS F i σ)) := by
  eff_intro' C F X R S σ i
  eff_have : getE σ.toAddMonoidHom
  · eff_change getE σ
    eff
  eff_change getE (X.postS F i σ.toAddMonoidHom)
  eff

@[effect] lemma viaPull_app [ESABase] :
    Can (BDiag C F G, ALL (X : C) [SACode (F.obj X)] [SACode (G.obj X)],
      BCoef A, ALL f : F ⟶ G, getE (f.app X) ⟶ₑ getE ((viaPull A f).app (op X))) := by
  eff_intro' C F G X A f +_
  eff_change getE (Betti.pull A (f.app X).hom)
  eff

@[effect] lemma natS [ESABase] :
    Can (BDiag C F G, BCell C F X, ALL [∀ i, SACode (G.obj (X.X i))],
      BRing R, ALL f : F ⟶ G, (INPUT i, getE (f.app (X.X i))) ⟶ₑ
      INPUT i, getE (X.natS R i f)) := by
  unfold Cell.natS
  eff

@[effect] lemma pullSIso [ESABase] [FreeAbAPI] :
    Can (BDiag C F, BCell C F X Y, BRing R, finData X.ι ⟶ₑ finData Y.ι ⟶ₑ addGroupOps R ⟶ₑ
      ALL e : X ≅ Y, cellSAMap F e.hom ⟶ₑ cellSAMap F e.inv ⟶ₑ
      INPUT i, getE (Cell.pullSIso F R i e)) := by
  eff_intro' C F X Y R e i
  eff_change getE (Cell.pullS F R i e.hom) ∧ₑ getE (Cell.pullS F R i e.inv)
  eff

@[effect] lemma natSIso [ESABase] :
    Can (BDiag C F G, BCell C F X, ALL [∀ i, SACode (G.obj (X.X i))],
      BRing R, ALL e : F ≅ G, (INPUT i, getE (e.hom.app (X.X i)) ∧ₑ
        getE (e.inv.app (X.X i))) ⟶ₑ INPUT i, getE (X.natSIso R i e)) := by
  eff_intro' C F G X R e i
  eff_change getE (X.natS R i e.hom) ∧ₑ getE (X.natS R i e.inv)
  eff

open CxEff in
@[effect] lemma ofCxIso :
    Can (RCX X Y, ALL (R : Type) [Ring R] [X.Scalar R] [Y.Scalar R],
      INPUT (e : X ≅ Y) (i : ℤ), getE e.inv ⟶ₑ ALL h, getE (Cell.ofCxIso R i e h)) := by
  eff_intro' X Y R e i h
  eff_change getE (Cx.isoHEquiv e i)
  eff

end OAI.NumberTheory.Transcendence.Effective.BettiEff
