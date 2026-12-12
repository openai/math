module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Chain
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Basic

/-!
# Scalar actions and singular cochains on cells

* `Cx.Scalar` actions on singular (co)chains and chains of any frame,
  linearity of maps, linear evaluation (`Frame.evalL`, `Frame.evalH`).
* `Betti.via F A`: cochains for a diagram of spaces. Also variant
  `Betti.SS.via` using simplicial sets. `viaPost`, `viaPull` as
  `Cx.NatX` transformations.
* `Cell.CS`, `Cell.HS` abbreviations for singular cochains/cohomology
  of a cell. Use `Cell.pull (Betti.via F A) f` etc for maps. For module
  instances import the scalar-action API on Cell as well.

Implementation notes: `via` is reducible and has a `Cx.ScalarF` instance.
Prefer using this over `F.op ⋙ cochains A` which would only be
semi-reducible. For interactions with composition of diagrams,
if needed try
`attribute [local implicit_reducible] Functor.comp Functor.op`.
Note the simplifier can reduce projections of abbreviations.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial

namespace OAI.NumberTheory.Transcendence.Betti

variable {A B D : Type} [AddCommGroup A] [AddCommGroup B] [AddCommGroup D]
  {i j : ℤ} {n : ℕ}

/-! ## Scalars on frames -/

namespace Frame

/-- Scalars on a framed cochain complex are pointwise. This is only a
Prop: we don't generally install a scalar action by transporting
through the frame. Instead scalar actions constructed in other ways
can be recorded as compatible by this class. -/
class Compatible (F : Frame) (R : Type*) (A : Type)
    [Ring R] [AddCommGroup A] [Module R A] [(F.cochain A).Scalar R] : Prop where
  eval_smul {i : ℤ} (r : R) (x : (F.cochain A).E i) :
    F.eval (r • x) = r • F.eval x

variable (F : Frame)

section

variable {R S : Type*} [Ring R] [Ring S]
  [Module R A] [(F.cochain A).Scalar R] [F.Compatible R A]

@[simp] lemma eval_smul (r : R) (x : (F.cochain A).E i) :
    F.eval (r • x) = r • F.eval x :=
  Compatible.eval_smul r x

lemma post_smul (r : R) :
    F.post (DistribSMul.toAddMonoidHom A r) = (F.cochain A).smulMap r := by
  ext i x
  apply eval_ext
  simp

lemma post_semilinear [Module S B] [(F.cochain B).Scalar S] [F.Compatible S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (F.post f).Semilinear σ := by
  intro i r x
  apply eval_ext
  simp [hf]

variable (R)

lemma post_linear [Module R B] [(F.cochain B).Scalar R] [F.Compatible R B]
    (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (F.post f).Linear R :=
  F.post_semilinear f (RingHom.id R) hf

variable {F}

lemma Hom.pull_linear {G : Frame}
    [(G.cochain A).Scalar R] [G.Compatible R A] (f : F ⟶ G) :
    (f.pull A).Linear R := by
  intro i r x
  simpa only [post_smul, Cx.smulMap_f_apply] using
    (Hom.post_pull f (DistribSMul.toAddMonoidHom A r) x).symm

variable (F S) [Module S A] [(F.cochain A).Scalar S] [F.Compatible S A]

lemma smulCommClass [SMulCommClass R S A] :
    SMulCommClass R S ((F.cochain A).E i) :=
  ⟨fun r s x => F.eval.injective (by simp only [eval_smul]; exact smul_comm ..)⟩

lemma isScalarTower [SMul R S] [IsScalarTower R S A] :
    IsScalarTower R S ((F.cochain A).E i) :=
  ⟨fun r s x => F.eval.injective (by simp only [eval_smul]; exact smul_assoc ..)⟩

end

/-! ### Scalars on chains -/

section

variable {R S : Type*} [Ring R] [Ring S] [Module R A]

@[simp] lemma coeff_smul (r : R) (c : F.gen i →₀ A) :
    F.coeff (DistribSMul.toAddMonoidHom A r) c = r • c :=
  Finsupp.ext fun _ => rfl

@[simp] lemma boundary_smul (h : i + 1 = j) (r : R) (c : F.gen j →₀ A) :
    F.boundary h (r • c) = r • F.boundary h c := by
  simpa only [coeff_smul] using F.boundary_coeff h (DistribSMul.toAddMonoidHom A r) c

instance : (F.chain A).Scalar R where
  inst i := (inferInstance : Module R (F.gen (-i) →₀ A))
  d_smul _ _ _ := F.boundary_smul ..

instance [Module S A] [SMulCommClass R S A] :
    SMulCommClass R S ((F.chain A).E i) :=
  (inferInstance : SMulCommClass R S (F.gen (-i) →₀ A))

instance [Module S A] [SMul R S] [IsScalarTower R S A] :
    IsScalarTower R S ((F.chain A).E i) :=
  (inferInstance : IsScalarTower R S (F.gen (-i) →₀ A))

@[simp] lemma chainEq_smul (h : i + j = 0) (r : R) (c : (F.chain A).E j) :
    F.chainEq i h (r • c) = r • F.chainEq i h c := by
  obtain rfl : i = -j := by omega
  rfl

@[simp] lemma chainEq_symm_smul (h : i + j = 0) (r : R) (c : F.gen i →₀ A) :
    (F.chainEq i h).symm (r • c) = r • (F.chainEq i h).symm c := by
  obtain rfl : i = -j := by omega
  rfl

lemma chainPost_smul (r : R) :
    F.chainPost (DistribSMul.toAddMonoidHom A r) = (F.chain A).smulMap r :=
  Cx.Hom.ext fun _ _ => F.coeff_smul ..

lemma chainPost_semilinear [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (F.chainPost f).Semilinear σ := by
  intro i r c
  exact Finsupp.ext fun _ => hf ..

variable (R) in
lemma chainPost_linear [Module R B]
    (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (F.chainPost f).Linear R :=
  F.chainPost_semilinear f (RingHom.id R) hf

@[simp] lemma cycleClass_smul (h : i + j = 0) (r : R) {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    F.cycleClass h (r • c) = r • F.cycleClass h c := by simp [cycleClass, hc]

variable {F} {G : Frame}

@[simp] lemma IsCycle.smul (r : R) {c : F.gen i →₀ A} (hc : F.IsCycle c) :
    F.IsCycle (r • c) := by simp [IsCycle, hc.boundary_zero]

@[simp] lemma Hom.push_smul (f : F ⟶ G) (r : R) (c : F.gen i →₀ A) :
    f.push (r • c) = r • f.push c := by
  simpa only [coeff_smul] using (f.coeff_push (DistribSMul.toAddMonoidHom A r) c).symm

variable (R) in
@[simp] lemma Hom.chainMap_linear (f : F ⟶ G) :
    (f.chainMap A).Linear R :=
  fun _ _ _ => f.push_smul ..

end

/-! ### Linearity of evaluation -/

lemma coeff_id (c : F.gen i →₀ A) : F.coeff (AddMonoidHom.id A) c = c :=
  Finsupp.ext fun _ => rfl

section

variable {R : Type*} [Ring R] [Module R A] [(F.cochain A).Scalar R] [F.Compatible R A]
  [Module R D] (p : A →+ B →+ D) (hp : ∀ r : R, ∀ a b, p (r • a) b = r • p a b)
include hp

lemma pair_smul_left (r : R)
    (a : (F.cochain A).E i) (c : F.gen i →₀ B) :
    F.pair p (r • a) c = r • F.pair p a c := by
  simpa [post_smul, coeff_id] using
    (F.map_pair p p (DistribSMul.toAddMonoidHom A r) (AddMonoidHom.id B)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) a c).symm

lemma cycleEval_smul_left (r : R)
    (a : (F.cochain A).H i) {c : F.gen i →₀ B} (hc : F.IsCycle c) :
    F.cycleEval p c (r • a) = r • F.cycleEval p c a := by
  simpa [post_smul, coeff_id] using
    (F.map_cycleEval p p (DistribSMul.toAddMonoidHom A r) (AddMonoidHom.id B)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) hc a).symm

lemma pairH_smul_left (h : i + j = 0) (r : R)
    (a : (F.cochain A).H i) (c : (F.chain B).H j) :
    F.pairH p h (r • a) c = r • F.pairH p h a c := by
  simpa [post_smul] using
    (F.map_pairH p p (DistribSMul.toAddMonoidHom A r) (AddMonoidHom.id B)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) h a c).symm

end

section

variable {R : Type*} [Ring R] [Module R B] [Module R D]
  (p : A →+ B →+ D) (hp : ∀ r : R, ∀ a b, p a (r • b) = r • p a b)
include hp

lemma pair_smul_right (r : R)
    (a : (F.cochain A).E i) (c : F.gen i →₀ B) :
    F.pair p a (r • c) = r • F.pair p a c := by
  simpa [post_id] using
    (F.map_pair p p (AddMonoidHom.id A) (DistribSMul.toAddMonoidHom B r)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) a c).symm

lemma cycleEval_smul_right (r : R)
    (a : (F.cochain A).H i) {c : F.gen i →₀ B} (hc : F.IsCycle c) :
    F.cycleEval p (r • c) a = r • F.cycleEval p c a := by
  simpa [post_id] using
    (F.map_cycleEval p p (AddMonoidHom.id A) (DistribSMul.toAddMonoidHom B r)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) hc a).symm

lemma pairH_smul_right (h : i + j = 0) (r : R)
    (a : (F.cochain A).H i) (c : (F.chain B).H j) :
    F.pairH p h a (r • c) = r • F.pairH p h a c := by
  simpa [chainPost_smul] using
    (F.map_pairH p p (AddMonoidHom.id A) (DistribSMul.toAddMonoidHom B r)
      (DistribSMul.toAddMonoidHom D r) (fun _ _ => (hp r _ _).symm) h a c).symm

end

section

variable (R : Type) [CommRing R] [Module R A]
  [(F.cochain A).Scalar R] [F.Compatible R A]

/-- Canonical linear evaluation on chains with coefficients in the
ground ring. -/
def evalL : (F.cochain A).E i →ₗ[R] (F.gen i →₀ R) →ₗ[R] A :=
  LinearMap.mk₂ R (fun x c => F.pair (AddMonoidHom.smul.flip : A →+ R →+ A) x c)
    (by intros; simp)
    (by
      exact F.pair_smul_left (R := R)
        (AddMonoidHom.smul.flip : A →+ R →+ A) (fun r a b => smul_comm b r a))
    (by intros; simp)
    (by
      exact F.pair_smul_right (R := R)
        (AddMonoidHom.smul.flip : A →+ R →+ A) (fun r a b => smul_assoc r b a))

lemma evalL_def (x : (F.cochain A).E i) (c : F.gen i →₀ R) :
    F.evalL R x c = F.pair (AddMonoidHom.smul.flip : A →+ R →+ A) x c := rfl

@[simp] lemma evalL_single (x : (F.cochain A).E i) (s : F.gen i) (r : R) :
    F.evalL R x (.single s r) = r • F.eval x s :=
  F.pair_single ..

lemma evalL_boundary (h : i + 1 = j) (x : (F.cochain A).E i) (c : F.gen j →₀ R) :
    F.evalL R x (F.boundary h c) = F.evalL R ((F.cochain A).d h x) c :=
  F.pair_boundary ..

lemma evalL_bijective :
    Function.Bijective (F.evalL R : (F.cochain A).E i →ₗ[R] _) := by
  constructor
  · intro x y h
    apply eval_ext
    intro s
    simpa using DFunLike.congr_fun h (.single s 1)
  · intro l
    refine ⟨F.eval.symm (fun s => l (.single s 1)), ?_⟩
    refine LinearMap.ext (fun c => ?_)
    induction c using Finsupp.induction_linear with
    | zero => simp
    | add _ _ h g => simp [h, g]
    | single s r =>
      simpa [Finsupp.smul_single] using (l.map_smul r (.single s 1)).symm

/-- Evaluation of cohomology on homology, with chains over the ground ring. -/
def evalH (h : i + j = 0) :
    (F.cochain A).H i →ₗ[R] (F.chain R).H j →ₗ[R] A :=
  LinearMap.mk₂ R
    (fun a b => F.pairH (AddMonoidHom.smul.flip : A →+ R →+ A) h a b)
    (by intros; simp)
    (by
      exact F.pairH_smul_left (R := R)
        (AddMonoidHom.smul.flip : A →+ R →+ A) (fun r a b => smul_comm b r a) h)
    (by intros; simp)
    (by
      exact F.pairH_smul_right (R := R)
        (AddMonoidHom.smul.flip : A →+ R →+ A) (fun r a b => smul_assoc r b a) h)

lemma evalH_def (h : i + j = 0) (a : (F.cochain A).H i) (b : (F.chain R).H j) :
    F.evalH R h a b = F.pairH AddMonoidHom.smul.flip h a b := rfl

@[simp] lemma evalH_cycleClass (h : i + j = 0)
    {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x)
    {c : F.gen i →₀ R} (hc : F.IsCycle c) :
    F.evalH R h ((F.cochain A).cl x) (F.cycleClass h c) = F.evalL R x c := by
  simp [evalH_def, evalL_def, hx, hc]

@[simp] lemma evalH_cl (h : i + j = 0)
    {x : (F.cochain A).E i} (hx : (F.cochain A).Cycle x)
    {c : (F.chain R).E j} (hc : (F.chain R).Cycle c) :
    F.evalH R h ((F.cochain A).cl x) ((F.chain R).cl c) =
      F.evalL R x (F.chainEq i h c) := by
  simp [evalH_def, evalL_def, hx, hc]

variable {F} {G : Frame} [(G.cochain A).Scalar R] [G.Compatible R A]

lemma evalL_push (f : F ⟶ G) (x : (G.cochain A).E i) (c : F.gen i →₀ R) :
    G.evalL R x (f.push c) = F.evalL R ((f.pull A).f i x) c := by
  rw [evalL_def, evalL_def, pair_push]

lemma evalH_map (f : F ⟶ G) (h : i + j = 0)
    (a : (G.cochain A).H i) (b : (F.chain R).H j) :
    G.evalH R h a ((f.chainMap R).H j b) = F.evalH R h ((f.pull A).H i a) b := by
  rw [evalH_def, evalH_def, pairH_map]

end
end Frame

/-! ## Singular (co)chains -/

section

variable {K L : SSet.{0}} {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {R S : Type*} [Ring R] [Ring S] [Module R A]

namespace SS

instance : (cochain A K).Scalar R where
  inst i := (inferInstance : Module R (Gen K i → A))
  d_smul h r x := (post K (DistribSMul.toAddMonoidHom A r)).comm h x

instance : (frame K).Compatible R A := ⟨fun _ _ => rfl⟩

instance [Module S A] [SMulCommClass R S A] :
    SMulCommClass R S ((cochain A K).E i) :=
  (frame K).smulCommClass R S

instance [Module S A] [SMul R S] [IsScalarTower R S A] :
    IsScalarTower R S ((cochain A K).E i) :=
  (frame K).isScalarTower R S

@[simp] lemma eval_smul (h : (n : ℤ) = i) (r : R) (x : (cochain A K).E i) :
    eval n h (r • x) = r • eval n h x := by
  subst i; rfl

@[simp] lemma aug_smul (r : R) (a : A) : aug K (r • a) = r • aug K a := rfl

@[simp] lemma mk_smul (h : (n : ℤ) + i = 0) (s : K _⦋n⦌) (r : R) (a : A) :
    mk n h s (r • a) = r • mk n h s a :=
  (Finsupp.smul_single ..).symm

lemma post_smul (r : R) :
    post K (DistribSMul.toAddMonoidHom A r) = (cochain A K).smulMap r := rfl

lemma post_semilinear [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (post K f).Semilinear σ :=
  (frame K).post_semilinear f σ hf

variable (R)

lemma post_linear [Module R B] (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (post K f).Linear R :=
  (frame K).post_linear R f hf

@[simp] lemma pull_linear (f : K ⟶ L) : (pull A f).Linear R :=
  fun _ _ _ => rfl

@[simp] lemma push_linear (f : K ⟶ L) : (push A f).Linear R :=
  (frameMap f).chainMap_linear R

end SS

@[simp] lemma eval_smul (h : (n : ℤ) = i) (r : R) (x : (cochain A X).E i) :
    eval n h (r • x) = r • eval n h x := by
  subst i; rfl

@[simp] lemma aug_smul (r : R) (a : A) : aug X (r • a) = r • aug X a := rfl

@[simp] lemma constClass_smul (r : R) (a : A) :
    constClass X (r • a) = r • constClass X a := by
  rw [← cl_aug, aug_smul, Cx.cl_smul _ (cycle_aug a), cl_aug]

@[simp] lemma chainGen_smul (h : (n : ℤ) + i = 0) (s : C(simplex n, X)) (r : R) (a : A) :
    chainGen n h s (r • a) = r • chainGen n h s a :=
  SS.mk_smul (K := sing X) h s r a

lemma post_smul (r : R) :
    post X (DistribSMul.toAddMonoidHom A r) = (cochain A X).smulMap r := rfl

lemma post_semilinear [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (post X f).Semilinear σ :=
  SS.post_semilinear f σ hf

instance : Cx.ScalarF R (cochains A) where
  scalar X := (inferInstance : (cochain A X.unop).Scalar R)
  linear _ := fun _ _ _ => rfl

variable (R)

lemma post_linear [Module R B] (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (post X f).Linear R :=
  SS.post_linear R f hf

lemma pull_linear (f : C(X, Y)) : (pull A f).Linear R :=
  fun _ _ _ => rfl

@[simp] lemma push_linear (f : C(X, Y)) : (push A f).Linear R :=
  SS.push_linear R (singMap f)

end

/-! ## Diagrams -/

variable {C : Type*} [Category* C] {R S : Type*} [Ring R] [Ring S]

namespace SS

/-- Cochains evaluated via a diagram of simplicial sets. -/
abbrev via (F : C ⥤ SSet.{0}) (A : Type) [AddCommGroup A] : Cᵒᵖ ⥤ Cx.{0} where
  obj X := cochain A (F.obj X.unop)
  map f := pull A (F.map f.unop)
  map_id X := by simp; rfl
  map_comp f g := by simp; rfl

variable (F : C ⥤ SSet.{0}) {G H : C ⥤ SSet.{0}}

instance [Module R A] : Cx.ScalarF R (via F A) where
  scalar X := (inferInstance : (cochain A (F.obj X.unop)).Scalar R)
  linear _ := fun _ _ _ => rfl

lemma via_obj (X : Cᵒᵖ) : (via F A).obj X = cochain A (F.obj X.unop) := rfl

lemma via_map {X Y : Cᵒᵖ} (f : X ⟶ Y) : (via F A).map f = pull A (F.map f.unop) := rfl

/-- Change of coefficients in a diagram. -/
def viaPost (f : A →+ B) : Cx.NatX (via F A) (via F B) where
  app X := post (F.obj X.unop) f
  naturality _ := rfl

@[simp] lemma viaPost_app (f : A →+ B) (X : Cᵒᵖ) :
    (viaPost F f).app X = post (F.obj X.unop) f := rfl

@[simp] lemma viaPost_id :
    viaPost F (AddMonoidHom.id A) = Cx.NatX.id _ := rfl

@[simp] lemma viaPost_comp (f : B →+ D) (g : A →+ B) :
    viaPost F (f.comp g) = (viaPost F f).comp (viaPost F g) := rfl

@[simp] lemma viaPost_zero : viaPost F (0 : A →+ B) = 0 := rfl

@[simp] lemma viaPost_add (f g : A →+ B) :
    viaPost F (f + g) = viaPost F f + viaPost F g := rfl

lemma viaPost_semilinear [Module R A] [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (viaPost F f).Semilinear σ := fun _ => post_semilinear f σ hf

variable (R) in
lemma viaPost_linear [Module R A] [Module R B]
    (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (viaPost F f).Linear R := fun _ => post_linear R f hf

variable {F}

/-- Pullback along a morphism of diagrams. -/
def viaPull (A : Type) [AddCommGroup A] (f : F ⟶ G) :
    Cx.NatX (via G A) (via F A) where
  app X := pull A (f.app X.unop)
  naturality g := by
    rw [via_map, via_map, ← pull_comp, ← pull_comp, f.naturality]

@[simp] lemma viaPull_app (f : F ⟶ G) (X : Cᵒᵖ) :
    (viaPull A f).app X = pull A (f.app X.unop) := rfl

@[simp] lemma viaPull_id : viaPull A (𝟙 F) = Cx.NatX.id _ :=
  Cx.NatX.ext fun _ => pull_id

@[simp] lemma viaPull_comp (f : F ⟶ G) (g : G ⟶ H) :
    viaPull A (f ≫ g) = (viaPull A f).comp (viaPull A g) :=
  Cx.NatX.ext fun _ => pull_comp _ _

lemma viaPost_viaPull (f : A →+ B) (g : F ⟶ G) :
    (viaPost F f).comp (viaPull A g) = (viaPull B g).comp (viaPost G f) := rfl

variable (R) in
@[simp] lemma viaPull_linear [Module R A] (f : F ⟶ G) :
    (viaPull A f).Linear R := fun _ => pull_linear R _

end SS

/-- Singular simplicial sets in a diagram. -/
abbrev singDiagram (F : C ⥤ TopCat.{0}) : C ⥤ SSet.{0} where
  obj X := sing (F.obj X)
  map f := singMap (F.map f).hom
  map_id X := by rw [F.map_id]; rfl
  map_comp f g := by rw [F.map_comp]; rfl

variable (F : C ⥤ TopCat.{0}) {G H : C ⥤ TopCat.{0}}

abbrev singDiagramMap {F G : C ⥤ TopCat.{0}} (f : F ⟶ G) :
    singDiagram F ⟶ singDiagram G where
  app X := singMap (f.app X).hom
  naturality _ _ g :=
    congrArg (fun h => singMap (TopCat.Hom.hom h)) (f.naturality g)

/-- Singular cochains evaluated via a diagram of spaces. -/
abbrev via (A : Type) [AddCommGroup A] : Cᵒᵖ ⥤ Cx.{0} :=
  SS.via (singDiagram F) A

lemma via_eq : via F A = F.op ⋙ cochains A := rfl

lemma via_obj (X : Cᵒᵖ) : (via F A).obj X = cochain A (F.obj X.unop) := rfl

lemma via_map {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (via F A).map f = pull A (F.map f.unop).hom := rfl

abbrev viaPost (f : A →+ B) : Cx.NatX (via F A) (via F B) :=
  SS.viaPost _ f

lemma viaPost_app (f : A →+ B) (X : Cᵒᵖ) :
    (viaPost F f).app X = post (F.obj X.unop) f := rfl

lemma viaPost_id :
    viaPost F (AddMonoidHom.id A) = Cx.NatX.id _ := rfl

lemma viaPost_comp (f : B →+ D) (g : A →+ B) :
    viaPost F (f.comp g) = (viaPost F f).comp (viaPost F g) := rfl

lemma viaPost_zero : viaPost F (0 : A →+ B) = 0 := rfl

lemma viaPost_add (f g : A →+ B) :
    viaPost F (f + g) = viaPost F f + viaPost F g := rfl

lemma viaPost_semilinear [Module R A] [Module S B]
    (f : A →+ B) (σ : R →+* S) (hf : ∀ r : R, ∀ a, f (r • a) = σ r • f a) :
    (viaPost F f).Semilinear σ := fun _ => post_semilinear f σ hf

variable (R) in
lemma viaPost_linear [Module R A] [Module R B]
    (f : A →+ B) (hf : ∀ r : R, ∀ a, f (r • a) = r • f a) :
    (viaPost F f).Linear R := fun _ => post_linear R f hf

variable {F}

abbrev viaPull (A : Type) [AddCommGroup A] (f : F ⟶ G) :
    Cx.NatX (via G A) (via F A) :=
  SS.viaPull A (singDiagramMap f)

lemma viaPull_app (f : F ⟶ G) (X : Cᵒᵖ) :
    (viaPull A f).app X = pull A (f.app X.unop).hom := rfl

@[simp] lemma viaPull_id : viaPull A (𝟙 F) = Cx.NatX.id _ :=
  Cx.NatX.ext fun _ => pull_id

@[simp] lemma viaPull_comp (f : F ⟶ G) (g : G ⟶ H) :
    viaPull A (f ≫ g) = (viaPull A f).comp (viaPull A g) :=
  Cx.NatX.ext fun X => pull_comp (g.app X.unop).hom (f.app X.unop).hom

lemma viaPost_viaPull (f : A →+ B) (g : F ⟶ G) :
    (viaPost F f).comp (viaPull A g) = (viaPull B g).comp (viaPost G f) := rfl

variable (R) in
lemma viaPull_linear [Module R A] (f : F ⟶ G) :
    (viaPull A f).Linear R := fun _ => pull_linear R _

lemma viaPull_qiso (f : F ⟶ G) [IsIso f] : (viaPull A f).Qiso := by
  intro X
  rw [viaPull_app]
  exact pull_qiso_of_homeo _ ((TopCat.isIso_iff_isHomeomorph _).mp (by infer_instance))

end OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.Cell

open Betti

variable {C : Type*} [Category* C]

/-- Evaluate a cell on the singular cochains of a diagram of spaces. -/
abbrev CS (c : Cell C) (F : C ⥤ TopCat.{0}) (A : Type) [AddCommGroup A] : Cx.{0} :=
  c.coh (via F A)

/-- Singular cohomology of a cell. -/
abbrev HS (c : Cell C) (F : C ⥤ TopCat.{0}) (A : Type) [AddCommGroup A] (i : ℤ) :
    AddCommGrpCat.{0} :=
  (c.CS F A).H i

end OAI.NumberTheory.Transcendence.Cell
