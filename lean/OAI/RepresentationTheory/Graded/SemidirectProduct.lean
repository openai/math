import OAI.RepresentationTheory.Graded.EquivariantComplexes

/-!
Invariant forms and maps of differential graded algebras associated to a semidirect product.
-/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

variable {G G' N N' P P' : Type}
    [Group G] [Group G'] [Group N] [Group N'] [Group P] [Group P']
    {O : CoordinateRing G} {O' : CoordinateRing G'}
    {R : DilationGroup N} {R' : DilationGroup N'} {S : DilationGroup P} {S' : DilationGroup P'}

structure ReductiveAction (R : DilationGroup N) (O : CoordinateRing G) where
  positive : R.Positive
  reductive : Reductive O
  ad : G → N →* N
  reg_ad : IsRegular (O.prod R.O) R.O (fun p => ad p.1 p.2)
  ad_one (x) : ad 1 x = x
  ad_mul (g h x) : ad (g*h) x = ad g (ad h x)
  ad_dilate (g t x) : ad g (R.dilate t x) = R.dilate t (ad g x)

namespace ReductiveAction
variable (J : ReductiveAction R O)

theorem arrow (g : G) : R.DilationMap R (J.ad g) :=
  ⟨J.reg_ad.comp ((IsRegular.const g).pair IsRegular.id), J.ad_dilate g⟩

def coords : RationalRep O R.O :=
  RationalRep.pull (fun g => J.ad g⁻¹)
    (J.reg_ad.comp ((J.reductive.reg_inv.comp IsRegular.fst).pair IsRegular.snd))
    (by intro; rw [inv_one, J.ad_one])
    (by intros; rw [mul_inv_rev, J.ad_mul])

@[simp] theorem ev_coords (g : G) (f : R.O) (x : N) :
    ev x (J.coords g f) = ev (J.ad g⁻¹ x) f := rfl

def forms (p : Prop) : RationalRep O (R.Form p) :=
  (R.tau_gen p).act J.coords (fun g => (J.arrow g⁻¹).formMap id)
    (fun g => (J.arrow g⁻¹).formMap_tau id)

@[simp] theorem forms_tau (p : Prop) (g : G) (f : R.O) :
    J.forms p g (R.tau p f) = R.tau p (J.coords g f) :=
  (J.arrow g⁻¹).formMap_tau id f

theorem forms_eq (p : Prop) (g : G) (x : R.Form p) :
    J.forms p g x = (J.arrow g⁻¹).formMap id x := rfl

theorem equivariantDGA (p : Prop) : EquivariantDGA (R.form p) (J.forms p) where
  equivariantComplex g := ((J.arrow g⁻¹).dmap id).chainCompatible
  acts :=
    { one := fun g => map_one ((J.arrow g⁻¹).formMap id)
      mul := fun g => map_mul ((J.arrow g⁻¹).formMap id) }

theorem forms_one (p : Prop) (g : G) : J.forms p g 1 = 1 :=
  (J.equivariantDGA p).acts.one g

theorem forms_mul (p : Prop) (g : G) (x y : R.Form p) :
    J.forms p g (x*y) = J.forms p g x * J.forms p g y :=
  (J.equivariantDGA p).acts.mul g x y

structure Maps (J : ReductiveAction R O) (J' : ReductiveAction R' O') (n : N →* N') (g : G →* G') :
    Prop where
  dilationGroup : R.DilationMap R' n
  reg : IsRegular O O' g
  ad (h x) : n (J.ad h x) = J'.ad (g h) (n x)

namespace Maps
variable {J : ReductiveAction R O} {J' : ReductiveAction R' O'} {n : N →* N'} {g : G →* G'}
    {p q : Prop} (f : J.Maps J' n g)

theorem comp {N'' G'' : Type} [Group N''] [Group G''] {R'' : DilationGroup N''}
    {O'' : CoordinateRing G''}
    {J'' : ReductiveAction R'' O''} {n' : N' →* N''} {g' : G' →* G''}
    (f' : J'.Maps J'' n' g') (f : J.Maps J' n g) :
    J.Maps J'' (n'.comp n) (g'.comp g) :=
  ⟨f'.dilationGroup.comp f.dilationGroup, f'.reg.comp f.reg, by simp [f.ad, f'.ad]⟩

theorem coords (h : G) (a : R'.O) :
    f.dilationGroup.reg.pull (J'.coords (g h) a) = J.coords h (f.dilationGroup.reg.pull a) :=
  ev_ext fun x => by simp [f.ad]

theorem formMap (hs : q → p) (h : G) (a : R'.Form q) :
    f.dilationGroup.formMap hs (J'.forms q (g h) a) = J.forms p h
      (f.dilationGroup.formMap hs a) := by
  induction a using (R'.tau_gen q).induction with
  | scalar => simp [forms_eq]
  | _ => simp [forms_mul, f.coords, *]

end Maps

end ReductiveAction

structure SemidirectProduct (S : DilationGroup P) (R : DilationGroup N) (O : CoordinateRing G) where
  positive : R.Positive
  reductive : Reductive O
  inc : N →* P
  con : G →* P
  base : P →* G
  tail : P → N
  arrow : R.DilationMap S inc
  reg_con : IsRegular O S.O con
  dilate_con (t g) : S.dilate t (con g) = con g
  reg_base : IsRegular S.O O base
  reg_tail : IsRegular S.O R.O tail
  base_con (g) : base (con g) = g
  base_inc (y) : base (inc y) = 1
  tail_inc (y) : tail (inc y) = y
  combine (x) : con (base x) * inc (tail x) = x

namespace SemidirectProduct
variable (B : SemidirectProduct S R O)

attribute [simp] base_con base_inc tail_inc combine dilate_con

theorem con_inj : Function.Injective B.con :=
  Function.LeftInverse.injective B.base_con

theorem inc_inj : Function.Injective B.inc :=
  Function.LeftInverse.injective B.tail_inc

theorem inc_tail (x : P) :
    B.inc (B.tail x) = (B.con (B.base x))⁻¹ * x :=
  (eq_inv_mul_iff_mul_eq).mpr (B.combine x)

@[simp] theorem tail_con (g : G) : B.tail (B.con g) = 1 :=
  B.inc_inj (by simp [inc_tail])

@[simp] theorem tail_mul_inc (x : P) (y : N) :
    B.tail (x * B.inc y) = B.tail x * y :=
  B.inc_inj (by simp [inc_tail, mul_assoc])

@[elab_as_elim]
theorem cases (x : P) {C : P → Prop}
    (h : ∀ g y, C (B.con g * B.inc y)) : C x :=
  B.combine x ▸ h _ _

@[simp] theorem base_dilate (t : ℂ) (x : P) :
    B.base (S.dilate t x) = B.base x := by
  induction x using B.cases
  simp [← B.arrow.dilate]

@[simp] theorem tail_dilate (t : ℂ) (x : P) :
    B.tail (S.dilate t x) = R.dilate t (B.tail x) := by
  induction x using B.cases
  simp [← B.arrow.dilate]

theorem con_arrow :
    (DilationGroup.constantDilation B.reductive.toRegularGroup).DilationMap S B.con :=
  ⟨B.reg_con, fun t g => (B.dilate_con t g).symm⟩

def ad (g : G) : N →* N where
  toFun y := B.tail (B.inc y * B.con g⁻¹)
  map_one' := by simp [-map_inv]
  map_mul' x y := B.inc_inj (by simp [inc_tail, mul_assoc])

theorem inc_ad (g : G) (y : N) :
    B.inc (B.ad g y) = B.con g * B.inc y * (B.con g)⁻¹ := by
  simp [ad, inc_tail, mul_assoc]

def reductiveAction : ReductiveAction R O where
  positive := B.positive
  reductive := B.reductive
  ad := B.ad
  reg_ad := B.reg_tail.comp (S.regular.reg_mul.comp
    ((B.arrow.reg.comp IsRegular.snd).pair (B.reg_con.comp (B.reductive.reg_inv.comp IsRegular.fst))))
  ad_one x := B.inc_inj (by simp [inc_ad])
  ad_mul g h x := B.inc_inj (by simp [inc_ad, mul_assoc])
  ad_dilate g t x := B.inc_inj (by simp [inc_ad, B.arrow.dilate])

theorem inc_reductiveAction_ad (g : G) (y : N) :
    B.inc (B.reductiveAction.ad g y) = B.con g * B.inc y * (B.con g)⁻¹ :=
  B.inc_ad g y

theorem tail_mul (x z : P) :
    B.tail (x*z) = B.reductiveAction.ad (B.base z)⁻¹ (B.tail x) * B.tail z :=
  B.inc_inj (by simp [inc_tail, inc_reductiveAction_ad, mul_assoc])

/-- A map on split groups respecting inclusion of both factors. -/
structure Map (B : SemidirectProduct S R O) (B' : SemidirectProduct S' R' O') where
  p : P →* P'
  n : N →* N'
  g : G →* G'
  arrow : S.DilationMap S' p
  inc (y) : p (B.inc y) = B'.inc (n y)
  con (h) : p (B.con h) = B'.con (g h)

namespace Map
variable {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'} (f : B.Map B')

def id (B : SemidirectProduct S R O) : B.Map B :=
  ⟨.id _, .id _, .id _, DilationGroup.DilationMap.id _, fun _ => rfl, fun _ => rfl⟩

def comp {N'' G'' P'' : Type} [Group N''] [Group G''] [Group P'']
    {R'' : DilationGroup N''} {O'' : CoordinateRing G''} {S'' : DilationGroup P''}
    {B'' : SemidirectProduct S'' R'' O''} (f' : B'.Map B'') (f : B.Map B') : B.Map B'' :=
  ⟨f'.p.comp f.p, f'.n.comp f.n, f'.g.comp f.g, f'.arrow.comp f.arrow,
    by simp [inc],by simp [con]⟩

theorem base (x : P) : f.g (B.base x) = B'.base (f.p x) := by
  induction x using B.cases
  simp [inc, con]

theorem tail (x : P) : f.n (B.tail x) = B'.tail (f.p x) := by
  induction x using B.cases
  simp [inc, con]

theorem reductiveAction : B.reductiveAction.Maps B'.reductiveAction f.n f.g where
  dilationGroup :=
    { reg := by
        have r := B'.reg_tail.comp (f.arrow.reg.comp B.arrow.reg)
        simpa only [inc, tail_inc] using r
      dilate := fun t y => B'.inc_inj (by simp [B'.arrow.dilate, ← f.inc,B.arrow.dilate,f.arrow.dilate]) }
  reg := by
    have r := B'.reg_base.comp (f.arrow.reg.comp B.reg_con)
    simpa only [con, base_con] using r
  ad h y := B'.inc_inj (by
    rw [inc_reductiveAction_ad, ← f.inc, inc_reductiveAction_ad]
    simp [inc, con])

@[ext] theorem ext {f f' : B.Map B'} (h : ∀ x, f.p x = f'.p x) : f = f' := by
  have hp : f.p = f'.p := MonoidHom.ext h
  have hn : f.n = f'.n := MonoidHom.ext (fun y => B'.inc_inj (by rw [← f.inc, ← f'.inc, h]))
  have hg : f.g = f'.g := MonoidHom.ext (fun k => B'.con_inj (by rw [← f.con, ← f'.con, h]))
  cases f; cases f'; simp_all

def dilate (B : SemidirectProduct S R O) (t : ℂ) : B.Map B where
  p := S.dilate t
  n := R.dilate t
  g := .id _
  arrow := ⟨S.dilate_reg t, fun c x => by rw [← S.dilate_mul, mul_comm, S.dilate_mul]⟩
  inc x := (B.arrow.dilate t x).symm
  con := B.dilate_con t

end Map

end SemidirectProduct

end

end OAI.RepresentationTheory.Graded

/-! Forms with coefficients on split groups, including reductive invariants. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

namespace SemidirectProduct

variable {G G' N N' P P' : Type}
    [Group G] [Group G'] [Group N] [Group N'] [Group P] [Group P']
    {O : CoordinateRing G} {O' : CoordinateRing G'}
    {R : DilationGroup N} {R' : DilationGroup N'} {S : DilationGroup P} {S' : DilationGroup P'}

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
    [Module ℂ U] [Module ℂ V] [Module ℂ W]
    {α : RationalRep S.O U} {ρ : RationalRep S.O V} {σ : RationalRep S.O W}
    {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

variable (B : SemidirectProduct S R O)

def onN (ρ : RationalRep S.O V) : RationalRep R.O V :=
  ρ.along B.inc B.arrow.reg

def onG (ρ : RationalRep S.O V) : RationalRep O V :=
  ρ.along B.con B.reg_con

@[simp] theorem onN_act (y : N) : B.onN ρ y = ρ (B.inc y) := rfl

theorem compatibleAction (h : S.CompatibleAction D ρ) : R.CompatibleAction D (B.onN ρ) :=
  h.intertwinesAlong B.arrow

@[simp] private theorem onG_act (g : G) : B.onG ρ g = ρ (B.con g) := rfl

theorem onG_equivariantComplex (h : S.CompatibleAction D ρ) : EquivariantComplex D (B.onG ρ) :=
  (EquivariantComplex.compatibleAction_iff B.reductive.toRegularGroup).mp
    (h.intertwinesAlong B.con_arrow)

theorem mem_invariants (ρ : RationalRep S.O V) (v : V) :
    v ∈ ρ.invariants ↔ v ∈ (B.onG ρ).invariants ∧ v ∈ (B.onN ρ).invariants := by
  refine ⟨fun h => ⟨fun _ => h _, fun _ => h _⟩, fun ⟨hg, hn⟩ x => ?_⟩
  simp [RationalRep.mem_invariants] at hg hn
  induction x using B.cases
  rw [ρ.mul, hn, hg]

/-- Action on forms with coefficients. -/
def diagonalAction (ρ : RationalRep S.O V) : RationalRep O (R.Form True ⊗[ℂ] V) :=
  (B.reductiveAction.forms True).tensor (B.onG ρ)

@[simp] theorem diagonalAction_tmul (g : G) (a : R.Form True) (v : V) :
    B.diagonalAction ρ g (a ⊗ₜ[ℂ] v) = B.reductiveAction.forms True g a ⊗ₜ[ℂ] ρ (B.con g) v := rfl

/-- Twisted complex before taking invariants. -/
def fullCE (h : S.CompatibleAction D ρ) : Complex ℂ (R.Form True ⊗[ℂ] V) :=
  (R.twistingCochain_tau True).cx (B.compatibleAction h)

theorem levels_fullCE (h : S.CompatibleAction D ρ) :
    (B.fullCE h).toGrading = tensorL (R.formGrading True) D.toGrading := rfl

theorem equivariantComplex (h : S.CompatibleAction D ρ) :
    EquivariantComplex (B.fullCE h) (B.diagonalAction ρ) := by
  intro g
  apply (R.twistingCochain_tau True).chainCompatible (B.compatibleAction h) _ (B.compatibleAction h)
    ((B.reductiveAction.arrow g⁻¹).dmap _root_.id) (B.onG_equivariantComplex h g) (B.reductiveAction.arrow g⁻¹).reg
  · intro y v
    simp [← ρ.mul, inc_reductiveAction_ad, mul_assoc]
  · exact (B.reductiveAction.arrow g⁻¹).formMap_tau _root_.id

abbrev sections (ρ : RationalRep S.O V) := (B.diagonalAction ρ).invariants

def ce (h : S.CompatibleAction D ρ) : Complex ℂ (B.sections ρ) :=
  (B.equivariantComplex h).fixed

theorem into (h : S.CompatibleAction D ρ) :
    ChainCompatible (B.ce h) (B.fullCE h) (B.sections ρ).subtype :=
  (B.equivariantComplex h).into

theorem mem_ce (h : S.CompatibleAction D ρ) {i : Degree} {x : B.sections ρ} :
    x ∈ (B.ce h).component i ↔ x.val ∈ (tensorL (R.formGrading True) D.toGrading).component i :=
  (B.equivariantComplex h).mem_fixed

@[simp] theorem ce_d (h : S.CompatibleAction D ρ) (x : B.sections ρ) :
    ((B.ce h).d x).val = (B.fullCE h).d x.val := rfl

namespace Map
variable {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
    (f : B.Map B') {σ : RationalRep S'.O W}

def forms : R'.Form True →ₐ[ℂ] R.Form True :=
  f.reductiveAction.dilationGroup.formMap _root_.id

theorem forms_tau (a : R'.O) :
    f.forms (R'.tau True a) = R.tau True (f.reductiveAction.dilationGroup.reg.pull a) :=
  f.reductiveAction.dilationGroup.formMap_tau _root_.id a

theorem dmap_forms : IsDGMap (R'.form True) (R.form True) f.forms :=
  f.reductiveAction.dilationGroup.dmap _root_.id

theorem forms_ad (g : G) (a : R'.Form True) :
    f.forms (B'.reductiveAction.forms True (f.g g) a) =
      B.reductiveAction.forms True g (f.forms a) :=
  f.reductiveAction.formMap _root_.id g a

theorem forms_id : (id B).forms = AlgHom.id ℂ _ :=
  (R.tau_gen True).ext (fun a => (id B).forms_tau a)

theorem forms_comp {N'' G'' P'' : Type} [Group N''] [Group G''] [Group P'']
    {R'' : DilationGroup N''} {O'' : CoordinateRing G''} {S'' : DilationGroup P''}
    {B'' : SemidirectProduct S'' R'' O''} (f' : B'.Map B'') (f : B.Map B') :
    (f'.comp f).forms = f.forms.comp f'.forms :=
  (R''.tau_gen True).ext (fun a => by
    simp only [AlgHom.comp_apply, forms_tau]
    rfl)

/-- Compatibility of the coefficient map. -/
def Equivariant (σ : RationalRep S'.O W) (ρ : RationalRep S.O V) (l : W →ₗ[ℂ] V) : Prop :=
  ∀ p w, l (σ (f.p p) w) = ρ p (l w)

/-- Pullback on the bare complex. -/
def raw (l : W →ₗ[ℂ] V) :
    R'.Form True ⊗[ℂ] W →ₗ[ℂ] R.Form True ⊗[ℂ] V :=
  TensorProduct.map f.forms.toLinearMap l

@[simp] theorem raw_tmul (l : W →ₗ[ℂ] V) (a : R'.Form True) (w : W) :
    f.raw l (a ⊗ₜ[ℂ] w) = f.forms a ⊗ₜ[ℂ] l w := rfl

variable {l : W →ₗ[ℂ] V}

theorem raw_diagonalAction (he : f.Equivariant σ ρ l) (g : G) (x : R'.Form True ⊗[ℂ] W) :
    f.raw l (B'.diagonalAction σ (f.g g) x) = B.diagonalAction ρ g (f.raw l x) := by
  induction x with
  | add => simp only [map_add, *]
  | tmul => simp [← f.con,he _,forms_ad]

theorem raw_mem (he : f.Equivariant σ ρ l) :
    ∀ x ∈ B'.sections σ, f.raw l x ∈ B.sections ρ :=
  fun x hx g => by rw [← raw_diagonalAction f he,hx]

theorem raw_chainCompatible (h' : S'.CompatibleAction E σ) (h : S.CompatibleAction D ρ)
    (he : f.Equivariant σ ρ l)
    (hl : ChainCompatible E D l) :
    ChainCompatible (B'.fullCE h') (B.fullCE h) (f.raw l) :=
  (R'.twistingCochain_tau True).chainCompatible (B'.compatibleAction h') _ (B.compatibleAction h)
    f.dmap_forms hl f.reductiveAction.dilationGroup.reg
    (fun y v => by simp [← f.inc, he _]) f.forms_tau

def invariantMap (he : f.Equivariant σ ρ l) :
    B'.sections σ →ₗ[ℂ] B.sections ρ :=
  (f.raw l).restrict (f.raw_mem he)

@[simp] theorem invariantMap_val (he : f.Equivariant σ ρ l) (x : B'.sections σ) :
    (f.invariantMap he x).val = f.raw l x.val := rfl

theorem chainCompatible (h' : S'.CompatibleAction E σ) (h : S.CompatibleAction D ρ)
    (he : f.Equivariant σ ρ l)
    (hl : ChainCompatible E D l) :
    ChainCompatible (B'.ce h') (B.ce h) (f.invariantMap he) :=
  (f.raw_chainCompatible h' h he hl).fixed (B'.equivariantComplex h') (B.equivariantComplex h)
    (f.raw_mem he)

end Map

section coeff
variable {l : V →ₗ[ℂ] W}

theorem diagonalAction_maps (he : ρ.Intertwines σ l) :
    (B.diagonalAction ρ).Intertwines (B.diagonalAction σ) (l.lTensor (R.Form True)) := by
  intro g x
  induction x with
  | add => simp only [map_add, *]
  | tmul => simp [he _]

def coeff (he : ρ.Intertwines σ l) :
    B.sections ρ →ₗ[ℂ] B.sections σ :=
  (l.lTensor _).restrict (fun _ => (B.diagonalAction_maps he).mem_invariants)

@[simp] theorem coeff_val (he : ρ.Intertwines σ l) (x : B.sections ρ) :
    (B.coeff he x).val = l.lTensor _ x.val := rfl

theorem fullCE_coeff (h : S.CompatibleAction D ρ) (h' : S.CompatibleAction E σ)
    (he : ρ.Intertwines σ l) (hl : ChainCompatible D E l) :
    ChainCompatible (B.fullCE h) (B.fullCE h') (l.lTensor _) :=
  (R.twistingCochain_tau True).chainCompatible_coeff (B.compatibleAction h)
    (B.compatibleAction h') hl (fun _ => he _)

theorem chainCompatible_coeff (h : S.CompatibleAction D ρ) (h' : S.CompatibleAction E σ)
    (he : ρ.Intertwines σ l) (hl : ChainCompatible D E l) :
    ChainCompatible (B.ce h) (B.ce h') (B.coeff he) :=
  (B.fullCE_coeff h h' he hl).fixed (B.equivariantComplex h) (B.equivariantComplex h') _

end coeff

/-- Apply coefficient pairing under forms. -/
def cup (R : DilationGroup N) (L : Grading ℂ U) (b : U →ₗ[ℂ] V →ₗ[ℂ] W) :=
  tensorPair L (R.formGrading True) (LinearMap.mul ℂ (R.Form True)) b

variable {b : U →ₗ[ℂ] V →ₗ[ℂ] W} {L : Grading ℂ U}

theorem cup_on {i : Degree} {t : R.Form True} (ht : t ∈ (R.formGrading True).component i)
    (b : U →ₗ[ℂ] V →ₗ[ℂ] W) (a : R.Form True) (u : U) (v : V) :
    cup R L b (a ⊗ₜ[ℂ] u) (t ⊗ₜ[ℂ] v) = (a*t) ⊗ₜ[ℂ] b (scale L (signElement i) u) v :=
  tensor_right _ _ ht ..

theorem cup_diagonalAction (h : S.Compat L α)
    (he : ∀ p u v, b (α p u) (ρ p v) = σ p (b u v))
    (g : G) (x : R.Form True ⊗[ℂ] U) (y : R.Form True ⊗[ℂ] V) :
    cup R L b (B.diagonalAction α g x) (B.diagonalAction ρ g y) =
      B.diagonalAction σ g (cup R L b x y) := by
  induction y using tensor_ind_left (R.formGrading True) with
  | _zero => simp
  | add => simp only [map_add, *]
  | tmul i t v ht =>
    have ht' : B.reductiveAction.forms True g t ∈ (R.formGrading True).component i :=
      ((B.reductiveAction.equivariantDGA True).equivariantComplex g).grade ht
    induction x with
    | add => simp only [map_add,LinearMap.add_apply, *]
    | tmul => simp [cup_on ht,cup_on ht',h.signElement_scale,he,B.reductiveAction.forms_mul]

def pair (h : S.Compat L α)
    (he : ∀ p u v, b (α p u) (ρ p v) = σ p (b u v)) :
    B.sections α →ₗ[ℂ] B.sections ρ →ₗ[ℂ] B.sections σ :=
  restrictPair (cup R L b)
    (fun x hx y hy g => by rw [← cup_diagonalAction B h he, hx, hy])

theorem fullCE_pair (h : S.CompatibleAction C α) (h' : S.CompatibleAction D ρ)
    (h'' : S.CompatibleAction E σ)
    (he : ∀ p u v, b (α p u) (ρ p v) = σ p (b u v)) (hb : IsChainPairing C D E b) :
    IsChainPairing (B.fullCE h) (B.fullCE h') (B.fullCE h'') (cup R C.toGrading b) :=
  R.centralTwistingCochain_tau.pair (B.compatibleAction h) (B.compatibleAction h')
    (B.compatibleAction h'') hb (fun _ => he _)

theorem pair_ok (h : S.CompatibleAction C α) (h' : S.CompatibleAction D ρ)
    (h'' : S.CompatibleAction E σ)
    (he : ∀ p u v, b (α p u) (ρ p v) = σ p (b u v)) (hb : IsChainPairing C D E b) :
    IsChainPairing (B.ce h) (B.ce h') (B.ce h'') (B.pair h.compat he) :=
  (B.fullCE_pair h h' h'' he hb).fixed (B.equivariantComplex h) (B.equivariantComplex h')
    (B.equivariantComplex h'') _

end SemidirectProduct

end

end OAI.RepresentationTheory.Graded

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic

def copyAlg {A B : Type} [Ring A] [Ring B] [_root_.Algebra ℂ A] [_root_.Algebra ℂ B]
    (f : A →ₐ[ℂ] B) (l : A →ₗ[ℂ] B) (h : f.toLinearMap = l) : A →ₐ[ℂ] B where
  toFun := l
  map_one' := by simp [← h]
  map_mul' := by simp [← h]
  map_zero' := map_zero l
  map_add' := map_add l
  commutes' := by simp [← h]

namespace SemidirectProduct

variable {G G' N N' P P' : Type}
    [Group G] [Group G'] [Group N] [Group N'] [Group P] [Group P']
    {O : CoordinateRing G} {O' : CoordinateRing G'}
    {R : DilationGroup N} {R' : DilationGroup N'} {S : DilationGroup P} {S' : DilationGroup P'}

variable {A A' : Type} [Ring A] [Ring A'] [_root_.Algebra ℂ A] [_root_.Algebra ℂ A']
    {D : DGAlgebra ℂ A} {D' : DGAlgebra ℂ A'}
    {ρ : RationalRep S.O A} {ρ' : RationalRep S'.O A'}
    (B : SemidirectProduct S R O)

theorem equivariantAlgebra (h : S.EquivariantAlgebra D ρ) :
    R.EquivariantAlgebra D (B.onN ρ) :=
  ⟨B.compatibleAction h.compatibleAction, ⟨fun _ => h.acts.one _, fun _ => h.acts.mul _⟩⟩

/-- Underlying algebra before taking invariants. -/
abbrev FormsWithCoefficients (R : DilationGroup N) (D : DGAlgebra ℂ A) :=
  GradedTensor (R.algebraGrading True) (underlyingGrading D)

def coefficientDGA (h : S.EquivariantAlgebra D ρ) : DGAlgebra ℂ (FormsWithCoefficients R D) :=
  R.centralTwistingCochain_tau.dg (B.equivariantAlgebra h)

def coefficientAction (D : DGAlgebra ℂ A) (ρ : RationalRep S.O A) :
    RationalRep O (FormsWithCoefficients R D) :=
  B.diagonalAction ρ

@[simp] theorem coefficientAction_tmul (g : G) (a : R.Form True) (x : A) :
    B.coefficientAction D ρ g (GradedTensor.tmul _ _ a x) =
      GradedTensor.tmul _ _ (B.reductiveAction.forms True g a) (ρ (B.con g) x) := rfl

theorem formsWithCoefficients_mul (x y : FormsWithCoefficients R D) :
    x * y = cup R D.toGrading (LinearMap.mul ℂ A) x y :=
  DFunLike.congr_fun (DFunLike.congr_fun (GradedTensor.mul_eq_tensor _ _) x) y

theorem equivariantDGA (h : S.EquivariantAlgebra D ρ) :
    EquivariantDGA (B.coefficientDGA h) (B.coefficientAction D ρ) where
  equivariantComplex := B.equivariantComplex h.compatibleAction
  acts :=
    { one := by
        intro g
        rw [show (1 : FormsWithCoefficients R D) = GradedTensor.tmul _ _ 1 1 from rfl,
          coefficientAction_tmul, B.reductiveAction.forms_one, h.acts.one]
      mul := by
        intro g x y
        rw [formsWithCoefficients_mul, formsWithCoefficients_mul]
        exact (B.cup_diagonalAction h.compatibleAction.compat (b := LinearMap.mul ℂ A)
          (fun p x y => (h.acts.mul p x y).symm) g x y).symm }

theorem coefficientDGA_gra (h : S.EquivariantAlgebra D ρ) :
    underlyingGrading (B.coefficientDGA h) = GradedTensor.gra (R.algebraGrading True)
      (underlyingGrading D) := rfl

theorem coefficientDGA_super (h : S.EquivariantAlgebra D ρ)
    (hs : (underlyingGrading D).Supercommutative) :
    (underlyingGrading (B.coefficientDGA h)).Supercommutative := by
  rw [coefficientDGA_gra]
  exact GradedTensor.isSuper (R.form_super True trivial) hs

theorem coefficientDGA_left (h : S.EquivariantAlgebra D ρ) :
    IsDGMap (R.form True) (B.coefficientDGA h) (GradedTensor.left _ _) :=
  R.centralTwistingCochain_tau.left_dg (B.equivariantAlgebra h)

abbrev invariantAlgebra (h : S.EquivariantAlgebra D ρ) : Subalgebra ℂ (FormsWithCoefficients R D) :=
  (B.equivariantDGA h).alg

def dg (h : S.EquivariantAlgebra D ρ) : DGAlgebra ℂ (B.invariantAlgebra h) :=
  (B.equivariantDGA h).fixed

namespace Map
variable {B : SemidirectProduct S R O} {B' : SemidirectProduct S' R' O'}
    (f : B.Map B') {l : A' →ₐ[ℂ] A}

def fullCEMap (hl : IsDGMap D' D l) : FormsWithCoefficients R' D' →ₐ[ℂ] FormsWithCoefficients R D :=
  copyAlg (GradedTensor.bimap f.forms l f.dmap_forms.graded.preservesParity
      hl.graded.preservesParity)
    (f.raw l.toLinearMap) (GradedTensor.bimap_eq_map ..)

theorem fullCEMap_coefficientAction (he : f.Equivariant ρ' ρ l.toLinearMap) (hl : IsDGMap D' D l)
    (g : G) (x : FormsWithCoefficients R' D') :
    f.fullCEMap hl (B'.coefficientAction D' ρ' (f.g g) x) =
      B.coefficientAction D ρ g (f.fullCEMap hl x) :=
  f.raw_diagonalAction he g x

theorem dmap_fullCE (h' : S'.EquivariantAlgebra D' ρ') (h : S.EquivariantAlgebra D ρ)
    (he : f.Equivariant ρ' ρ l.toLinearMap) (hl : IsDGMap D' D l) :
    IsDGMap (B'.coefficientDGA h') (B.coefficientDGA h) (f.fullCEMap hl) :=
  IsDGMap.of_chainCompatible (f.raw_chainCompatible h'.compatibleAction h.compatibleAction he
      hl.chainCompatible)

def invariantAlgMap (h' : S'.EquivariantAlgebra D' ρ') (h : S.EquivariantAlgebra D ρ)
    (he : f.Equivariant ρ' ρ l.toLinearMap) (hl : IsDGMap D' D l) :
    B'.invariantAlgebra h' →ₐ[ℂ] B.invariantAlgebra h :=
  restrictAlg (f.fullCEMap hl) (f.raw_mem he)

theorem dmap (h' : S'.EquivariantAlgebra D' ρ') (h : S.EquivariantAlgebra D ρ)
    (he : f.Equivariant ρ' ρ l.toLinearMap) (hl : IsDGMap D' D l) :
    IsDGMap (B'.dg h') (B.dg h) (f.invariantAlgMap h' h he hl) :=
  (f.dmap_fullCE h' h he hl).fixed (B'.equivariantDGA h') (B.equivariantDGA h) _

end Map

end SemidirectProduct

end

end OAI.RepresentationTheory.Graded
