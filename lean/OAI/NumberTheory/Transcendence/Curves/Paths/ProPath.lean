module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Completion
public import OAI.NumberTheory.Transcendence.Curves.Punctured

/-!
# Profinite paths

Groupoid version of the profinite completion, for homotopy classes
of paths, using Mathlib's profinite completion of the fundamental
group. `ProPath x y` is a torsor (if `x` and `y` are joined). Concrete
model via a reference path, but API and operations do not depend on
the choice thanks to density of ordinary paths.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Curves

open Path.Homotopic.Quotient Function Topology
open ProfiniteGrp.ProfiniteCompletion (completion)

universe u
variable {X : Type u} [TopologicalSpace X] {w x y z : X}
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G]

namespace ProPath

abbrev LoopCompletion (x : X) : Type u :=
  completion (GrpCat.of (FundamentalGroup X x))

/-- From loops to the profinite completion. -/
def eta (x : X) : FundamentalGroup X x →* LoopCompletion x :=
  (ProfiniteGrp.ProfiniteCompletion.eta (GrpCat.of (FundamentalGroup X x))).hom

theorem denseRange_eta (x : X) : DenseRange (eta x) :=
  ProfiniteGrp.ProfiniteCompletion.denseRange _

def lift (f : FundamentalGroup X x →* G) : LoopCompletion x →ₜ* G :=
  (ProfiniteGrp.ProfiniteCompletion.lift
    (P := ProfiniteGrp.of G) (GrpCat.ofHom f)).hom

@[simp]
theorem lift_eta (f : FundamentalGroup X x →* G) (p : FundamentalGroup X x) :
    lift f (eta x p) = f p :=
  CategoryTheory.ConcreteCategory.congr_hom
    (ProfiniteGrp.ProfiniteCompletion.lift_eta (P := ProfiniteGrp.of G)
      (GrpCat.ofHom f)) p

open scoped Classical in
def route (h : Joined x y) : πpath x y :=
  if e : y = x then (refl x).cast rfl e else .mk h.somePath

@[simp] theorem route_self (x : X) : route (Joined.refl x) = refl x := by
  simp [route]

end ProPath

/-- Profinite completion of a path torsor. Store loops at
the source, via a reference path `route`. -/
structure ProPath (x y : X) where
  joined : Joined x y
  loop : ProPath.LoopCompletion x

namespace ProPath

theorem loop_injective : Injective (loop : ProPath x y → _) := by
  rintro ⟨⟩ ⟨⟩
  simp

instance : TopologicalSpace (ProPath x y) :=
  .induced loop inferInstance

theorem isEmbedding_loop : IsEmbedding (loop : ProPath x y → _) :=
  ⟨⟨rfl⟩, loop_injective⟩

@[fun_prop] theorem continuous_loop : Continuous (loop : ProPath x y → _) :=
  isEmbedding_loop.continuous

instance : T2Space (ProPath x y) :=
  isEmbedding_loop.t2Space

@[fun_prop] theorem continuous_mk (h : Joined x y) : Continuous (ProPath.mk h) :=
  isEmbedding_loop.continuous_iff.mpr continuous_id

theorem mk_surjective (h : Joined x y) : Surjective (ProPath.mk h) :=
  fun p => ⟨p.loop, rfl⟩

instance : CompactSpace (ProPath x y) := by
  rcases isEmpty_or_nonempty (ProPath x y) with h|⟨⟨p⟩⟩
  · infer_instance
  exact (mk_surjective p.joined).compactSpace (continuous_mk _)

instance : TotallyDisconnectedSpace (ProPath x y) where
  isTotallyDisconnected_univ _ _ hs _ ha _ hb :=
    loop_injective ((hs.image _ continuous_loop.continuousOn).subsingleton
      (Set.mem_image_of_mem _ ha) (Set.mem_image_of_mem _ hb))

theorem joined_path (p : πpath x y) : Joined x y := ⟨p.out⟩

/-- Ordinary paths as profinite paths. -/
def of (p : πpath x y) : ProPath x y :=
  ⟨joined_path p, eta x (p.trans (route (joined_path p)).symm)⟩

theorem loop_of (p : πpath x y) :
    (of p).loop = eta x (p.trans (route (joined_path p)).symm) := rfl

@[simp] theorem loop_of_loop (p : πpath x x) : (of p).loop = eta x p := by
  simp [loop_of]

theorem denseRange_of : DenseRange (of : πpath x y → _) := by
  intro p
  have hd := (mk_surjective p.joined).denseRange.comp (denseRange_eta x) (continuous_mk _)
  refine closure_mono ?_ (hd p)
  rintro _ ⟨l,rfl⟩
  refine ⟨(show πpath x x from l).trans (route p.joined), loop_injective ?_⟩
  rw [loop_of]
  simp

/-- Pass to the profinite completion by density. -/
@[elab_as_elim]
theorem induction {motive : ProPath x y → Prop}
    (closed : IsClosed {p | motive p})
    (of : ∀ p : πpath x y, motive (ProPath.of p))
    (p : ProPath x y) : motive p :=
  denseRange_of.induction_on p closed of

@[elab_as_elim]
theorem induction₂ {motive : ProPath w x → ProPath y z → Prop}
    (closed : IsClosed {p : _ × _ | motive p.1 p.2})
    (of : ∀ p q, motive (ProPath.of p) (ProPath.of q))
    (p : ProPath w x) (q : ProPath y z) : motive p q :=
  (denseRange_of.prodMap denseRange_of).induction_on (p := fun r => motive r.1 r.2)
    (p,q) closed (fun r => of r.1 r.2)

/-! ## Groupoid operations -/

def cast (p : ProPath w x) (h : y = w) (k : z = x) : ProPath y z :=
  h ▸ k ▸ p

@[simp] theorem cast_rfl (p : ProPath x y) : p.cast rfl rfl = p := rfl

@[simp] theorem cast_cast (p : ProPath w x) {a b : X}
    (h : y = w) (k : z = x) (i : a = y) (j : b = z) :
    (p.cast h k).cast i j = p.cast (i.trans h) (j.trans k) := by subst_vars; rfl

@[simp] theorem of_cast (p : πpath w x) (h : y = w) (k : z = x) :
    of (p.cast h k) = (of p).cast h k := by subst_vars; simp

@[fun_prop]
theorem continuous_cast (h : y = w) (k : z = x) :
    Continuous (fun p : ProPath w x => p.cast h k) := by
  subst_vars
  exact continuous_id

def refl (x : X) : ProPath x x := of (.refl x)

@[simp] theorem of_refl (x : X) : of (.refl x) = refl x := rfl

@[simp] theorem cast_refl (h : y = x) : (refl x).cast h h = refl y :=
  by subst_vars; rfl

def conjBase (p : πpath x y) :
    LoopCompletion y →ₜ* LoopCompletion x :=
  lift
    { toFun := fun q => eta x (p.trans ((show πpath y y from q).trans p.symm))
      map_one' := by
        rw [FundamentalGroup.one_def, refl_trans, trans_symm]
        exact map_one _
      map_mul' := by
        intro a b
        rw [← map_mul, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
        simp }

theorem conjBase_eta (p : πpath x y) (q : πpath y y) :
    conjBase p (eta y q) = eta x (p.trans (q.trans p.symm)) :=
  lift_eta _ _

/-- Composition, in chronological order. -/
def trans (p : ProPath x y) (q : ProPath y z) : ProPath x z :=
  ⟨p.joined.trans q.joined,
    (of ((route p.joined).trans (route q.joined))).loop *
      conjBase (route p.joined) q.loop * p.loop⟩

@[simp] theorem of_trans (p : πpath x y) (q : πpath y z) :
    of (p.trans q) = (of p).trans (of q) := by
  apply loop_injective
  simp only [trans, loop_of, conjBase_eta]
  rw [← map_mul, ← map_mul, FundamentalGroup.mul_def, FundamentalGroup.mul_def]
  simp

@[fun_prop]
theorem continuous_trans : Continuous
    (fun p : ProPath x y × ProPath y z => p.1.trans p.2) := by
  rcases isEmpty_or_nonempty (ProPath x y × ProPath y z) with h|⟨⟨p⟩⟩
  · exact continuous_of_discreteTopology
  refine (continuous_mk (p.1.joined.trans p.2.joined)).comp
    (((continuous_const (y := (of ((route p.1.joined).trans (route p.2.joined))).loop)).mul
      ((conjBase (route p.1.joined)).continuous.comp
      (continuous_loop.comp continuous_snd))).mul (continuous_loop.comp continuous_fst))

theorem cast_trans (p : ProPath x y) (q : ProPath y z)
    {a b c : X} (h : a = x) (i : b = y) (j : c = z) :
    (p.trans q).cast h j = (p.cast h i).trans (q.cast i j) := by subst_vars; rfl

@[simp] theorem trans_cast_cast (p : ProPath x y) (q : ProPath y z)
    {a b c : X} (h : a = x) (i : b = y) (j : c = z) :
    (p.cast h i).trans (q.cast i j) = (p.trans q).cast h j := by subst_vars; rfl

@[simp] theorem refl_trans (p : ProPath x y) : (refl x).trans p = p := by
  induction p using induction
  · exact isClosed_eq (by fun_prop) continuous_id
  · simp only [← of_refl, ← of_trans, Path.Homotopic.Quotient.refl_trans]

@[simp] theorem trans_refl (p : ProPath x y) : p.trans (refl y) = p := by
  induction p using induction
  · exact isClosed_eq (by fun_prop) continuous_id
  · simp only [← of_refl, ← of_trans, Path.Homotopic.Quotient.trans_refl]

@[simp] theorem trans_assoc (p : ProPath w x) (q : ProPath x y) (r : ProPath y z) :
    (p.trans q).trans r = p.trans (q.trans r) := by
  induction p using induction
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  induction q, r using induction₂
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  simp only [← of_trans, Path.Homotopic.Quotient.trans_assoc]

/-- Inverse path. -/
def symm (p : ProPath x y) : ProPath y x :=
  ⟨p.joined.symm,
   (of (route p.joined).symm).loop * conjBase (route p.joined).symm p.loop⁻¹⟩

@[simp] theorem of_symm (p : πpath x y) : of p.symm = (of p).symm := by
  apply loop_injective
  simp only [symm, loop_of]
  rw [← map_inv, FundamentalGroup.inv_def, conjBase_eta,
      ← map_mul, FundamentalGroup.mul_def]
  simp

@[fun_prop]
theorem continuous_symm : Continuous (symm : ProPath x y → _) := by
  rcases isEmpty_or_nonempty (ProPath x y) with h|⟨⟨p⟩⟩
  · exact continuous_of_discreteTopology
  let u := (route p.joined).symm
  exact (continuous_mk p.joined.symm).comp
    ((continuous_const (y := (of u).loop)).mul
      ((conjBase u).continuous.comp continuous_loop.inv))

@[simp] theorem symm_refl (x : X) : (refl x).symm = refl x := by
  rw [← of_refl, ← of_symm, πpath.symm_refl]

@[simp] theorem symm_symm (p : ProPath x y) : p.symm.symm = p := by
  induction p using induction
  · exact isClosed_eq (by fun_prop) continuous_id
  · rw [← of_symm, ← of_symm, πpath.symm_symm]

@[simp] theorem trans_symm (p : ProPath x y) : p.trans p.symm = refl x := by
  induction p using induction
  · exact isClosed_eq (by fun_prop) continuous_const
  · rw [← of_symm, ← of_trans, Path.Homotopic.Quotient.trans_symm, of_refl]

@[simp] theorem symm_trans (p : ProPath x y) : p.symm.trans p = refl y := by
  simpa only [symm_symm] using trans_symm p.symm

@[simp] theorem trans_symm_trans (p : ProPath x y) (q : ProPath x z) :
    p.trans (p.symm.trans q) = q := by rw [← trans_assoc, trans_symm, refl_trans]

@[simp] theorem symm_trans_trans (p : ProPath x y) (q : ProPath y z) :
    p.symm.trans (p.trans q) = q := by rw [← trans_assoc, symm_trans, refl_trans]

@[simp] theorem trans_left_cancel_iff (p : ProPath x y) (q r : ProPath y z) :
    p.trans q = p.trans r ↔ q = r := by
  constructor
  · intro h; simpa using congrArg p.symm.trans h
  · exact congrArg _

@[simp] theorem trans_right_cancel_iff (p q : ProPath x y) (r : ProPath y z) :
    p.trans r = q.trans r ↔ p = q := by
  constructor
  · intro h; simpa using congrArg (·.trans r.symm) h
  · rintro rfl; rfl

@[simp] theorem symm_of_trans (p : ProPath x y) (q : ProPath y z) :
    (p.trans q).symm = q.symm.trans p.symm :=
  (trans_left_cancel_iff (p.trans q) ..).mp (by rw [trans_symm]; simp)

@[simp] theorem symm_cast (p : ProPath w x) (h : y = w) (k : z = x) :
    (p.cast h k).symm = p.symm.cast k h := by subst_vars; rfl

/-! ## Loops -/

instance : Group (ProPath x x) where
  mul p q := q.trans p
  mul_assoc p q r := (r.trans_assoc q p).symm
  one := refl x
  one_mul := trans_refl
  mul_one := refl_trans
  inv := symm
  inv_mul_cancel := trans_symm

theorem one_def : (1 : ProPath x x) = refl x := rfl

theorem mul_def (p q : ProPath x x) : p * q = q.trans p := rfl

theorem inv_def (p : ProPath x x) : p⁻¹ = p.symm := rfl

instance : IsTopologicalGroup (ProPath x x) where
  continuous_mul := by simp only [mul_def]; fun_prop
  continuous_inv := by simp only [inv_def]; fun_prop

/-- Homomorphism from ordinary loops. -/
def ofLoop (x : X) : FundamentalGroup X x →* ProPath x x where
  toFun := of
  map_one' := rfl
  map_mul' p q := of_trans q p

/-- For loops we get the profinite completion, as a topological group. -/
def loopEquiv (x : X) : ProPath x x ≃ₜ* LoopCompletion x where
  toFun := loop
  invFun := mk (Joined.refl x)
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by
    induction p,q using induction₂
    · exact isClosed_eq (continuous_loop.comp continuous_mul) (by fun_prop)
    · rw [mul_def, ← of_trans, loop_of_loop, loop_of_loop, loop_of_loop]
      exact map_mul _ _ _

@[simp] theorem loopEquiv_of (p : πpath x x) :
    loopEquiv x (of p) = eta x p := loop_of_loop p

/-- Extend a profinite representation from ordinary loops. -/
def extendHom (f : FundamentalGroup X x →* G) : ProPath x x →ₜ* G :=
  (lift f).comp (loopEquiv x)

@[simp] theorem extendHom_of (f : FundamentalGroup X x →* G) (p : πpath x x) :
    extendHom f (of p) = f p := by
  change lift f (loopEquiv x (of p)) = _
  rw [loopEquiv_of, lift_eta]

/-- Translation homeomorphisms. -/
def transHomeomorph (x : X) (q : ProPath y z) :
    ProPath x y ≃ₜ ProPath x z where
  toFun p := p.trans q
  invFun p := p.trans q.symm
  left_inv _ := by simp
  right_inv _ := by simp

@[simp] theorem transHomeomorph_apply (q : ProPath y z) (p : ProPath x y) :
    transHomeomorph x q p = p.trans q := rfl

/-! ## Extending maps to profinite paths -/

section
variable {D : Type*} [TopologicalSpace D]

def Extendable (f : πpath x y → D) : Prop :=
  ∃ g : ProPath x y → D, Continuous g ∧ ∀ p, g (of p) = f p

def Extendable.extension {f : πpath x y → D} (h : Extendable f) :
    ProPath x y → D := h.choose

@[fun_prop] theorem Extendable.continuous_extension {f : πpath x y → D} (h : Extendable f) :
    Continuous h.extension := h.choose_spec.1

@[simp] theorem Extendable.extension_of {f : πpath x y → D} (h : Extendable f)
    (p : πpath x y) :
    h.extension (of p) = f p := h.choose_spec.2 p

/-- Extendability via a profinite representation. Here `g` can be
thought of as the right action of `G`, starting from `f p`. -/
theorem extendable_of_hom {f : πpath x y → D} (ρ : FundamentalGroup X x →* G)
    (g : πpath x y → G → D)
    (hg : ∀ p, Continuous (g p))
    (h : ∀ (l : πpath x x) (p : πpath x y), g p (ρ l) = f (l.trans p)) :
    Extendable f := by
  rcases isEmpty_or_nonempty (ProPath x y) with he|⟨⟨r⟩⟩
  · exact ⟨isEmptyElim, continuous_of_discreteTopology, fun p => isEmptyElim (of p)⟩
  let p := route r.joined
  refine ⟨fun q => g p (lift ρ q.loop), (hg p).comp ((lift ρ).continuous.comp continuous_loop),
    fun q => ?_⟩
  simp [loop_of, h, p]

end

/-! ## Functoriality -/

variable {Y Z : Type u} [TopologicalSpace Y] [TopologicalSpace Z]

theorem extendable_map (f : C(X,Y)) :
    Extendable (fun p : πpath x y => of (p.map f)) := by
  refine extendable_of_hom ((ofLoop (f x)).comp (FundamentalGroup.map f x))
    (fun p q => q.trans (of (p.map f))) (fun p => by fun_prop) ?_
  intro l p
  rw [πpath.map_trans, of_trans]
  rfl

/-- Map induced by a continuous map. -/
def map (f : C(X,Y)) : ProPath x y → ProPath (f x) (f y) :=
  (extendable_map f).extension

@[fun_prop] theorem continuous_map (f : C(X,Y)) :
    Continuous (map f : ProPath x y → _) :=
  (extendable_map f).continuous_extension

@[simp] theorem map_of (f : C(X,Y)) (p : πpath x y) :
    (of p).map f = of (p.map f) :=
  (extendable_map f).extension_of _

@[simp] theorem map_refl (f : C(X,Y)) (x : X) :
    (refl x).map f = refl (f x) := map_of f (.refl x)

@[simp] theorem map_trans (f : C(X,Y)) (p : ProPath x y) (q : ProPath y z) :
    (p.trans q).map f = (p.map f).trans (q.map f) := by
  induction p, q using induction₂
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [← of_trans, map_of, πpath.map_trans]

@[simp] theorem map_symm (f : C(X,Y)) (p : ProPath x y) :
    p.symm.map f = (p.map f).symm := by
  induction p using induction
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · simp only [← of_symm, map_of, πpath.map_symm]

@[simp] theorem map_cast (f : C(X,Y)) (p : ProPath w x) (h : y = w) (k : z = x) :
    (p.cast h k).map f = (p.map f).cast (congrArg f h) (congrArg f k) := by subst_vars; rfl

theorem map_comp (p : ProPath x y) (f : C(X,Y)) (g : C(Y,Z)) :
    p.map (g.comp f) = (p.map f).map g := by
  induction p using induction
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · rw [map_of, map_of, map_of, Path.Homotopic.Quotient.map_comp]

@[simp] theorem map_id (p : ProPath x y) : p.map (.id X) = p := by
  induction p using induction
  · exact isClosed_eq (g := fun p : ProPath x y => p) (continuous_map (.id X)) continuous_id
  · simp

theorem map_congr (p : ProPath x y) {f g : C(X,Y)} (h : ∀ a, f a = g a) :
    p.map f = (p.map g).cast (h x) (h y) := by
  have := ContinuousMap.ext h
  subst f
  rfl

theorem map_surjective (f : C(X,Y))
    (h : Surjective (fun p : πpath x y => p.map f)) :
    Surjective (map f : ProPath x y → _) := by
  intro q
  change q ∈ Set.range _
  induction q using induction with
  | closed => exact (isCompact_range (continuous_map f)).isClosed
  | of q => obtain ⟨p,rfl⟩ := h q; exact ⟨of p, map_of ..⟩


theorem map_leftInverse {f : C(X,Y)} {g : C(Y,X)} (h : LeftInverse g f) (p : ProPath x y) :
    (p.map f).map g = p.cast (h x) (h y) :=
  (map_comp p f g).symm.trans
    ((map_congr p (f := g.comp f) (g := .id X) h).trans (congrArg (fun q : ProPath x y =>
      q.cast (h x) (h y)) (map_id p)))

def congr (e : X ≃ₜ Y) (x y : X) : ProPath x y ≃ₜ ProPath (e x) (e y) where
  toFun := map (e : C(X,Y))
  invFun q := (q.map e.symm).cast (e.symm_apply_apply x).symm (e.symm_apply_apply y).symm
  left_inv p := by
    dsimp only
    erw [map_leftInverse (f := (e : C(X,Y))) (g := (e.symm : C(Y,X))) e.left_inv,
      cast_cast, cast_rfl]
  right_inv q := by
    erw [map_cast,
      map_leftInverse (f := (e.symm : C(Y,X))) (g := (e : C(X,Y))) e.right_inv,
      cast_cast, cast_rfl]

@[simp] theorem congr_apply (e : X ≃ₜ Y) (p : ProPath x y) :
    congr e x y p = p.map (e : C(X,Y)) := rfl

end ProPath

/-! ## Monodromy -/

/-- Action of the fundamental groupoid on a given family. -/
@[ext]
structure PathAction {X : Type*} [TopologicalSpace X] (F : X → Type*) where
  act {x y : X} : πpath x y → F x ≃ F y
  act_trans {x y z : X} (p : πpath x y) (q : πpath y z) (a : F x) :
    act (p.trans q) a = act q (act p a)

attribute [simp] PathAction.act_trans

namespace PathAction

universe v

section
variable {F : X → Type v} (T : PathAction F)

@[simp] theorem act_refl (x : X) : T.act (refl x) = .refl _ :=
  Equiv.ext fun a => (T.act (refl x)).injective
    (by rw [← act_trans, refl_trans]; rfl)

@[simp] theorem act_symm (p : πpath x y) : T.act p.symm = (T.act p).symm :=
  Equiv.ext fun a => (T.act p).injective (by rw [← act_trans]; simp)

theorem act_cast (p : πpath w x) (h : y = w) (k : z = x) (a : F y) :
    T.act (p.cast h k) a = (k ▸ T.act p (h ▸ a)) := by subst_vars; simp

def loops (x : X) : FundamentalGroup X x →* Equiv.Perm (F x) where
  toFun := T.act
  map_one' := T.act_refl x
  map_mul' p q := Equiv.ext (T.act_trans q p)

@[simp] theorem loops_apply (p : FundamentalGroup X x) : T.loops x p = T.act p := rfl

open CategoryTheory

def functor : FundamentalGroupoid X ⥤ Type v where
  obj x := F x.as
  map p := (T.act p).toIso.hom
  map_id x := by
    change (T.act (refl x.as)).toIso.hom = _
    rw [act_refl]
    rfl
  map_comp p q := by ext a; exact T.act_trans p q a

def ofFunctor (F : FundamentalGroupoid X ⥤ Type v) :
    PathAction (fun x => F.obj ⟨x⟩) where
  act p := (asIso (F.map p)).toEquiv
  act_trans {x y z} p q a :=
    ConcreteCategory.congr_hom
      (F.map_comp (X := ⟨x⟩) (Y := ⟨y⟩) (Z := ⟨z⟩) p q) a

theorem functor_ofFunctor (F : FundamentalGroupoid X ⥤ Type v) :
    (ofFunctor F).functor = F := by rfl

theorem ofFunctor_functor : ofFunctor T.functor = T := by ext; rfl

end

section
variable {A : Type*} (ρ : FundamentalGroup X x →* Equiv.Perm A)

open scoped Classical in
/-- Extend an action of the fundamental group (trivial on other components). -/
def ofLoops : PathAction (fun _ : X => A) where
  act {y z} p := if h : Joined x y then
    ρ ((ProPath.route h).trans (p.trans (ProPath.route (h.trans (ProPath.joined_path p))).symm))
    else .refl _
  act_trans {y z w} p q a := by
    by_cases h : Joined x y
    · rw [dite_eq_left h, dite_eq_left (h.trans (ProPath.joined_path p)), dite_eq_left h,
          ← Equiv.Perm.mul_apply, ← map_mul, FundamentalGroup.mul_def]
      simp
    · have h' : ¬ Joined x z := fun i => h (i.trans (ProPath.joined_path p).symm)
      simp [h, h']

@[simp] theorem ofLoops_loop (p : πpath x x) :
    (ofLoops ρ).act p = ρ p := by
  simp [ofLoops, Joined.refl]

end

/-! ## Profinite action -/

variable {F : X → Type u} (T : PathAction F)

theorem exists_proAct [Finite (F x)] :
    ∃ g : ProPath x y → F x ≃ F y,
      IsLocallyConstant g ∧ ∀ p, g (.of p) = T.act p := by
  let : TopologicalSpace (F x ≃ F y) := ⊥
  have : DiscreteTopology (F x ≃ F y) := ⟨rfl⟩
  let : TopologicalSpace (Equiv.Perm (F x)) := ⊥
  have : DiscreteTopology (Equiv.Perm (F x)) := ⟨rfl⟩
  simp only [IsLocallyConstant.iff_continuous]
  exact ProPath.extendable_of_hom (T.loops x)
    (fun p q => q.trans (T.act p)) (fun _ => continuous_of_discreteTopology)
    (fun l p => (Equiv.ext (T.act_trans l p)).symm)

variable [Finite (F x)]

def proAct : ProPath x y → F x ≃ F y :=
  T.exists_proAct.choose

theorem isLocallyConstant_proAct : IsLocallyConstant (T.proAct (x := x) (y := y)) :=
  T.exists_proAct.choose_spec.1

theorem lc (a : F x) : IsLocallyConstant (fun p : ProPath x y => T.proAct p a) :=
  T.isLocallyConstant_proAct.comp (fun e => e a)

@[simp] theorem proAct_of (p : πpath x y) :
    T.proAct (.of p) = T.act p := T.exists_proAct.choose_spec.2 _

@[simp] theorem proAct_refl :
    T.proAct (.refl x) = .refl _ := by rw [← ProPath.of_refl, proAct_of, act_refl]

@[simp] theorem proAct_trans [Finite (F y)] (p : ProPath x y) (q : ProPath y z) (a : F x) :
    T.proAct (p.trans q) a = T.proAct q (T.proAct p a) := by
  induction p,q using ProPath.induction₂
  · let : TopologicalSpace (F z) := ⊥
    have : DiscreteTopology (F z) := ⟨rfl⟩
    exact isClosed_eq ((T.lc a).continuous.comp ProPath.continuous_trans)
      ((((T.lc a).comp_continuous continuous_fst).prodMk
        (T.isLocallyConstant_proAct.comp_continuous continuous_snd)).comp
          (fun b => b.2 b.1)).continuous
  · simp only [← ProPath.of_trans, proAct_of, act_trans]

@[simp] theorem proAct_symm [Finite (F y)] (p : ProPath x y) :
    T.proAct p.symm = (T.proAct p).symm :=
  Equiv.ext fun a => (T.proAct p).injective (by rw [← proAct_trans]; simp)

end PathAction

namespace ProPath

/-- Finite monodromy separates profinite loops from 1. -/
theorem eq_refl_of_forall_proAct (p : ProPath x x)
    (h : ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
      T.proAct p a = a) : p = refl x := by
  by_contra hne
  obtain ⟨N,hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (isOpen_compl_singleton (X := ProPath x x)) (show 1 ∈ ({p} : Set _)ᶜ from Ne.symm hne)
  let A := ProPath x x ⧸ N.toSubgroup
  let q : ProPath x x →* A := QuotientGroup.mk' _
  have : Finite A := by unfold A; infer_instance
  have : DiscreteTopology A := by unfold A; infer_instance
  let T := PathAction.ofLoops ((MulAction.toPermHom A A).comp (q.comp (ofLoop x)))
  have hq (r : ProPath x x) : T.proAct r 1 = q r := by
    induction r using induction with
    | closed => exact isClosed_eq (T.lc 1).continuous QuotientGroup.continuous_mk
    | of l =>
      rw [PathAction.proAct_of, PathAction.ofLoops_loop]
      exact mul_one (q (of l))
  exact hN ((QuotientGroup.eq_one_iff _).mp ((hq p).symm.trans (h A T 1))) rfl

/-- Finite monodromy separates profinite paths. -/
theorem ext {p q : ProPath x y}
    (h : ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
      T.proAct p a = T.proAct q a) : p = q := by
  apply (trans_right_cancel_iff _ _ q.symm).mp
  rw [trans_symm]
  exact eq_refl_of_forall_proAct _ fun A _ T a => by
    rw [PathAction.proAct_trans, h A, ← PathAction.proAct_trans, trans_symm,
      PathAction.proAct_refl]
    rfl

/-- Match a locally constant observable by an ordinary path. -/
theorem exists_of_eq {A : Type*} {g : ProPath x y → A}
    (hg : IsLocallyConstant g) (p : ProPath x y) :
    ∃ q, g (of q) = g p :=
  denseRange_of.exists_mem_open (hg {g p}) ⟨p, show g p = g p from rfl⟩

universe v

/-- To prove continuity into a compact space, enough separating
locally constant tests whose composites are locally constant. -/
theorem continuous_of_lc {D : Type*} [TopologicalSpace D]
    [CompactSpace X] {f : D → X}
    (h : ∀ x y : X, (∀ (A : Type v) (g : X → A),
      IsLocallyConstant g → IsLocallyConstant (g ∘ f) → g x = g y) → x = y) :
    Continuous f := by
  let ι := Σ A : Type v, {g : X → A // IsLocallyConstant g ∧ IsLocallyConstant (g ∘ f)}
  let (i : ι) : TopologicalSpace i.1 := ⊥
  have (i : ι) : DiscreteTopology i.1 := ⟨rfl⟩
  let G (x : X) (i : ι) : i.1 := i.2.val x
  have hc : Continuous G := continuous_pi fun i => i.2.property.1.continuous
  have hi : Injective G :=
    fun x y e => h x y fun A g h₁ h₂ => congrFun e ⟨A,g,h₁,h₂⟩
  exact (hc.isClosedEmbedding hi).isEmbedding.continuous_iff.mpr
    (continuous_pi fun i => i.2.property.2.continuous)

theorem continuous_iff {D : Type*} [TopologicalSpace D] {f : D → ProPath x y} :
    Continuous f ↔
      ∀ (A : Type u) [Finite A] (T : PathAction (fun _ : X => A)) (a : A),
        IsLocallyConstant (fun d => T.proAct (f d) a) :=
  ⟨fun hf _ _ T a => (T.lc a).comp_continuous hf,
   fun h => continuous_of_lc fun _ _ he => ext fun A _ T a =>
     he A _ (T.lc a) (h A T a)⟩

end ProPath

end OAI.NumberTheory.Transcendence.Curves
