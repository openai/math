module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Prism
public import OAI.NumberTheory.Transcendence.Geo.Betti.Scalar
public import OAI.NumberTheory.Transcendence.Geo.Betti.Spaces

/-!
# Degree zero and contractible spaces

H⁰ values at points, equality along paths; identification with functions on
path components. 1-simplex-path conversion.
-/

@[expose] public section
noncomputable section

open CategoryTheory Simplicial
namespace OAI.NumberTheory.Transcendence.Betti
variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {R : Type} [Ring R] {i : ℤ}

/-- 1-simplex to interval. -/
abbrev interval : simplex 1 ≃ₜ unitInterval := BarycentricSimplex.interval

@[simp] lemma interval_vertex_zero : interval (vertex 0) = 0 := rfl
@[simp] lemma interval_vertex_one : interval (vertex 1) = 1 := rfl
@[simp] lemma interval_symm_zero : interval.symm 0 = vertex 0 :=
  interval.symm_apply_eq.mpr interval_vertex_zero.symm
@[simp] lemma interval_symm_one : interval.symm 1 = vertex 1 :=
  interval.symm_apply_eq.mpr interval_vertex_one.symm

/-- Vertex as singular simplex. -/
def point (x : X) : C(simplex 0, X) := ContinuousMap.const _ x

@[simp] lemma point_apply (x : X) z : point x z = x := rfl
@[simp] lemma comp_point (f : C(X,Y)) (x : X) : f.comp (point x) = point (f x) := rfl

instance : Subsingleton (simplex 0) :=
  inferInstanceAs (Subsingleton (barycentricSimplex (Fin 1)))

@[simp] lemma point_eval (s : C(simplex 0, X)) z : point (s z) = s :=
  ContinuousMap.ext fun _ => congrArg s (Subsingleton.elim ..)

variable {x y : X}

/-- Path to 1-simplex. -/
def edge (p : Path x y) : C(simplex 1, X) := p.toContinuousMap.comp interval

@[simp] lemma edge_apply (p : Path x y) z : edge p z = p (interval z) := rfl
@[simp] lemma edge_source (p : Path x y) : edge p (vertex 0) = x := p.source
@[simp] lemma edge_target (p : Path x y) : edge p (vertex 1) = y := p.target

lemma edge_map (f : C(X,Y)) (p : Path x y) :
    edge (p.map f.continuous) = f.comp (edge p) := rfl

/-- 1-simplex to path. -/
def toPath (s : C(simplex 1,X)) : Path (s (vertex 0)) (s (vertex 1)) where
  toContinuousMap := s.comp interval.symm
  source' := congrArg s interval_symm_zero
  target' := congrArg s interval_symm_one

@[simp] lemma toPath_apply (s : C(simplex 1,X)) t : toPath s t = s (interval.symm t) := rfl

@[simp] lemma edge_toPath (s : C(simplex 1,X)) : edge (toPath s) = s :=
  ContinuousMap.ext fun z => congrArg s (interval.symm_apply_apply z)

lemma edge_cast (p : Path x y) {x' y'} (hx : x' = x) (hy : y' = y) :
    edge (p.cast hx hy) = edge p := rfl

@[simp] lemma toPath_edge (p : Path x y) :
    toPath (edge p) = p.cast (edge_source p) (edge_target p) :=
  Path.ext (funext fun t => congrArg p (interval.apply_symm_apply t))

lemma comp_face_zero (s : C(simplex 1,X)) : s.comp (face 0) = point (s (vertex 1)) := by
  rw [← point_eval (s.comp _) (vertex 0), ContinuousMap.comp_apply, face_vertex]; rfl

lemma comp_face_one (s : C(simplex 1,X)) : s.comp (face 1) = point (s (vertex 0)) := by
  rw [← point_eval (s.comp _) (vertex 0), ContinuousMap.comp_apply, face_vertex]; rfl

/-- Evaluate a zero-cochain as a function on points. -/
def evalZero : (cochain A X).E 0 ≃+ (X → A) where
  toFun c x := eval 0 (by rfl) c (point x)
  invFun f := (eval 0 (by rfl)).symm (fun s => f (s (vertex 0)))
  left_inv c := eval_ext 0 (by rfl) (fun s => by simp)
  right_inv _ := rfl
  map_add' _ _ := rfl

lemma evalZero_apply (c : (cochain A X).E 0) (x) :
    evalZero c x = eval 0 (by rfl) c (point x) := rfl

@[simp] lemma evalZero_pull (f : C(X,Y)) (c : (cochain A Y).E 0) (x) :
    evalZero ((pull A f).f 0 c) x = evalZero c (f x) := rfl

@[simp] lemma evalZero_post (f : A →+ B) (c : (cochain A X).E 0) (x) :
    evalZero ((post X f).f 0 c) x = f (evalZero c x) := rfl

@[simp] lemma evalZero_smul [Module R A] (r : R) (c : (cochain A X).E 0) :
    evalZero (r • c) = r • evalZero c := rfl

@[simp] lemma evalZero_aug (a : A) (x : X) : evalZero (aug X a) x = a := rfl

lemma eval_d_zero (h : ((1 : ℕ) : ℤ) = i) (c : (cochain A X).E 0)
    (s : C(simplex 1,X)) :
    eval 1 h ((cochain A X).d (by omega) c) s =
      evalZero c (s (vertex 1)) - evalZero c (s (vertex 0)) := by
  rw [eval_d (n := 0), altSum_succ, altSum_succ, altSum_nil, sub_zero,
    Fin.succ_zero_eq_one, comp_face_zero, comp_face_one]
  rfl

lemma eval_d_edge (h : ((1 : ℕ) : ℤ) = i) (c : (cochain A X).E 0)
    (p : Path x y) :
    eval 1 h ((cochain A X).d (by omega) c) (edge p) =
      evalZero c y - evalZero c x := by rw [eval_d_zero, edge_source, edge_target]

lemma cycle_zero_iff (c : (cochain A X).E 0) :
    (cochain A X).Cycle c ↔ ∀ x y, Joined x y → evalZero c x = evalZero c y := by
  rw [Cx.cycle_iff (j := 1) (by decide)]
  constructor
  · rintro h x y ⟨p⟩
    symm; rw [← sub_eq_zero, ← eval_d_edge (i := 1) (by rfl) c p, h]; rfl
  · intro h
    refine eval_ext 1 (by rfl) fun s => ?_
    rw [eval_d_zero, h _ _ ⟨(toPath s).symm⟩, sub_self]; rfl

lemma SS.zero_bdry {K : SSet.{0}} {c : (SS.cochain A K).E 0}
    (h : (SS.cochain A K).Bdry c) : c = 0 := by
  obtain ⟨x,rfl⟩ := h.exists_d_eq (i := -1) (by decide)
  have := SS.isGE (A := A) (K := K) (-1) (by decide)
  rw [Subsingleton.elim x 0, map_zero]

/-- Evaluate a degree-zero class at a point. -/
def value (x : X) : cohom A X 0 →+ A :=
  (cochain A X).desc (fun c => evalZero c x) (by simp) (fun c hc => by rw [SS.zero_bdry hc]; rfl)

@[simp] lemma value_cl (x : X) {c : (cochain A X).E 0} (hc : (cochain A X).Cycle c) :
    value x ((cochain A X).cl c) = evalZero c x :=
  Cx.desc_cl _ _ _ hc

@[simp] lemma value_constClass (x : X) (a : A) : value x (constClass X a) = a := by
  rw [← cl_aug, value_cl x (cycle_aug _), evalZero_aug]

lemma value_ext {a b : cohom A X 0} (h : ∀ x, value x a = value x b) : a = b := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  obtain ⟨d,hd,rfl⟩ := Cx.cl_surj b
  exact congrArg _ (evalZero.injective (funext fun x =>
    (value_cl x hc).symm.trans ((h x).trans (value_cl x hd))))

lemma value_joined (a : cohom A X 0) (h : Joined x y) : value x a = value y a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [value_cl x hc, value_cl y hc]
  exact (cycle_zero_iff _).mp hc _ _ h

@[simp] lemma value_pull (f : C(X,Y)) (a : cohom A Y 0) (x) :
    value x ((pull A f).H 0 a) = value (f x) a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, value_cl _ (hc.map _), value_cl _ hc, evalZero_pull]

@[simp] lemma value_post (f : A →+ B) (a : cohom A X 0) (x) :
    value x ((post X f).H 0 a) = f (value x a) := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, value_cl _ (hc.map _), value_cl _ hc, evalZero_post]

@[simp] lemma value_smul [Module R A] (r : R) (a : cohom A X 0) (x) :
    value x (r • a) = r • value x a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [← Cx.cl_smul _ hc, value_cl _ (hc.smul r), value_cl _ hc, evalZero_smul]; rfl

lemma exists_value (f : X → A) (h : ∀ x y, Joined x y → f x = f y) :
    ∃ a : cohom A X 0, ∀ x, value x a = f x := by
  have c : (cochain A X).Cycle (evalZero.symm f) := by
    rwa [cycle_zero_iff, AddEquiv.apply_symm_apply]
  exact ⟨_,fun x => (value_cl x c).trans (by rw [AddEquiv.apply_symm_apply])⟩

/-- Degree zero cohomology is functions on path components. -/
def valueEquiv : cohom A X 0 ≃+ (ZerothHomotopy X → A) :=
  AddEquiv.ofBijective
    ({ toFun := fun a => ZerothHomotopy.lift (fun x => value x a)
         (fun _ _ p => value_joined a ⟨p⟩)
       map_zero' := funext (ZerothHomotopy.rec fun x => map_zero (value x))
       map_add' := fun a b => funext (ZerothHomotopy.rec fun x => map_add (value x) a b) } :
       cohom A X 0 →+ (ZerothHomotopy X → A))
    ⟨fun _ _ e => value_ext (fun x => congrFun e (.mk x)), fun f => by
      obtain ⟨a,ha⟩ := exists_value (fun x => f (.mk x))
        (fun _ _ p => congrArg f (ZerothHomotopy.sound p.some))
      exact ⟨a, funext (ZerothHomotopy.rec ha)⟩⟩

@[simp] lemma valueEquiv_mk (a : cohom A X 0) (x : X) :
    valueEquiv a (.mk x) = value x a := rfl

def valueLinearEquiv [Module R A] : cohom A X 0 ≃ₗ[R] (ZerothHomotopy X → A) where
  __ := valueEquiv
  map_smul' r a := funext (ZerothHomotopy.rec fun x => value_smul r a x)

lemma constClass_injective [Nonempty X] :
    Function.Injective (constClass (A := A) X) :=
  Function.LeftInverse.injective (g := value (Classical.arbitrary X)) (value_constClass _)

section
variable [PathConnectedSpace X]

lemma constClass_value (x : X) (a : cohom A X 0) :
    constClass X (value x a) = a :=
  value_ext (fun _ => (value_constClass ..).trans
    (value_joined _ (PathConnectedSpace.joined ..)))

lemma constClass_bijective :
    Function.Bijective (constClass (A := A) X) :=
  ⟨constClass_injective, fun a => ⟨_,constClass_value (Classical.arbitrary X) a⟩⟩

variable (R A X)

/-- Degree zero cohomology of a path-connected space. -/
def constEquiv [Module R A] : A ≃ₗ[R] cohom A X 0 :=
  LinearEquiv.ofBijective
    { (constClass X : A →+ cohom A X 0) with map_smul' := constClass_smul }
    constClass_bijective

@[simp] lemma constEquiv_apply [Module R A] (a : A) : constEquiv X A R a = constClass X a := rfl

end

lemma cohom_subsingleton_unit (hi : i ≠ 0) : Subsingleton (cohom A Unit i) := by
  rw [Cx.exact_iff]
  cases i with
  | negSucc n =>
    intro c hc
    rw [Subsingleton.elim c 0]
    exact Cx.bdry_zero
  | ofNat n =>
    cases n with
    | zero => exact (hi rfl).elim
    | succ n =>
      intro c hc
      let a := eval (n+1) rfl c (ContinuousMap.const _ ())
      have ea (s) : eval (n+1) rfl c s = a := congrArg _ (Subsingleton.elim ..)
      have e := (cycle_iff (n+1) rfl _).mp hc (ContinuousMap.const _ ())
      simp only [ea] at e
      rw [altSum_succ, sub_eq_zero] at e
      refine (Cx.bdry_iff (i := n) (by rfl) c).mpr
        ⟨(eval n rfl).symm (fun _ => a), eval_ext (n+1) rfl (fun s => ?_)⟩
      rw [eval_d, AddEquiv.apply_symm_apply,ea]
      exact e.symm

lemma pull_qiso_equiv (e : ContinuousMap.HomotopyEquiv X Y) :
    (pull A e.toFun).Qiso :=
  pull_qiso_homotopy e.invFun e.left_inv e.right_inv

lemma cohom_subsingleton_contractible [ContractibleSpace X] (hi : i ≠ 0) :
    Subsingleton (cohom A X i) := by
  have := cohom_subsingleton_unit (A := A) hi
  exact (pull_qiso_equiv (A := A) (ContractibleSpace.hequiv_unit X).some.symm i).1.subsingleton

lemma pull_qiso_contractible [ContractibleSpace X] [ContractibleSpace Y] (f : C(X,Y)) :
    (pull A f).Qiso := by
  intro i
  by_cases h : i = 0
  · subst i
    have hx := constClass_bijective (X := X) (A := A)
    have hy := constClass_bijective (X := Y) (A := A)
    exact (Function.Bijective.of_comp_iff _ hy).mp (by
      rw [show ((pull A f).H 0) ∘ (constClass Y) = constClass X from funext (pull_constClass f)]
      exact hx)
  · have := cohom_subsingleton_contractible (X := X) (A := A) h
    have := cohom_subsingleton_contractible (X := Y) (A := A) h
    exact ⟨fun _ _ _ => Subsingleton.elim .., fun _ => ⟨0, Subsingleton.elim ..⟩⟩

end OAI.NumberTheory.Transcendence.Betti
