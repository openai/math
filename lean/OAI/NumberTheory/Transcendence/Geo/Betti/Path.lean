module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Point
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected

/-!
# Path evaluation and first cohomology

`pathEval p c` evaluates a one-cochain at the singular simplex attached
to a path from its source to its target; `loopValue` pairs loops with
cohomology. We identify H¹ on path-connected spaces with additive
homomorphisms on the fundamental group via this pairing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {x y z : X}
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {R : Type} [Ring R]

/-- Evaluate on the simplex of a path. -/
def pathEval (p : Path x y) : (cochain A X).E 1 →+ A where
  toFun c := eval 1 (by rfl) c (edge p)
  map_zero' := rfl
  map_add' _ _ := rfl

variable {c : (cochain A X).E 1}

lemma pathEval_apply (p : Path x y) (c : (cochain A X).E 1) :
    pathEval p c = eval 1 (by rfl) c (edge p) := rfl

@[simp] lemma pathEval_smul [Module R A] (r : R) (p : Path x y) (c : (cochain A X).E 1) :
    pathEval p (r • c) = r • pathEval p c := rfl

@[simp] lemma pathEval_pull (f : C(X,Y)) (p : Path x y) (c : (cochain A Y).E 1) :
    pathEval p ((pull A f).f 1 c) = pathEval (p.map f.continuous) c := rfl

@[simp] lemma pathEval_post (f : A →+ B) (p : Path x y) (c : (cochain A X).E 1) :
    pathEval p ((post X f).f 1 c) = f (pathEval p c) := rfl

@[simp] lemma pathEval_d (p : Path x y) (b : (cochain A X).E 0) :
    pathEval p ((cochain A X).d (by decide) b) = evalZero b y - evalZero b x :=
  eval_d_edge _ b p

@[simp] lemma pathEval_cast {x' y'} (hx : x' = x) (hy : y' = y) (p : Path x y) :
    pathEval (A := A) (p.cast hx hy) = pathEval p := rfl

lemma pathEval_congr {x' y'} {p : Path x y} {q : Path x' y'} (h : ∀ t, p t = q t) :
    pathEval (A := A) p = pathEval q := by
  have e : edge p = edge q := ContinuousMap.ext fun _ => h _
  exact AddMonoidHom.ext fun _ => by rw [pathEval_apply, pathEval_apply,e]

lemma pathEval_ext {d : (cochain A X).E 1}
    (h : ∀ ⦃x y⦄ (p : Path x y), pathEval p c = pathEval p d) : c = d :=
  eval_ext 1 (by rfl) fun s => by rw [← edge_toPath s]; exact h _

open scoped unitInterval

private lemma primitive [ContractibleSpace Y] (hc : (cochain A X).Cycle c) (f : C(Y,X)) :
    ∃ v : Y → A, ∀ ⦃x y⦄ (p : Path x y) (q : I → Y), Continuous q →
      (∀ t, f (q t) = p t) → pathEval p c = v (q 1) - v (q 0) := by
  obtain ⟨b,hb⟩ := (Cx.exact_iff.mp (cohom_subsingleton_contractible (by decide)) _
      (hc.map (pull A f))).exists_d_eq (i := 0) (by decide)
  refine ⟨evalZero b, fun x y p q hq e => ?_⟩
  let q' : Path (q 0) (q 1) := ⟨⟨q,hq⟩, rfl, rfl⟩
  rw [← pathEval_d q' b, hb, pathEval_pull,
    pathEval_congr (p := q'.map f.continuous) (q := p) e]

lemma pathEval_refl (hc : (cochain A X).Cycle c) (x : X) :
    pathEval (Path.refl x) c = 0 := by
  obtain ⟨_,hv⟩ := primitive hc (ContinuousMap.const Unit x)
  exact (hv _ (fun _ => ()) continuous_const (fun _ => rfl)).trans (sub_self _)

lemma contractible_interval : ContractibleSpace I :=
  (convex_Icc (𝕜 := ℝ) (0 : ℝ) 1).contractibleSpace ⟨0,unitInterval.zero_mem⟩

attribute [local instance] contractible_interval

lemma pathEval_homotopic (hc : (cochain A X).Cycle c) {p q : Path x y} (h : p.Homotopic q) :
    pathEval p c = pathEval q c := by
  obtain ⟨F⟩ := h
  obtain ⟨v,hv⟩ := primitive hc F.toContinuousMap
  have h0 := hv (Path.refl x) (fun t => (t,0)) (by fun_prop) F.source
  have h1 := hv (Path.refl y) (fun t => (t,1)) (by fun_prop) F.target
  rw [pathEval_refl hc, eq_comm, sub_eq_zero] at h0 h1
  rw [hv p (fun t => (0,t)) (by fun_prop) F.map_zero_left,
      hv q (fun t => (1,t)) (by fun_prop) F.map_one_left, h0, h1]

lemma pathEval_symm (hc : (cochain A X).Cycle c) (p : Path x y) :
    pathEval p.symm c = -pathEval p c := by
  obtain ⟨v,hv⟩ := primitive hc p.toContinuousMap
  rw [hv p.symm unitInterval.symm (by fun_prop) (fun _ => rfl),
      hv p id continuous_id (fun _ => rfl)]
  simp

lemma pathEval_trans (hc : (cochain A X).Cycle c) (p : Path x y) (q : Path y z) :
    pathEval (p.trans q) c = pathEval p c + pathEval q c := by
  obtain ⟨v,hv⟩ := primitive hc (p.trans q).toContinuousMap
  let half (t : I) : I := ⟨t.val/2, by
    constructor <;> linarith [t.property.1,t.property.2]⟩
  have h {x y z : X} (p : Path x y) (q : Path y z) (t) : p.trans q (half t) = p t := by
    rw [Path.trans_apply, dite_eq_left (show t.val/2 ≤ _ by linarith [t.property.2])]
    exact congrArg p (Subtype.ext (show 2 * (t.val / 2) = _ by ring))
  have hp := hv p half (by unfold half; fun_prop) (h p q)
  have hq := hv q.symm (fun t => unitInterval.symm (half t)) (by unfold half; fun_prop) (by
    intro t
    change (p.trans q).symm (half t) = _
    rw [Path.trans_symm]; exact h _ _ _)
  have h0 : half 0 = 0 := Subtype.ext (by simp [half])
  have h1 : unitInterval.symm (half 1) = half 1 := Subtype.ext (by norm_num [half])
  rw [h0] at hp
  rw [pathEval_symm hc, h0, unitInterval.symm_zero, h1] at hq
  rw [hv (p.trans q) id continuous_id (fun _ => rfl), hp, ← neg_neg (pathEval q c), hq]
  simp only [id_eq]
  abel

/-- Conversely, path-invariant additive assignments are precisely cocycles. -/
lemma cycle_of_pathEval
    (trans : ∀ ⦃x y z⦄ (p : Path x y) (q : Path y z),
      pathEval (p.trans q) c = pathEval p c + pathEval q c)
    (hom : ∀ ⦃x y⦄ ⦃p q : Path x y⦄, p.Homotopic q → pathEval p c = pathEval q c) :
    (cochain A X).Cycle c := by
  have : ContractibleSpace (simplex 2) :=
    (BarycentricSimplex.convex _).contractibleSpace ⟨_, (vertex 0).property⟩
  rw [cycle_iff 1 (by rfl)]
  intro s
  let path (j : Fin 3) :
      Path (vertex (j.succAbove 0)) (vertex (j.succAbove 1)) :=
    (toPath (face j)).cast (face_vertex ..).symm (face_vertex ..).symm
  have read (j) : eval 1 (by rfl) c (s.comp (face j)) =
      pathEval ((path j).map s.continuous) c := by
    rw [pathEval_apply, edge_map s, edge_cast, edge_toPath]
  simp only [read]
  have h := SimplyConnectedSpace.paths_homotopic (path 1) ((path 2).trans (path 0))
  rw [altSum_succ, altSum_succ, altSum_succ, altSum_nil]
  have hh := hom (h.map s)
  erw [Path.map_trans, trans] at hh
  rw [sub_zero, sub_eq_zero, eq_sub_iff_add_eq, add_comm]
  exact hh.symm

/-- Any assignment to paths gives a 1-cochain. -/
def ofPath (w : ∀ ⦃x y : X⦄, Path x y → A) : (cochain A X).E 1 :=
  (eval 1 (by rfl)).symm (fun s => w (toPath s))

@[simp] lemma pathEval_ofPath (w : ∀ ⦃x y : X⦄, Path x y → A) (p : Path x y) :
    pathEval p (ofPath w) = w p := by
  have h {x' y'} (e : x' = x) (f : y' = y) : w (p.cast e f) = w p := by
    subst x'; subst y'; rfl
  rw [ofPath, pathEval_apply, AddEquiv.apply_symm_apply, toPath_edge,h]

/-! ### Loops -/

/-- Evaluate cohomology on a loop. -/
def loopValue (p : Path x x) : cohom A X 1 →+ A :=
  (cochain A X).desc (pathEval p) (fun _ _ _ _ => map_add ..) (by
    intro _ h; obtain ⟨b,rfl⟩ := h.exists_d_eq (i := 0) (by decide); simp)

@[simp] lemma loopValue_cl (p : Path x x) (hc : (cochain A X).Cycle c) :
    loopValue p ((cochain A X).cl c) = pathEval p c :=
  Cx.desc_cl _ _ _ hc

@[simp] lemma loopValue_pull (f : C(X,Y)) (p : Path x x) (a : cohom A Y 1) :
    loopValue p ((pull A f).H 1 a) = loopValue (p.map f.continuous) a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, loopValue_cl _ (hc.map _), loopValue_cl _ hc, pathEval_pull]

@[simp] lemma loopValue_post (f : A →+ B) (p : Path x x) (a : cohom A X 1) :
    loopValue p ((post X f).H 1 a) = f (loopValue p a) := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, loopValue_cl _ (hc.map _), loopValue_cl _ hc, pathEval_post]

@[simp] lemma loopValue_smul [Module R A] (r : R) (p : Path x x) (a : cohom A X 1) :
    loopValue p (r • a) = r • loopValue p a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [← Cx.cl_smul r hc, loopValue_cl _ (hc.smul r), loopValue_cl _ hc, pathEval_smul]

@[simp] lemma loopValue_cast {x'} (p : Path x x) (h : x' = x) :
    loopValue (A := A) (p.cast h h) = loopValue p := by subst x'; rfl

lemma loopValue_congr {p : Path x x} {q : Path y y} (h : ∀ t, p t = q t) :
    loopValue (A := A) p = loopValue q := by
  obtain rfl : x = y := by simpa using h 0
  rw [Path.ext (funext h)]

lemma loopValue_homotopic {p q : Path x x} (h : p.Homotopic q) :
    loopValue (A := A) p = loopValue q := by
  refine Cx.H_ext fun _ hc => ?_
  rw [loopValue_cl _ hc, loopValue_cl _ hc, pathEval_homotopic hc h]

@[simp] lemma loopValue_trans (p q : Path x x) (a : cohom A X 1) :
    loopValue (p.trans q) a = loopValue p a + loopValue q a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  simp only [loopValue_cl _ hc, pathEval_trans hc]

@[simp] lemma loopValue_refl (x : X) (a : cohom A X 1) : loopValue (Path.refl x) a = 0 := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [loopValue_cl _ hc, pathEval_refl hc]

@[simp] lemma loopValue_symm (p : Path x x) (a : cohom A X 1) :
    loopValue p.symm a = -loopValue p a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  simp only [loopValue_cl _ hc, pathEval_symm hc]

lemma loopValue_conj (p : Path x y) (q : Path y y) :
    loopValue (A := A) ((p.trans q).trans p.symm) = loopValue q := by
  refine Cx.H_ext fun _ hc => ?_
  simp only [loopValue_cl _ hc, pathEval_trans hc, pathEval_symm hc]
  abel

lemma bdry_of_pathEval_loops (hc : (cochain A X).Cycle c)
    (h : ∀ (x : X) (p : Path x x), pathEval p c = 0) :
    (cochain A X).Bdry c := by
  choose b hb using ZerothHomotopy.mk_surjective (X := X)
  have j (x : X) : Joined (b (ZerothHomotopy.mk x)) x :=
    Quotient.exact (hb _)
  let l (x : X) := (j x).some
  refine (Cx.bdry_iff (i := 0) (by decide) _).mpr
    ⟨evalZero.symm (fun x => pathEval (l x) c), pathEval_ext fun x y p => ?_⟩
  rw [pathEval_d, AddEquiv.apply_symm_apply]
  have e := h _ (((l x).trans p).trans
    ((l y).symm.cast rfl (congrArg b (ZerothHomotopy.sound p))))
  rw [pathEval_trans hc, pathEval_trans hc, pathEval_cast, pathEval_symm hc,
    ← sub_eq_add_neg, sub_eq_zero] at e
  rw [← e, add_sub_cancel_left]

lemma loopValue_ext {a b : cohom A X 1}
    (h : ∀ (x : X) (p : Path x x), loopValue p a = loopValue p b) : a = b := by
  obtain ⟨c,hc,e⟩ := Cx.cl_surj (a - b)
  rw [← sub_eq_zero, ← e, Cx.cl_eq_zero hc]
  exact bdry_of_pathEval_loops hc fun _ p => by
    rw [← loopValue_cl p hc, e, map_sub, h, sub_self]

lemma loopValue_ext_based [PathConnectedSpace X] {a b : cohom A X 1}
    (h : ∀ p : Path x x, loopValue p a = loopValue p b) : a = b := by
  refine loopValue_ext fun y q => ?_
  rw [← loopValue_conj (PathConnectedSpace.somePath x y) q, h]

/-! ### Identification with fundamental group characters -/

/-- Class of a loop in the fundamental group, written additively.
Caution: this uses reverse concatenation for addition, as in Mathlib. -/
def loopClass (p : Path x x) : Additive (FundamentalGroup X x) :=
  Additive.ofMul (FundamentalGroup.fromPath ⟦p⟧)

lemma loopClass_surjective : Function.Surjective (loopClass (x := x)) := fun q =>
  Quotient.exists_rep (FundamentalGroup.toPath q.toMul)

@[simp] lemma loopClass_trans (p q : Path x x) :
    loopClass (p.trans q) = loopClass q + loopClass p := rfl

@[simp] lemma loopClass_refl : loopClass (.refl x) = 0 := rfl

@[simp] lemma loopClass_symm (p : Path x x) :
    loopClass p.symm = -loopClass p := rfl

def fundamentalValue (x : X) (u : Additive (FundamentalGroup X x)) : cohom A X 1 →+ A :=
  Quotient.lift loopValue (fun _ _ h => loopValue_homotopic h)
    (FundamentalGroup.toPath u.toMul)

@[simp] lemma fundamentalValue_class (p : Path x x) :
    fundamentalValue (A := A) x (loopClass p) = loopValue p := rfl

def character (x : X) : cohom A X 1 →+ (Additive (FundamentalGroup X x) →+ A) where
  toFun a :=
    { toFun := fun u => fundamentalValue x u a
      map_zero' := loopValue_refl x a
      map_add' := by
        intro u v
        obtain ⟨p,rfl⟩ := loopClass_surjective u
        obtain ⟨q,rfl⟩ := loopClass_surjective v
        exact (loopValue_trans q p a).trans (add_comm ..) }
  map_zero' := AddMonoidHom.ext fun u => map_zero (fundamentalValue x u)
  map_add' a b := AddMonoidHom.ext fun u => map_add (fundamentalValue x u) a b

@[simp] lemma character_class (a : cohom A X 1) (p : Path x x) :
    character x a (loopClass p) = loopValue p a := rfl

@[simp] lemma character_smul [Module R A] (r : R) (a : cohom A X 1) :
    character x (r • a) = r • character x a := by
  refine AddMonoidHom.ext fun u => ?_
  obtain ⟨p,rfl⟩ := loopClass_surjective u
  exact loopValue_smul ..

lemma character_pull (f : C(X,Y)) (a : cohom A Y 1)
    (u : Additive (FundamentalGroup X x)) :
    character x ((pull A f).H 1 a) u =
      character (f x) a (Additive.ofMul (FundamentalGroup.map f x u.toMul)) := by
  obtain ⟨p,rfl⟩ := loopClass_surjective u
  exact loopValue_pull ..

lemma character_post (f : A →+ B) (a : cohom A X 1)
    (u : Additive (FundamentalGroup X x)) :
    character x ((post X f).H 1 a) u = f (character x a u) := by
  obtain ⟨p,rfl⟩ := loopClass_surjective u
  exact loopValue_post ..

section
open Path.Homotopic.Quotient

variable {o : X} (l : ∀ x : X, Path o x)

private def closePath (p : Path x y) : Additive (FundamentalGroup X o) :=
  loopClass (((l x).trans p).trans (l y).symm)

private lemma closePath_as (p : Path x y) :
    FundamentalGroup.toPath (closePath l p).toMul =
      ((mk (l x)).trans (mk p)).trans (mk (l y)).symm := rfl

private lemma closePath_trans (p : Path x y) (q : Path y z) :
    closePath l (p.trans q) = closePath l q + closePath l p := by
  change FundamentalGroup.toPath (closePath l (p.trans q)).toMul =
      (FundamentalGroup.toPath (closePath l p).toMul).trans
        (FundamentalGroup.toPath (closePath l q).toMul)
  rw [closePath_as, closePath_as, closePath_as, mk_trans]
  simp only [trans_assoc]
  rw [← trans_assoc (mk (l y)).symm, symm_trans, refl_trans]

private lemma closePath_hom {p q : Path x y} (h : p.Homotopic q) :
    closePath l p = closePath l q := by
  change FundamentalGroup.toPath (closePath l p).toMul =
    FundamentalGroup.toPath (closePath l q).toMul
  rw [closePath_as, closePath_as, show mk p = mk q from Quotient.sound h]

end

variable [PathConnectedSpace X]

theorem character_bijective : Function.Bijective (character (A := A) x) := by
  constructor
  · exact fun _ _ e => loopValue_ext_based (x := x) (fun p => DFunLike.congr_fun e (loopClass p))
  intro χ
  let l := PathConnectedSpace.somePath x
  let c := ofPath (fun _ _ p => χ (closePath l p))
  have hc : (cochain A X).Cycle c := by
    apply cycle_of_pathEval
    · intro _ _ _ _ _
      simp only [c, pathEval_ofPath, closePath_trans, map_add]
      exact add_comm _ _
    · intro _ _ _ _ h
      simp only [c, pathEval_ofPath, closePath_hom l h]
  refine ⟨(cochain A X).cl c, AddMonoidHom.ext (fun u => ?_)⟩
  obtain ⟨p,rfl⟩ := loopClass_surjective u
  rw [character_class, loopValue_cl _ hc]
  simp only [c, pathEval_ofPath, closePath, loopClass_trans, loopClass_symm, map_add, map_neg]
  abel

/-- Evaluation identifies cohomology with characters. -/
def characterEquiv (x : X) [Module R A] :
    cohom A X 1 ≃ₗ[R] (Additive (FundamentalGroup X x) →+ A) :=
  LinearEquiv.ofBijective
    { character x with map_smul' := character_smul }
    character_bijective

@[simp] lemma characterEquiv_apply [Module R A] (a : cohom A X 1) :
    characterEquiv (R := R) x a = character x a := rfl

end OAI.NumberTheory.Transcendence.Betti
