module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Path
public import OAI.NumberTheory.Transcendence.Geo.Betti.Relative

/-!
# Relative path evaluation

Paths with endpoints on the boundary pair with first relative cohomology.
Together with loops they suffice for detection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Betti
open Cx.fiber

variable {X Y D E : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace D] [TopologicalSpace E]
  {A B : Type} [AddCommGroup A] [AddCommGroup B]
  {R : Type} [Ring R]
  (u : C(D,X)) {x y z : D}

/-- Boundary correction of a relative one-cochain. -/
def relCorrection : (relCochain A u).E 1 →+ (cochain A D).E 0 := snd

lemma relCorrection_d (b : (relCochain A u).E 0) :
    relCorrection u ((relCochain A u).d (by decide) b) =
      (pull A u).f 0 (fst b) := by
  have hb : snd b = 0 := (isGE _ (by decide)).allEq _ _
  have e := snd_d (j := 1) (by decide) b
  rw [hb,map_zero,sub_zero] at e
  exact e

/-- Evaluate relative cohomology on a path with lifts of the endpoints. -/
def relValue (p : Path (u x) (u y)) : relCohom A u 1 →+ A :=
  (relCochain A u).desc (fun c =>
    pathEval p (fst c) + evalZero (relCorrection u c) x - evalZero (relCorrection u c) y) (by
      intros; simp only [map_add, Pi.add_apply]; abel) (by
        intro c hc
        obtain ⟨b,rfl⟩ := hc.exists_d_eq (i := 0) (by decide)
        rw [fst_d, pathEval_d, relCorrection_d]
        simp)

variable {u} {c : (relCochain A u).E 1}

lemma rel_cycle_one_iff :
    (relCochain A u).Cycle c ↔ (cochain A X).Cycle (fst c) ∧
      (pull A u).f 1 (fst c) = (cochain A D).d (by decide) (relCorrection u c) :=
  Cx.fiber.cycle_iff _

lemma relValue_cl (p : Path (u x) (u y)) (hc : (relCochain A u).Cycle c) :
    relValue u p ((relCochain A u).cl c) =
      pathEval p (fst c) + evalZero (relCorrection u c) x - evalZero (relCorrection u c) y :=
  Cx.desc_cl _ _ _ hc

variable (u)

lemma relValue_loop (p : Path (u x) (u x)) (a : relCohom A u 1) :
    relValue u p a = loopValue p ((π (pull A u)).H 1 a) := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [relValue_cl p hc, add_sub_cancel_right, Cx.Hom.H_cl _ hc,
    loopValue_cl _ (hc.map _)]
  rfl

lemma relValue_homotopic {p q : Path (u x) (u y)} (h : p.Homotopic q) :
    relValue (A := A) u p = relValue u q := by
  refine Cx.H_ext fun _ hc => ?_
  rw [relValue_cl _ hc, relValue_cl _ hc, pathEval_homotopic (rel_cycle_one_iff.mp hc).1 h]

@[simp] lemma relValue_trans (p : Path (u x) (u y)) (q : Path (u y) (u z))
    (a : relCohom A u 1) :
    relValue u (p.trans q) a = relValue u p a + relValue u q a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  simp only [relValue_cl _ hc, pathEval_trans (rel_cycle_one_iff.mp hc).1]
  abel

@[simp] lemma relValue_symm (p : Path (u x) (u y)) (a : relCohom A u 1) :
    relValue u p.symm a = -relValue u p a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  simp only [relValue_cl _ hc, pathEval_symm (rel_cycle_one_iff.mp hc).1]
  abel

@[simp] lemma relValue_refl (x) (a : relCohom A u 1) :
    relValue u (.refl (u x)) a = 0 := by rw [relValue_loop, loopValue_refl]

lemma relValue_map (p : Path x y) (a : relCohom A u 1) :
    relValue u (p.map u.continuous) a = 0 := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [relValue_cl _ hc, ← pathEval_pull, (rel_cycle_one_iff.mp hc).2, pathEval_d]
  abel

@[simp] lemma relValue_δ (p : Path (u x) (u y)) (a : cohom A D 0) :
    relValue u p (δ (pull A u) (by decide) a) = value y a - value x a := by
  obtain ⟨b,hb,rfl⟩ := Cx.cl_surj a
  rw [value_cl _ hb, value_cl _ hb, δ_cl (by decide) hb,
    relValue_cl _ (cycle_δ_mk (by decide) hb)]
  change pathEval p 0 + evalZero (-b) x - evalZero (-b) y = _
  simp; abel

lemma relCorrection_smul [Module R A] (r : R) (c : (relCochain A u).E 1) :
    relCorrection u (r • c) = r • relCorrection u c := rfl

@[simp] lemma relValue_smul [Module R A] (r : R) (p : Path (u x) (u y))
    (a : relCohom A u 1) :
    relValue u p (r • a) = r • relValue u p a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [← Cx.cl_smul _ hc, relValue_cl _ (hc.smul r), relValue_cl _ hc]
  simp [relCorrection_smul, smul_sub, smul_add]

@[simp] lemma relCorrection_post (φ : A →+ B) (c : (relCochain A u).E 1) :
    relCorrection u ((relPost u φ).f _ c) = (post _ φ).f _ (relCorrection u c) := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma relValue_post (p : Path (u x) (u y)) (φ : A →+ B) (a : relCohom A u 1) :
    relValue u p ((relPost u φ).H 1 a) = φ (relValue u p a) := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, relValue_cl _ (hc.map _), relValue_cl _ hc]
  simp

section
variable (v : C(E,Y)) (f : C(X,Y)) (g : C(D,E)) (w : f.comp u = v.comp g)

@[simp] lemma relCorrection_pull (c : (relCochain A v).E 1) :
    relCorrection u ((relPull A u v f g w).f _ c) = (pull _ g).f _ (relCorrection v c) := rfl

lemma relValue_pull (p : Path (u x) (u y)) (q : Path (v (g x)) (v (g y)))
    (h : ∀ t, f (p t) = q t) (a : relCohom A v 1) :
    relValue u p ((relPull A u v f g w).H 1 a) = relValue v q a := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [Cx.Hom.H_cl _ hc, relValue_cl _ (hc.map _), relValue_cl _ hc]
  simp [pathEval_congr (p := p.map f.continuous) h]

end

lemma exists_pull_value (a : cohom A D 0)
    (h : ∀ x y, Joined (u x) (u y) → value x a = value y a) :
    ∃ b, (pull A u).H 0 b = a := by
  let k (x : D) := ZerothHomotopy.mk (u x)
  let f := Function.extend k (fun x => value x a) (0 : ZerothHomotopy X → A)
  have hf : Function.FactorsThrough (fun x => value x a) k :=
    fun _ _ e => h _ _ (Quotient.exact e)
  refine ⟨valueEquiv.symm f, value_ext (fun x => ?_)⟩
  rw [value_pull, ← valueEquiv_mk, AddEquiv.apply_symm_apply]
  exact hf.extend_apply _ x

/-- Joint detection by relative values and forgetting the boundary.
Thus paths (plus loops in the ambient) suffice. -/
lemma relValue_ext {a b : relCohom A u 1}
    (h : (π (pull A u)).H 1 a = (π (pull A u)).H 1 b)
    (g : ∀ x y (p : Path (u x) (u y)), relValue u p a = relValue u p b) : a = b := by
  obtain ⟨c,hc⟩ := ((les (pull A u)).left (show (0:ℤ)+1=1 by decide) (a-b)).mp
    (by rw [map_sub,h,sub_self])
  rw [← sub_eq_zero, ← hc, (les _).right _ c]
  refine exists_pull_value u c fun x y j => ?_
  symm
  rw [← sub_eq_zero, ← relValue_δ u j.some c, hc, map_sub,g,sub_self]

/-- If each component meets the boundary, paths alone suffice. -/
lemma relValue_ext_meets (meet : ∀ z, ∃ x, Joined (u x) z)
    {a b : relCohom A u 1} (g : ∀ x y (p : Path (u x) (u y)), relValue u p a = relValue u p b) :
    a = b := by
  refine relValue_ext u (loopValue_ext (fun z q => ?_)) g
  obtain ⟨x,⟨p⟩⟩ := meet z
  rw [← loopValue_conj p q, ← relValue_loop, ← relValue_loop, g]

/-- Based paths alone, on path-connected spaces. -/
lemma relValue_ext_based [PathConnectedSpace X] {a b : relCohom A u 1}
    (g : ∀ y (p : Path (u x) (u y)), relValue u p a = relValue u p b) :
    a = b := by
  refine relValue_ext_meets u (fun _ => ⟨x,PathConnectedSpace.joined ..⟩) (fun y z p => ?_)
  let q := PathConnectedSpace.somePath (u x) (u y)
  have h := g _ (q.trans p)
  rw [relValue_trans, relValue_trans, g] at h
  exact add_left_cancel h

/-! ### Cycles -/

def pointChain (t : X) : A →+ ((frame X).gen 0 →₀ A) :=
  Finsupp.singleAddHom (gen 0 (by rfl) (point t))

def edgeChain {s t : X} (p : Path s t) : A →+ ((frame X).gen 1 →₀ A) :=
  Finsupp.singleAddHom (gen 1 (by rfl) (edge p))

lemma isCycle_zeroDegree (b : (frame X).gen 0 →₀ A) : (frame X).IsCycle b :=
  SS.boundary_zero _ rfl _

@[simp] lemma push_pointChain (f : C(X,Y)) (t : X) (a : A) :
    (frameMap f).push (pointChain t a) = pointChain (f t) a := push_gen ..

@[simp] lemma push_edgeChain (f : C(X,Y)) {s t} (p : Path s t) (a : A) :
    (frameMap f).push (edgeChain p a) = edgeChain (p.map f.continuous) a := push_gen ..

lemma boundary_edgeChain {s t : X} (p : Path s t) (a : A) :
    (frame X).boundary (by decide) (edgeChain p a) = pointChain t a - pointChain s a := by
  refine (boundary_gen (n := 0) ..).trans ?_
  rw [altSum_succ, altSum_succ, altSum_nil, sub_zero, Fin.succ_zero_eq_one,
    comp_face_zero, comp_face_one, edge_source, edge_target]
  rfl

lemma isCycle_edgeChain {s : X} (p : Path s s) (a : A) :
    (frame X).IsCycle (edgeChain p a) :=
  (boundary_edgeChain p a).trans (sub_self _)

def relEdgeChain (p : Path (u x) (u y)) (a : A) : (relFrame u).gen 1 →₀ A :=
  relChainMk u (edgeChain p a)
    ((pointChain x a - pointChain y a) : (frame D).gen 0 →₀ A)

lemma isCycle_relEdgeChain (p : Path (u x) (u y)) (a : A) :
    (relFrame u).IsCycle (relEdgeChain u p a) := by
  refine (isCycle_relChainMk ..).mpr ⟨?_, isCycle_zeroDegree _⟩
  change (frame X).boundary (i := 0) (by decide) (edgeChain p a) +
    (frameMap u).push (pointChain x a - pointChain y a) = 0
  rw [boundary_edgeChain, map_sub, push_pointChain, push_pointChain]
  abel

variable {G : Type} [AddCommGroup G] (m : A →+ B →+ G)

lemma pair_pointChain (b : (cochain A X).E 0) (s : X) (w : B) :
    (frame X).pair m b (pointChain s w) = m (evalZero b s) w :=
  Frame.pair_single ..

lemma pair_edgeChain (b : (cochain A X).E 1) {s t : X} (p : Path s t) (w : B) :
    (frame X).pair m b (edgeChain p w) = m (pathEval p b) w :=
  Frame.pair_single ..

lemma cycleEval_pointChain (s : X) (w : B) (a : cohom A X 0) :
    (frame X).cycleEval m (pointChain s w) a = m (value s a) w := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [value_cl _ hc]
  exact (Frame.cycleEval_cl _ _ (isCycle_zeroDegree _) hc).trans (pair_pointChain ..)

lemma cycleEval_edgeChain {s : X} (p : Path s s) (w : B) (a : cohom A X 1) :
    (frame X).cycleEval m (edgeChain p w) a = m (loopValue p a) w := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [loopValue_cl _ hc]
  exact (Frame.cycleEval_cl _ _ (isCycle_edgeChain ..) hc).trans (pair_edgeChain ..)

lemma cycleEval_relEdgeChain (p : Path (u x) (u y)) (w : B) (a : relCohom A u 1) :
    (relFrame u).cycleEval m (relEdgeChain u p w) a = m (relValue u p a) w := by
  obtain ⟨c,hc,rfl⟩ := Cx.cl_surj a
  rw [relValue_cl _ hc]
  refine (Frame.cycleEval_cl _ _ (isCycle_relEdgeChain ..) hc).trans
    ((Frame.cone.pair_chainMk ..).trans ?_)
  change (frame X).pair m (fst c) (edgeChain p w) +
    (frame D).pair m (relCorrection u c) (pointChain x w - pointChain y w) = _
  rw [map_sub, pair_pointChain, pair_pointChain, pair_edgeChain, map_sub, map_add,
    AddMonoidHom.sub_apply, AddMonoidHom.add_apply]
  abel

end OAI.NumberTheory.Transcendence.Betti
