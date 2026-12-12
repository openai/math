import OAI.RepresentationTheory.Graded.Restriction

/-!
Extending a comparison on free generators compatibly with group and form actions.
-/

/-! Action on both sides of the square. -/

namespace OAI.RepresentationTheory.Graded

noncomputable section

open scoped Classical TensorProduct
open Module

open OAI.Algebra.BigradedComplex Algebraic
open _root_.CategoryTheory OAI.CategoryTheory.DG

universe u v
variable {J : Type u} [Category.{v} J] [HasProjections J]
variable {P N G : Type} [Group P] [Group N] [Group G]
  {S : DilationGroup P} {R : DilationGroup N} {O : CoordinateRing G}
  {L : SlotSystem J} {B : SemidirectProduct S R O}
  {X Y : ChargedSystem.Doubled L S.O} {K : KernelSystem (L.exteriorAction B)}

open OAI.CategoryTheory.BigradedDG MonoidalCategory EntryTest
set_option backward.isDefEq.respectTransparency false
set_option genInjectivity false

variable {U V W : Type} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module ℂ U] [Module ℂ V] [Module ℂ W]
  {C : Complex ℂ U} {D : Complex ℂ V} {E : Complex ℂ W}

namespace DilationGroup.TwistingCochain
variable {A : Type} [Ring A] [_root_.Algebra ℂ A] {F : DGAlgebra ℂ A}
    {ρ : RationalRep R.O U} {l : R.O →ₗ[ℂ] A} (t : R.TwistingCochain F l)
      (h : R.CompatibleAction C ρ)

private abbrev tensorLeftMul (A U : Type) [Ring A] [_root_.Algebra ℂ A] [AddCommGroup U]
    [Module ℂ U] :
    A →ₗ[ℂ] (A ⊗[ℂ] U) →ₗ[ℂ] (A ⊗[ℂ] U) :=
  LinearMap.rTensorHom U ∘ₗ LinearMap.mul ℂ A

private theorem tensorLeftMul_tmul (a b : A) (u : U) :
    tensorLeftMul A U a (b ⊗ₜ[ℂ] u) = (a*b) ⊗ₜ[ℂ] u := rfl

def freeDgAction : DgAction F (t.cx h) where
  action := tensorLeftMul A U
  chainPairing := by
    constructor
    · rw [t.levels, graded₂_iff]
      intro z a u
      induction u with
      | add => simp only [map_add, *]
      | tmul b u =>
        rw [tensorLeftMul_tmul, scale_tmul, scale_tmul, tensorLeftMul_tmul]
        congr 1
        exact (underlyingGrading F).scale_mul z a b
    · intro a u
      induction u with
      | add => simp only [map_add, *]; abel
      | tmul b u =>
        obtain ⟨_, _, _, _, row⟩ := ρ.orbitExpansion u
        have fm : flipSign F.toGrading (a*b) =
            flipSign F.toGrading a * flipSign F.toGrading b := (underlyingGrading F).scale_mul _ _ _
        rw [tensorLeftMul_tmul, t.d_tmul h _ row, d_mul, fm, t.d_tmul h _ row]
        simp only [map_add, map_sum, tensorLeftMul_tmul, TensorProduct.add_tmul, mul_assoc,
            add_assoc]
  one u := by
    induction u with
    | add => simp only [map_add, *]
    | tmul => rw [tensorLeftMul_tmul, one_mul]
  mul a b u := by
    induction u with
    | add => simp only [map_add, *]
    | tmul => rw [tensorLeftMul_tmul, tensorLeftMul_tmul, tensorLeftMul_tmul, mul_assoc]

end DilationGroup.TwistingCochain

variable {P' N' G' : Type} [Group P'] [Group N'] [Group G']
  {S' : DilationGroup P'} {R' : DilationGroup N'} {O' : CoordinateRing G'}
    {B' : SemidirectProduct S' R' O'}
variable {P'' N'' G'' : Type} [Group P''] [Group N''] [Group G'']
  {S'' : DilationGroup P''} {R'' : DilationGroup N''} {O'' : CoordinateRing G''}
    {B'' : SemidirectProduct S'' R'' O''}

namespace SemidirectProduct
section
variable (B : SemidirectProduct S R O) {ρ : RationalRep S.O U} (h : S.CompatibleAction C ρ)

abbrev constantInclusion (R : DilationGroup N) (U : Type) [AddCommGroup U] [Module ℂ U] :
    U →ₗ[ℂ] R.Form True ⊗[ℂ] U :=
  TensorProduct.mk ℂ _ _ 1

def rowDgAction : DgAction (R.form True) (B.fullCE h) :=
  (R.twistingCochain_tau True).freeDgAction (B.compatibleAction h)

theorem actOn_tmul (a b : R.Form True) (u : U) :
    (B.rowDgAction h).action a (b ⊗ₜ[ℂ] u) = (a*b) ⊗ₜ[ℂ] u := rfl

theorem actOn_gen (a : R.Form True) (u : U) :
    (B.rowDgAction h).action a (constantInclusion R U u) = a ⊗ₜ[ℂ] u :=
  (B.actOn_tmul h a 1 u).trans (by rw [mul_one])

theorem diagonalAction_carries (g : G) :
    (B.rowDgAction h).Carries (B.rowDgAction h) (B.reductiveAction.forms True g)
      (B.diagonalAction ρ g) := by
  intro a u
  induction u with
  | add => simp only [map_add, *]
  | tmul => rw [actOn_tmul, diagonalAction_tmul, diagonalAction_tmul, actOn_tmul, B.reductiveAction.forms_mul]

theorem diagonalAction_gen (g : G) (u : U) :
    B.diagonalAction ρ g (constantInclusion R U u) = constantInclusion R U (ρ (B.con g) u) :=
  (B.diagonalAction_tmul g 1 u).trans (by rw [B.reductiveAction.forms_one]; rfl)

theorem extend_carries (t : DgAction (R.form True) D) (l : U →ₗ[ℂ] V) :
    (B.rowDgAction h).Carries t id (t.extend l) := by
  intro a u
  induction u with
  | add => simp only [map_add, *]
  | tmul => rw [actOn_tmul, DgAction.extend_tmul, DgAction.extend_tmul, t.mul]; rfl

theorem gen_ext
    {A : Type} [Ring A] [_root_.Algebra ℂ A] {F : DGAlgebra ℂ A}
    {t : DgAction F D} {k : R.Form True → A}
    {l m : R.Form True ⊗[ℂ] U →ₗ[ℂ] V}
    (cl : (B.rowDgAction h).Carries t k l) (cm : (B.rowDgAction h).Carries t k m)
    (e : ∀ u, l (constantInclusion R U u) = m (constantInclusion R U u)) :
    ∀ z, l z = m z := by
  intro z
  induction z with
  | add => simp only [map_add, *]
  | tmul => rw [← B.actOn_gen h, cl, cm, e]

theorem rowDgAction_self :
    (B.rowDgAction h).extend (constantInclusion R U) = LinearMap.id := by
  apply LinearMap.ext
  intro z
  induction z with
  | add => simp only [map_add, *]
  | tmul => exact B.actOn_gen h _ _

end

theorem Map.raw_carries (f : B.Map B') {ρ : RationalRep S'.O U} {σ : RationalRep S.O V}
    (h : S'.CompatibleAction C ρ) (k : S.CompatibleAction D σ) (l : U →ₗ[ℂ] V) :
    (B'.rowDgAction h).Carries (B.rowDgAction k) f.forms (f.raw l) := by
  intro a u
  induction u with
  | add => simp only [map_add, *]
  | tmul => rw [actOn_tmul, raw_tmul, raw_tmul, actOn_tmul, map_mul]

theorem coeff_carries (B : SemidirectProduct S R O) {ρ : RationalRep S.O U} {σ : RationalRep S.O V}
    (h : S.CompatibleAction C ρ) (k : S.CompatibleAction D σ) (l : U →ₗ[ℂ] V) :
    (B.rowDgAction h).Carries (B.rowDgAction k) id (l.lTensor _) := by
  intro a u
  induction u with
  | add => simp only [map_add, *]
  | tmul => rfl

end SemidirectProduct

namespace KoszulFunctor

theorem carries_comp
    {A₁ A₂ A₃ : Type}
    [Ring A₁] [Ring A₂] [Ring A₃] [_root_.Algebra ℂ A₁] [_root_.Algebra ℂ A₂] [_root_.Algebra ℂ A₃]
    {F₁ : DGAlgebra ℂ A₁} {F₂ : DGAlgebra ℂ A₂} {F₃ : DGAlgebra ℂ A₃}
    {s : DgAction F₁ C} {t : DgAction F₂ D} {r : DgAction F₃ E}
    {a : A₁ → A₂} {b : A₂ → A₃} {l : U →ₗ[ℂ] V} {m : V →ₗ[ℂ] W}
    (p : t.Carries r b m) (q : s.Carries t a l) :
    s.Carries r (b ∘ a) (m ∘ₗ l) := by
  intro x k
  simp only [LinearMap.comp_apply, Function.comp_apply]
  rw [q, p]

end KoszulFunctor

namespace ProductDiagram

section
variable (Q : ProductDiagram R R' R'')
  {V' : Type} [AddCommGroup V'] [Module ℂ V']
  {D' : Complex ℂ V'}
  {a : DgAction (R'.form True) C} {b : DgAction (R''.form True) D}
  {a' : DgAction (R'.form True) E} {b' : DgAction (R''.form True) D'}
  {s : DgAction (R.form True) (tensorCx C D)}
  {s' : DgAction (R.form True) (tensorCx E D')}

theorem TensorActionCompatible.relay
    (hs : Q.TensorActionCompatible a b s) (hs' : Q.TensorActionCompatible a' b' s')
    {k : R.Form True → R.Form True}
    {i : R'.Form True →ₗ[ℂ] R'.Form True}
    {j : R''.Form True →ₗ[ℂ] R''.Form True}
    (step : ∀ z, Q.split True (k z) =
      TensorProduct.map i j (Q.split True z))
    (gr : Graded.PreservesDegree (R''.formGrading True) (R''.formGrading True) j)
    {l : U →ₗ[ℂ] W} {m : V →ₗ[ℂ] V'}
    (p : a.Carries a' i l) (q : b.Carries b' j m)
    (gl : Graded.PreservesDegree C.toGrading E.toGrading l) :
    s.Carries s' k (TensorProduct.map l m) := by
  intro z t
  rw [hs, hs', step]
  generalize Q.split True z = w
  change R'.Form True ⊗[ℂ] R''.Form True at w
  refine tensor_ind_right (R''.formGrading True) w ?_ ?_ ?_
  · simp
  · intro _ _ _ _; simp only [map_add, LinearMap.add_apply, *]
  · intro d x y hy
    induction t with
    | add => simp only [map_add, *]
    | tmul u v =>
      rw [tensor_left _ _ hy, TensorProduct.map_tmul,
        TensorProduct.map_tmul, TensorProduct.map_tmul,
        tensor_left _ _ (gr hy), p, q, gl.scale]

variable {Q}

theorem TensorActionCompatible.relay_id
    (hs : Q.TensorActionCompatible a b s) (hs' : Q.TensorActionCompatible a' b' s')
    {l : U →ₗ[ℂ] W} {m : V →ₗ[ℂ] V'}
    (p : a.Carries a' id l) (q : b.Carries b' id m)
    (gl : Graded.PreservesDegree C.toGrading E.toGrading l) :
    s.Carries s' id (TensorProduct.map l m) :=
  TensorActionCompatible.relay Q hs hs' (i := LinearMap.id) (j := LinearMap.id)
    (fun z => by rw [TensorProduct.map_id]; rfl)
    (fun _ _ => id) p q gl

end

theorem split_ad (Q : ProductDiagram R R' R'')
    (f : B.Map B') (h : B.Map B'')
    (p : Q.fst.forms True = f.forms)
    (q : Q.snd.forms True = h.forms)
    (g : G) (u : R.Form True) :
    Q.split True (B.reductiveAction.forms True g u) =
      TensorProduct.map (B'.reductiveAction.forms True (f.g g)) (B''.reductiveAction.forms True
          (h.g g))
        (Q.split True u) := by
  have m z : Q.split True (Q.externalTensor z) = z := Q.externalTensor.symm_apply_apply z
  obtain ⟨z, rfl⟩ := Q.externalTensor.surjective u
  rw [m]
  induction z using GradedTensor.induction with
  | zero => simp
  | add => simp only [map_add, *]
  | tmul x y =>
    rw [Q.externalTensor_tmul, p, q, B.reductiveAction.forms_mul, ← f.forms_ad, ← h.forms_ad,
      ← p, ← q, ← Q.externalTensor_tmul, m]
    rfl

end ProductDiagram

theorem SlotSystem.productDiagram2_ad (L : SlotSystem J) (B : SemidirectProduct S R O)
    {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
    (g) (u : (L.dilationGroup2 R x).Form True) :
    (L.productDiagram2 R c).split True ((L.split2 B x).reductiveAction.forms True g u) =
      TensorProduct.map
        ((L.split2 B a).reductiveAction.forms True (L.part2 c.fst g))
        ((L.split2 B b).reductiveAction.forms True (L.part2 c.snd g))
        ((L.productDiagram2 R c).split True u) :=
  (L.productDiagram2 R c).split_ad (L.restrictSplit2 B c.fst) (L.restrictSplit2 B c.snd) rfl rfl g u

namespace SemidirectProduct

theorem blank_chainCompatible (B : SemidirectProduct S R O) [Subsingleton N]
    {ρ : RationalRep S.O U} (h : S.CompatibleAction C ρ) :
    ChainCompatible (B.fullCE h) (tensorCx (R.form True).toComplex C) LinearMap.id where
  grade := by
    rw [B.levels_fullCE, tensorCx_levels]
    exact fun _ _ => id
  d z := by
    simp only [LinearMap.id_apply]
    induction z with
    | add => simp only [map_add, *]
    | tmul a u =>
      rw [tensor_d]
      exact (R.twistingCochain_tau True).d_tmul_inv (B.compatibleAction h) a
        (fun g => by rw [Subsingleton.elim g 1]; exact RationalRep.one _ _)

theorem constantInclusion_surj (R : DilationGroup N) [Subsingleton N] :
    Function.Surjective (constantInclusion R U) := by
  intro z
  induction z with
  | add _ _ h k =>
    obtain ⟨x, rfl⟩ := h
    obtain ⟨y, rfl⟩ := k
    exact ⟨x+y, map_add _ x y⟩
  | tmul a u =>
    obtain ⟨z, rfl⟩ := (R.blank_form True).2 a
    rw [Algebra.algebraMap_eq_smul_one, TensorProduct.smul_tmul]
    exact ⟨z • u, rfl⟩

theorem scale_constantInclusion (B : SemidirectProduct S R O) {ρ : RationalRep S.O U}
    (h : S.CompatibleAction C ρ) (z : GradingTorus) (u : U) :
    scale (B.fullCE h).toGrading z (constantInclusion R U u) =
      constantInclusion R U (scale C.toGrading z u) := by
  change scale (B.fullCE h).toGrading z (1 ⊗ₜ[ℂ] u) = _
  have hu : scale (R.formGrading True) z 1 = 1 := (R.formAlgebraGrading True).scale_unit z
  rw [B.levels_fullCE, scale_tmul, hu]
  rfl

end SemidirectProduct

namespace KoszulFunctor
open SemidirectProduct

variable {ρ : RationalRep S.O U} {σ : RationalRep S'.O V} {θ : RationalRep S''.O W}
    {k : S'.CompatibleAction D σ} {m : S''.CompatibleAction E θ}
    {s : DgAction (R.form True) (tensorCx (B'.fullCE k) (B''.fullCE m))}
    {Q : ProductDiagram R R' R''}

def extendGenerators (s : DgAction (R.form True) (tensorCx (B'.fullCE k) (B''.fullCE m)))
    (l : U →ₗ[ℂ] V ⊗[ℂ] W) :=
  s.extend (TensorProduct.map (constantInclusion R' V) (constantInclusion R'' W) ∘ₗ l)

theorem extendGenerators_gen (s : DgAction (R.form True) (tensorCx (B'.fullCE k) (B''.fullCE m)))
    (l : U →ₗ[ℂ] V ⊗[ℂ] W) (u : U) :
    extendGenerators s l (constantInclusion R U u) =
      TensorProduct.map (constantInclusion R' V) (constantInclusion R'' W) (l u) :=
  s.one _

theorem extendGenerators_tmul (hs : Q.TensorActionCompatible (B'.rowDgAction k)
      (B''.rowDgAction m) s)
    (l : U →ₗ[ℂ] V ⊗[ℂ] W) (a : R.Form True) (u : U) :
    extendGenerators s l (a ⊗ₜ[ℂ] u) =
      gradedInterchange (R''.formGrading True) D.toGrading ((Q.split True a) ⊗ₜ[ℂ] l u) := by
  rw [extendGenerators, DgAction.extend_tmul, hs, LinearMap.comp_apply]
  generalize Q.split True a = z, l u = y
  change R'.Form True ⊗[ℂ] R''.Form True at z
  rw [gradedInterchange, TensorProduct.lift.tmul]
  refine tensor_ind_right (R''.formGrading True) z ?_ ?_ ?_
  · simp
  · intro _ _ _ _; simp only [map_add, LinearMap.add_apply, *]
  · intro i a b hb
    induction y with
    | add => simp only [map_add, *]
    | tmul v w =>
      rw [TensorProduct.map_tmul, tensor_left _ _ hb, tensor_left _ _ hb,
        scale_constantInclusion, actOn_gen, actOn_gen]
      rfl

theorem extendGenerators_carries (B : SemidirectProduct S R O) (h : S.CompatibleAction C ρ)
    (s : DgAction (R.form True) (tensorCx (B'.fullCE k) (B''.fullCE m)))
    (l : U →ₗ[ℂ] V ⊗[ℂ] W) :
    (B.rowDgAction h).Carries s id (extendGenerators s l) :=
  B.extend_carries h s _

theorem extendGenerators_spin (B : SemidirectProduct S R O) (h : S.CompatibleAction C ρ)
    (hs : Q.TensorActionCompatible (B'.rowDgAction k) (B''.rowDgAction m) s)
    (g : G) (g' : G') (g'' : G'')
    (step : ∀ a, Q.split True (B.reductiveAction.forms True g a) =
      TensorProduct.map (B'.reductiveAction.forms True g') (B''.reductiveAction.forms True g'') (Q.split True a))
    {l : U →ₗ[ℂ] V ⊗[ℂ] W}
    (e : ∀ u, l (ρ (B.con g) u) =
      TensorProduct.map (σ (B'.con g')) (θ (B''.con g'')) (l u)) :
    ∀ z, extendGenerators s l (B.diagonalAction ρ g z) =
      TensorProduct.map (B'.diagonalAction σ g') (B''.diagonalAction θ g'')
        (extendGenerators s l z) := by
  have rt := hs.relay Q hs step
    ((B''.reductiveAction.equivariantDGA True).equivariantComplex g'').grade
    (B'.diagonalAction_carries k g') (B''.diagonalAction_carries m g'')
    (B'.equivariantComplex k g').grade
  have hr := carries_comp rt (extendGenerators_carries B h s l)
  refine B.gen_ext h
    (carries_comp (extendGenerators_carries B h s l) (B.diagonalAction_carries h g))
    hr ?_
  intro u
  rw [LinearMap.comp_apply, LinearMap.comp_apply, B.diagonalAction_gen,
    extendGenerators_gen, e, extendGenerators_gen]
  generalize l u = y
  induction y with
  | add => simp only [map_add, *]
  | tmul =>
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
      TensorProduct.map_tmul, TensorProduct.map_tmul, B'.diagonalAction_gen, B''.diagonalAction_gen]

end KoszulFunctor

namespace KoszulFunctor

/- Compatible two-sided form actions. -/

structure ReadyDgAction (B : SemidirectProduct S R O)
    (A : ChargedSystem.Doubled L O)
    (s : ∀ x d, DgAction ((L.dilationGroup2 R x).form True) (A.obj x d).cx) : Prop where
  act (x d g) :
    (s x d).Carries (s x d) ((L.split2 B x).reductiveAction.forms True g) (A.act x d g)
  map {x y : J} {f : x ⟶ y} (hf : Active f) (d) :
    (s x d).Carries (s y d) ((L.transition2 R hf).forms True) (chainMap (A.map hf d))
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) :
    ∃ t, (L.productDiagram2 R c).TensorActionCompatible (s a j) (s b k) t ∧
      (s x i).Carries t id (chainMap (A.split c w))

structure EquivariantComparison (B : SemidirectProduct S R O) (X : ChargedSystem.Doubled L S.O)
    (A : ChargedSystem.Doubled L O) (l : ∀ x d, X.obj x d →ₗ[ℂ] A.obj x d) : Prop where
  equi (x : J) (d : Bool) :
    ((L.split2 B x).onG (X.act x d)).Intertwines (A.act x d) (l x d)
  map {x y : J} {f : x ⟶ y} (hf : Active f) (d : Bool) (u) :
    l y d (chainMap (X.map hf d) u) = chainMap (A.map hf d) (l x d u)
  unit {x : J} (he : IsEmpty (Slot x)) (u) :
    chainMap (X.unit he) u = chainMap (A.unit he) (l x false u)
  split {x a b : J} {p : x ⟶ a} {q : x ⟶ b} (c : Cuts p q)
      {i j k} (w : ChargeSplit i j k) (u) :
    TensorProduct.map (l a j) (l b k) (chainMap (X.split c w) u) =
      chainMap (A.split c w) (l x i u)

abbrev formAction (B : SemidirectProduct S R O) (h : X.CompatibleDilation S) (x : J) (d : Bool) :=
  (L.split2 B x).rowDgAction (h x d)

/-- Extending over forms, checking structural laws only on generators. -/
theorem compatibleMap {h : X.CompatibleDilation S} {r : ActionOnForms B h}
    {A : ChargedSystem.Doubled L O}
    {s : ∀ x d, DgAction ((L.dilationGroup2 R x).form True) (A.obj x d).cx}
    {l : ∀ x d, X.obj x d →ₗ[ℂ] A.obj x d}
    {m : GradedBimodules (L.exteriorAction B) r.doubled} {n : GradedBimodules
        (L.exteriorAction B) A}
    {f : ∀ x d, r.doubled.obj x d →ₗ[ℂ] A.obj x d}
    (pr : ReadyDgAction B r.doubled (formAction B h))
    (ps : ReadyDgAction B A s)
    (d : EquivariantComparison B X A l)
    (e : ∀ x i u, f x i (gen B X x i u) = l x i u)
    (ca : ∀ x i, (formAction B h x i).Carries (s x i) id (f x i))
    (lk : ∀ x i, ChainCompatible (r.doubled.obj x i).cx (A.obj x i).cx (f x i))
    (tr : ∀ x i, (m.bimoduleActions x i).Tracks (n.bimoduleActions x i) id id (f x i)) :
    CompatibleMap m n f where
  chainCompatible := lk
  bimoduleActions := tr
  natural {x y} _ hf i := by
    have left := carries_comp (ca y i) (pr.map hf i)
    have right := carries_comp (ps.map hf i) (ca x i)
    refine (L.split2 B x).gen_ext (h x i) left right ?_
    intro u
    change f y i (chainMap (r.chargedForms.chargedSystem.map hf i) (gen B X x i u)) =
      chainMap (A.map hf i) (f x i (gen B X x i u))
    rw [r.map_gen, e, e, d.map]
  unit {x} he u := by
    have := L.empty_of_empty he
    have sur : Function.Surjective (gen B X x false) := SemidirectProduct.constantInclusion_surj _
    obtain ⟨v, rfl⟩ := sur u
    rw [e]
    exact (d.unit he v).symm.trans (r.unit_gen he v).symm
  equi x i g := by
    have left := carries_comp (ca x i) (pr.act x i g)
    have right := carries_comp (ps.act x i g) (ca x i)
    refine (L.split2 B x).gen_ext (h x i) left right ?_
    intro u
    change f x i ((L.split2 B x).diagonalAction _ g _) = A.act x i g (f x i (gen B X x i u))
    rw [(L.split2 B x).diagonalAction_gen, e, e]
    exact d.equi x i g u
  split {x a b} _ _ c i j k w := by
    obtain ⟨_, hr, hc⟩ := pr.split c w
    obtain ⟨_, hs, he⟩ := ps.split c w
    have left := carries_comp he (ca x i)
    have right := carries_comp (hr.relay_id hs (ca a j) (ca b k) (lk a j).grade) hc
    refine (L.split2 B x).gen_ext (h x i) left right ?_
    intro u
    change chainMap (A.split c w) (f x i (gen B X x i u)) =
      TensorProduct.map (f a j) (f b k) (chainMap (r.chargedForms.chargedSystem.split c w) (gen B X x i u))
    rw [r.split_gen, e, ← d.split]
    generalize chainMap (X.split c w) u = z
    change X.obj a j ⊗[ℂ] X.obj b k at z
    induction z with
    | add => simp only [map_add, *]
    | tmul => rw [TensorProduct.map_tmul, TensorProduct.map_tmul,
        TensorProduct.map_tmul, e, e]

theorem ActionOnForms.drop {k : Y.CompatibleDilation S} (r : ActionOnForms B k) (f : X.Hom Y) :
    EquivariantComparison B X r.doubled (fun x i => gen B Y x i ∘ₗ chainMap (f.app x i)) where
  equi x i g u := by
    change gen B Y x i (chainMap (f.app x i) (X.act x i _ u)) = _
    rw [f.equi]
    exact ((L.split2 B x).diagonalAction_gen g _).symm
  map {x y} _ hf i u := by
    change gen B Y y i (chainMap (X.map hf i ≫ f.app y i) u) = _
    rw [f.natural]
    exact (r.map_gen hf i _).symm
  unit he u := by rw [← f.unit]; exact (r.unit_gen he _).symm
  split {x a b} _ _ c i j k w u := by
    rw [TensorProduct.map_comp]
    change TensorProduct.map _ _ (chainMap
      (X.split c w ≫ (f.app a j ⊗ₘ f.app b k)) u) = _
    rw [← f.split]
    exact (r.split_gen c w _).symm

end KoszulFunctor

end

end OAI.RepresentationTheory.Graded
