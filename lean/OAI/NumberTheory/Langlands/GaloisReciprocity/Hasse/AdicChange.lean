module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Presentation
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse.Move.AdicArrow
public import OAI.AlgebraicGeometry.Langlands.EtaleTheory.Real

/-!
# Change of space for Hasse coefficients

L_λ is the invariants summand in π_*1 ⊗ U_λ. Standard rational-adic
notation: 1 the integral unit which we extend formally to Qℓ-bar
(on cohomology: inverse limit, tensor up); direct images here are
ordinary; tensor with a coefficient space means finite direct sums;
summands by projectors by definition (Karoubian). Thus by definition
Hᵐ(Xbar,L_λ) is the invariants space for the diagonal action on
Hᵐ(Xbar,π_*1) ⊗ U_λ (again up to scalar extension on the first factor).
We define these actions and compare to Hᵐ(Ybar) ⊗ U_λ via direct evaluation
after base change.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse

open _root_.CategoryTheory AlgebraicGeometry.Langlands.EtaleTheory AG Space
open scoped TensorProduct

variable {F E : Type} [Field F] [NumberField F] [Field E]
variable {G : Type} [Group G] [Fintype G] {ℓ : ℕ} [Fact ℓ.Prime]

abbrev barPr (X : Var F) : X.fiber (AlgClosure F) ⟶ X.obj.left := pb.fst ..

/-- Hᵐ(Xbar,A) over Qℓ. -/
abbrev Geom (X : Var F) (A : Adic ℓ etale X.obj.left) (m : ℕ) : Type 1 :=
  ((A.pull (barPr X)).H m).Q

def gal (X : Var F) (A : Adic ℓ etale X.obj.left) (m : ℕ) (σ : AbsGal F) :
    Geom X A m →ₗ[ℚ_[ℓ]] Geom X A m :=
  ((Move.vert A _ (X.galMap σ) rfl).H m).Q


attribute [local instance] etaleCohomology

namespace Presentation

open AlgebraicGeometry.Langlands

variable {X : Var F} {Y : Spc} {π : Y ⟶ X.obj.left}
variable (T : Presentation (G := G) X π)

variable (ℓ) in
/-- π_*1 and integral G action. -/
abbrev coeff (_T : Presentation (G := G) X π) : Adic ℓ EtaleTheory.etale X.obj.left :=
  (Adic.unit ℓ EtaleTheory.etale Y).image π 0

variable (ℓ) in
def action (g : G) : (T.coeff ℓ).Hom (T.coeff ℓ) :=
  Move.act ℓ EtaleTheory.etale π (T.right g) (T.over g)

variable (ℓ)

omit [NumberField F] [Fintype G] [Fact ℓ.Prime] in
lemma action_one : T.action ℓ 1 = (T.coeff ℓ).id := by
  simp only [action, T.right_one, Move.act_id, coeff]

omit [NumberField F] [Fintype G] [Fact ℓ.Prime] in
lemma action_mul (g h : G) :
    T.action ℓ (g*h) = (T.action ℓ g).comp (T.action ℓ h) := by
  simp only [action, T.right_mul]
  exact Move.act_comp ..

def geomAction (m : ℕ) (g : G) :
    Geom X (T.coeff ℓ) m →ₗ[ℚ_[ℓ]] Geom X (T.coeff ℓ) m :=
  (((T.action ℓ g).pull (barPr X)).H m).Q

variable {ℓ} (U : FRep E G) (j : E →+* QpBar ℓ) (m : ℕ)

abbrev Ambient : Type 1 :=
  (QpBar ℓ ⊗[ℚ_[ℓ]] Geom X (T.coeff ℓ) m) ⊗[QpBar ℓ] U.map j

def diag (g : G) :
    T.Ambient U j m →ₗ[QpBar ℓ] T.Ambient U j m :=
  TensorProduct.map ((T.geomAction ℓ m g).baseChange (QpBar ℓ)) ((U.map j).ρ g)


def galois (σ : AbsGal F) :
    T.Ambient U j m →ₗ[QpBar ℓ] T.Ambient U j m :=
  TensorProduct.map ((gal X (T.coeff ℓ) m σ).baseChange (QpBar ℓ)) LinearMap.id

/-- At the level before taking invariants. See Piece.mem_diagonal_range:
thus V is identified by e⁻¹ with exactly the invariants defining
Hᵐ(Xbar,L_λ), compatibly with Galois. -/
def BaseFormula [FiniteDimensionality] : Prop :=
  ∃ e : T.Ambient U j m ≃ₗ[QpBar ℓ] (T.piece U).tens j m,
    (∀ g x, e (T.diag U j m g x) = (T.piece U).diagonal j m g (e x)) ∧
    (∀ σ x, e (T.galois U j m σ x) = ((T.piece U).tens j m).ρ σ (e x))

def hom : T.total.obj ⟶ X.obj := Over.homMk π rfl

def barMap : T.total.fiber (AlgClosure F) ⟶ X.fiber (AlgClosure F) :=
  Var.fiberMap _ T.hom

variable (ℓ)

def evaluation :
    Move ((T.coeff ℓ).pull (barPr X)) (Adic.unit ℓ EtaleTheory.etale (T.total.fiber (AlgClosure F))) :=
  Move.eval ℓ EtaleTheory.etale π _ (barPr T.total) T.barMap rfl

def evaluationQ :
    Geom X (T.coeff ℓ) m →ₗ[ℚ_[ℓ]] Cohomology.space ℓ m (T.total.fiber (AlgClosure F)) :=
  ((T.evaluation ℓ).H m).Q

variable [FiniteDimensionality]
attribute [local instance] FiniteDimensionality.finite

variable {ℓ m}

def evalLin :
    Geom X (T.coeff ℓ) m →ₗ[ℚ_[ℓ]] T.total.realization ℓ m (AlgClosure F) :=
  (Cohomology.iso ℓ m _).symm.toLinearMap ∘ₗ T.evaluationQ ℓ m

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype G] in
lemma eval_lin_move
    (a : Move ((T.coeff ℓ).pull (barPr X)) ((T.coeff ℓ).pull (barPr X)))
    (b : End (T.total.fiber (AlgClosure F)))
    (h : a.comp (T.evaluation ℓ) = (T.evaluation ℓ).comp (Move.unit _ _ b))
    (x : Geom X (T.coeff ℓ) m) :
    T.evalLin ((a.H m).Q x) = Cohomology.pull ℓ m b (T.evalLin x) := by
  have sq := congrArg (fun z => ((Move.H z m).Q) x) h
  have unitH : (Move.unit ℓ EtaleTheory.etale b).H m =
      (Adic.unit _ _ _).pullH b m := Move.H_cart ..
  simp only [Move.H_comp, Tower.Hom.comp_Q, unitH, LinearMap.comp_apply] at sq
  apply (Cohomology.iso ℓ m _).injective
  rw [Cohomology.iso_pull]
  have eq (y : Geom X (T.coeff ℓ) m) : Cohomology.iso ℓ m _ (T.evalLin y) =
      T.evaluationQ ℓ m y := (Cohomology.iso ℓ m _).apply_symm_apply _
  exact (eq _).trans (sq.trans (congrArg ((H ℓ m).map b.op) (eq _).symm))

omit [Fintype G] in
lemma eval_gal (σ : AbsGal F) (x : Geom X (T.coeff ℓ) m) :
    T.evalLin (gal _ _ _ σ x) =
      (T.total.realization ℓ m (AlgClosure F)).ρ σ (T.evalLin x) :=
  T.eval_lin_move _ (T.total.galMap σ)
    (Move.eval_vert _ _ π _ _ _ _ _ _ rfl rfl rfl) x

lemma evalAction (g : G) (x : Geom X (T.coeff ℓ) m) :
    T.evalLin (T.geomAction ℓ m g x) =
      Var.pull ℓ m (AlgClosure F) ((T.piece U).right g) (T.evalLin x) := by
  let f : End T.total.obj := (T.piece U).right g
  let b := Var.fiberMap (AlgClosure F) f
  have hb : b ≫ T.barMap = T.barMap := by
    apply pb.hom_ext
    · change (((barPr T.total) ≫ (T.right g)) ≫ π) = (barPr T.total ≫ π)
      erw [Category.assoc,T.over]
    · rfl
  have h := T.eval_lin_move (.over ((T.action ℓ g).pull (barPr X))) b
    (Move.eval_act _ _ π _ (barPr T.total) _ _ _ (T.over g) _ hb rfl) x
  rw [Move.H_over] at h
  exact h

omit [FiniteDimensionality] in
private lemma commute {K L : Type} [Field K] [Field L] [Algebra K L]
    {X Y V : Type*} [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup V] [Module L V] (e : X ≃ₗ[K] Y) (x : X →ₗ[K] X) (y : Y →ₗ[K] Y)
    (h : ∀ t, e (x t) = y (e t)) (f : V →ₗ[L] V) (z : (L ⊗[K] X) ⊗[L] V) :
    let E := TensorProduct.congr (e.baseChange K L _ _) (.refl L V)
    E (TensorProduct.map (x.baseChange L) f z) =
      TensorProduct.map (y.baseChange L) f (E z) := by
  dsimp only
  induction z with
  | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
  | tmul z v =>
    simp only [TensorProduct.map_tmul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply]
    congr 1
    induction z with
    | add _ _ a b => rw [map_add,map_add,a,b,map_add,map_add]
    | tmul => simp [h]

theorem formula_of (hb : Function.Bijective (T.evaluationQ ℓ m)) :
    T.BaseFormula U j m := by
  have hb' : Function.Bijective (T.evalLin (ℓ := ℓ) (m := m)) :=
    (Cohomology.iso ℓ m (T.total.fiber (AlgClosure F))).symm.bijective.comp hb
  let e := LinearEquiv.ofBijective T.evalLin hb'
  let ee := TensorProduct.congr (e.baseChange _ (QpBar ℓ) _ _)
    (.refl (QpBar ℓ) (U.map j))
  refine ⟨ee, ?_, ?_⟩
  · intro g x
    exact commute e _ (Var.pull ℓ m _ ((T.piece U).right g)).toLinearMap
      (T.evalAction U g) ((U.map j).ρ g) x
  · intro σ x
    exact commute e _ _ (T.eval_gal σ) LinearMap.id x

end Presentation
end OAI.NumberTheory.Langlands.GaloisReciprocity.Hasse
