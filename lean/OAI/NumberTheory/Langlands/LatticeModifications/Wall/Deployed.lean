module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Activate
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Portico.Portage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Rudder

/-!
# Deployment on a comparison

These are properties of a comparison `Q` from cell X to cell Y (geometric
orientation). Use either cell at actually deployed tags; we want Q,
including pull of vertical line data, to have equivariant geometric meaning
there too, still using the very same models, cover and map.

`Deployed` gives transport of arrows and comparison of lines on Q's cover.
Use with `Ordnance.Cell.deployment` (in `Ordnance.Display`):
on each cell a `FlexLift` exists giving action, with `Pennon` giving line
transport on every vertical line. `Deployed` is for use with *any* such
choices, even though `line` gives us comparisons chosen before any deployment.
Thus e.g. a cell participating in several comparisons may use one deployment.

Like `FlexLift`, this is over universal parameters, including error coordinates.
Any actual tags allowed by precision on X translate to ones allowed on Y
(`offset`), and indeed we can use *any* choice of errors with tags matching
by the given formula (see `arrow`). Transport keeps errors fixed and
preserves the model parameter. Thus the actor's adjusted tags given by
the arrow source parameters are also the ones at the arrow target.

`DeployedRoll` and `DeployedRotation` give instances where:

* On objects the map actually does a recut at these tags.
* On arrows we have a formula, the `rel` here satisfying the recut rule.
* We apply through *the* Arch being used (`Reflects`, e.g., as in `Helm`).
-/

set_option autoImplicit false
@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open _root_.CategoryTheory AG Space Ordnance Shape Model

variable {R : Roster} {S S' : Shape R} {A : Ordnance S} {B : Ordnance S'}
  {O₁ : Layer S} {O₂ : Layer S'} {X : A.Cell O₁} {Y : B.Cell O₂}
  {V : Space R.k} {v : V ⟶ X.M.space}

namespace Portico

/-- Relation specifying transport of actors; parameters are actual source tags,
two points in the cover, source and target actor. -/
abbrev ArrowRule (O₁ : Layer S) (O₂ : Layer S') (V : Space R.k) :=
  ∀ {F : R.Alg}, S.inputs F → V F → V F → S.Actor O₁.level F → S'.Actor O₂.level F → Prop

def PreservesOffsets (A : Ordnance S) (B : Ordnance S') (I : S.inputs ⟶ S'.inputs) : Prop :=
  ∀ {F : R.Alg} (t : R.Coord F) (e : S.inputs F),
    ∃ d, I.app (A.T.adjust A.N t e) = B.T.adjust B.N t d

structure Deployed (Q : Portico X.M Y.M v) (I : S.inputs ⟶ S'.inputs)
    (rel : ArrowRule O₁ O₂ V) : Prop where
  offset : PreservesOffsets A B I
  natural {F G : R.Alg} (g : F ⟶ G) {q x y a b} :
    rel q x y a b →
    rel (S.inputs.map g q) (V.map g x) (V.map g y) (Actor.map g a) (Actor.map g b)
  comp {F : R.Alg} {q : S.inputs F} {x y z a b a' b'} :
    rel q x y a b → rel q y z a' b' → rel q x z (a'*a) (b'*b)
  unique {F : R.Alg} {q : S.inputs F} {x y a b c} :
    rel q x y a b → rel q x y a c → a.Fits q → b = c
  nominal {F : R.Alg} (u : (X.M.gd.restrict v).arr F) :
    rel (A.T.input.app (X.M.flexBase.app (v.app u.left))) u.left u.right
      u.val.actor (Q.map.arr.app u).actor
  line (L' : VLine Y.M.param) :
    (∃ L : VLine X.M.param, Q.toll L'.div = L.div) ∧
    ∀ L : VLine X.M.param, Q.toll L'.div = L.div →
      Q.fee (RealCoeff.of L'.div) = RealCoeff.of L.div ∧ Nonempty (Q.Contest L L')
  arrow (s : X.M.FlexLift A.N) (s' : Y.M.FlexLift B.N)
      {F : R.Alg} [IsReduced F] {x y : V F} {q a e d}
      (h : s.Edge e a (v.app x) (v.app y)) :
    q = A.T.adjust A.N (X.M.flexBase.app (v.app x)) e →
    I.app q = B.T.adjust B.N (X.M.flexBase.app (v.app x)) d →
    ∃ b, rel q x y a b ∧ Q.Reserved x y a b ∧
      ∃ i : s'.Edge d b (Q.tgt.app x) (Q.tgt.app y),
        ∀ {L L'} (c : Q.Contest L L') (p : Pennon s L) (p' : Pennon s' L') (ℓ),
          c.comparison.hom.hom.app y (p.act h ℓ) =
            p'.act i (c.comparison.hom.hom.app x ℓ)

namespace Reflects
open Canal

variable {n : ℕ} {deep : O₂.level ≤ n}
  {O : Layer S} {M : Model O A.T} {U : Space R.k} {src : U ⟶ M.space}
  {P : Arch M (.plain S' n) B.T src} {Q : Portico X.M Y.M v} {σ : Shift X.M v M src}

lemma ebb_level (_ : Q.Reflects (ebb _ P deep) σ) : (O₂.level : ℕ∞) ≤ n :=
  ENat.natCast_le_natCast.mpr deep

lemma deployment [LandAPI S] [ChartedAPI R.k] [LiningAPI R] [VNearAPI R.k]
    (h : Q.Reflects (ebb _ P deep) σ) (vm : M.Valid)
    {I : S.inputs ⟶ S'.inputs} {z : M.FlexLift A.N}
    (offset : PreservesOffsets A B I) (t : P.Tiller I z) :
    Q.Deployed I (t.induces σ h.ebb_level) := by
  let lifted (s : X.M.FlexLift A.N) : Q.Tiller I s :=
    (t.swivel σ X.nice.toValid vm deep).upgrade Y.nice.layer h.tgt h.actor
  obtain ⟨s⟩ := X.loose.flex
  refine ⟨offset, (lifted s).natural, (lifted s).comp,
    (lifted s).unique, (lifted s).nominal, ?_, ?_⟩
  · intro L'
    refine ⟨⟨_, (VDiv.div_rep _).symm⟩, fun L e => ⟨?_, Q.contest e⟩⟩
    rw [fee_of, e]
  · intro s s' F _ x y q a e d hx hq hd
    obtain ⟨b,w,r,i⟩ := (lifted s).plow (s' := s') Y.nice.toValid hx hq hd
    exact ⟨b,w,r,i,fun c p p' ℓ => c.agrees p p' hx i r ℓ⟩

variable {F : R.Alg}

lemma source_vertices (σ : Shift X.M v M src) (x : V F) :
    O.base.app (M.map.app (src.app (σ.via.app x))) =
      (S.forget σ.equivariant.le).app (O₁.base.app (X.M.map.app (v.app x))) := by
  rw [← comp_app σ.via, σ.comm, comp_app, ← comp_app σ.map.map, σ.map.over,
    comp_app, σ.map.layer.base]

lemma source_parameter (σ : Shift X.M v M src) (x : V F) :
    M.flexBase.app (src.app (σ.via.app x)) = X.M.flexBase.app (v.app x) := by
  rw [← comp_app σ.via, σ.comm, comp_app, shift_base _ σ.unit]

lemma target_vertices (h : Q.Reflects (ebb _ P deep) σ) (x : V F) :
    (S'.forget h.ebb_level).app (P.tgt.app (σ.via.app x)).2 =
      O₂.base.app (Y.M.map.app (Q.tgt.app x)) :=
  congrArg (fun f => (f.app x).2) h.tgt.symm

lemma ebb_self {P : Arch M (.plain S' O₂.level) B.T src}
    (h : Q.Reflects P σ) : Q.Reflects (ebb _ P le_rfl) σ where
  tgt := by
    rw [h.tgt]
    ext F x
    exact Prod.ext rfl (S'.forget_refl _).symm
  actor a := (h.actor a).trans (Actor.lower_refl _).symm

end Reflects
end Portico

lemma Ordnance.Active.deployed_q {F : FieldOver R.toGround} {C : Scene S F}
    {t : unitBall F.K} (h : A.Active C t) {q : S.inputs F.ring}
    (eq : C.At (Scene.qVal q)) : q = h.q := by
  funext i
  have e := (sub_right_inj).mp ((eq i).symm.trans (h.at_q i))
  have k := congrArg (fun z => z.coeff 0) e
  simp only [WittVector.teichmuller_coeff_zero] at k
  exact (ConcreteCategory.bijective_of_isIso (core.proj R.p F.ring)).injective k

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
