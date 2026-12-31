module

import OAI.Topology.Langlands.SmallSpace
public import OAI.NumberTheory.Langlands.FundamentalCurve.RecoveryCoverAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Level
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Pseudo.PseudoDeck
import OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown.Diagram
import OAI.NumberTheory.Langlands.FundamentalCurve.Inertia
import OAI.NumberTheory.Langlands.FundamentalCurve.Single
import OAI.NumberTheory.Langlands.FundamentalCurve.StagePencil

/-!
# Coherent inertia (FC:rec:inertia)
-/


noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown

open Topology.Langlands

open _root_.CategoryTheory



open Sites Context

variable {k : Type} [Field k] {G : Ground} {A : Arena G} (g : Game G k)

local notation "C₁" => free G.Z 1

@[expose] public section

/-- Discrete quotient for any homomorphism into the motion group, e.g. ZF. -/
abbrev quotientDeck {H : Type} [Group H] (ψ : H →* G.Z) : Deck (g.stack C₁) H :=
  g.diagram.deck ((shiftHom C₁).comp ψ)

/-- FC:rec:inertia. Inertia at a geometric test = arrows in the quotient over
the identity of its base field (automatically iso, computed in this presentation
since over such tests every cover splits). Arrow tag d means arrow upstairs
`db → b`; composition and its coherence constraint are built into arrows.
Thus "projection to tags lands in stabilizer; at some point there is a section"
expresses the theorem. For the canonical right covering torsor in its given
trivialization here, such an inertia arrow acts on fiber by left multiplication
by the tag (canonical transport definition: pull *back* by left multiplication
by inverse tag). -/
structure CoherentInertia (s : Scores A g.R) : Prop where
  projects {H : Type} [Group H] (ψ : H →* G.Z)
      (X : (quotientDeck g ψ).quot.Test) (x : G.Pt) :
    Geometric X.base → (g.single s).OnPoint x ((quotientDeck g ψ).up X) →
    ∀ f : X ⟶ X, baseMap f = 𝟙 X.base → ψ ((quotientDeck g ψ).tag f) • x = x

  exists_section (x : G.Pt) :
    ∃ b : (g.stack C₁).Test, Geometric b.base ∧ (g.single s).OnPoint x b ∧
      ∀ {H : Type} [Group H] (ψ : H →* G.Z),
      ∃ η : ((MulAction.stabilizer G.Z x).comap ψ) →*
            End ((quotientDeck g ψ).incl.obj b),
      ∀ d, (quotientDeck g ψ).tag (η d) = d.val ∧ baseMap (η d) = 𝟙 b.base

end

/-! ### From commuting images to field-valued points -/

theorem specialize {I P R : Type} [CommRing P] [Ring R] [Algebra k P] [Algebra k R]
    [Nontrivial R] (f : I → P →ₐ[k] R)
    (comm : ∀ i x j y, Commute (f i x) (f j y)) :
    ∃ (U : Aff k) (z : I → P →ₐ[k] U.unop), Geometric U ∧
      ∀ i x j y, f i x = f j y → z i x = z j y := by
  let M := Algebra.adjoin k {r | ∃ i x, f i x = r}
  have : IsMulCommutative M := Algebra.isMulCommutative_adjoin k (by
    rintro _ ⟨i,x,rfl⟩ _ ⟨j,y,rfl⟩ _
    exact comm i x j y)
  let : CommRing M := { (inferInstance : Ring M) with
    mul_comm := fun x y => Subtype.ext (setLike_mul_comm x.property y.property) }
  let S : Aff k := Opposite.op (CommAlgCat.of k M)
  obtain ⟨U,hU,g,-⟩ := Geometric.lift (S := S) (Classical.ofNonempty : PrimeSpectrum M)
  let F (i) := (f i).codRestrict M (fun x => Algebra.subset_adjoin ⟨_,_,rfl⟩)

  exact ⟨U, fun i => (coeff g).comp (F i), hU,
    fun i x j y e => congrArg (fun r : M => coeff g r) (show F i x = F j y from Subtype.ext e)⟩

/-! ### Packing the charts -/

open Cardinal Shadow Join

abbrev stab (x : G.Pt) := MulAction.stabilizer G.Z x
abbrev label (x : G.Pt) := (shiftHom C₁).comp (stab x).subtype

abbrev Colors (x : G.Pt) :=
  Pack (g.system.chart C₁).toRows (Vertex (stab x)) (stab x)
    (fun d => (g.system.map (label x d)).token)

theorem colors (x : G.Pt) : Nonempty (Colors g x) := by
  refine Pack.nonempty _ _ ?_ ?_ ?_
  · intro t
    rw [map_one, CategoryTheory.End.one_def, g.system.map_id]
    rfl
  · intro d e t
    rw [map_mul]
    exact congrFun (g.system.comp _ _).token t
  · exact Join.size (aleph0_le_continuum.trans g.pool.large.le)
      ((Cardinal.mk_subtype_le _).trans ((small_space G.Z).trans g.pool.large.le))

variable {g} {x : G.Pt} (P : Colors g x)

local notation "D" => stab x
local notation "Panels" => Panel (Vertex D) D

def column (p : Panels) : g.pool.Move :=
  ⟨⟨P.pos p,P.pos_injective p⟩, fun i =>
    ((g.stage C₁).wire _).symm.trans
      ((P.pos_wire Token.wire (fun _ _ => rfl) p i).trans ((g.stage C₁).wire _))⟩

theorem column_doc {p q : Panels} {d} (h : Edge p q d) :
    column P p * (g.subst (label x d)).wireMove (P.plan h) = column P q :=
  by apply Shadow.Place.ext; intro i; exact P.pos_plan h i


variable {s : Scores A g.R} [s.Play g.model] (h : g.OperatorRules s)

/-- Tangent action in the chosen columns. -/
def ray (p : Panels) : g.Chart C₁ →ₐ[k] g.R :=
  (g.model.move (column P p)).comp
    ((g.stage C₁).tanSections 1 (A.inc x) (fun a => (h.strict a _).strictAt _))

variable [A.Top]

theorem ray_map {p q : Panels} {d} (edge : Edge p q d) (a : g.Chart C₁) :
    ray P h p (g.map (u := label x d) (P.plan edge) a) = ray P h q a := by
  have act : (label x d).act 1 = fun _ => d.val := funext fun _ => mul_one _
  have tan : s.tan (A.inc x) (g.read ((label x d).act 1) a) =
      s.tan (A.inc x) (g.read 1 a) := by
    have dx : d.val • x = x := d.property
    rw [act, h.read_single, s.tan_tr _ _ ((h.strict _ _).strictAt _),
      ← A.inc_smul, dx]
  change g.model.move (column P p)
    (s.tan (A.inc x) (g.read 1 (g.map _ a))) = _
  erw [g.read_map, (s.pres_move _).tan ((h.strict a _).strictAt _), tan,
    ← g.model.move_mul, column_doc]
  rfl

local notation "Faces" => Face (net D)


theorem ray_comm (p : Faces) (a) (q : Faces) (b) :
    Commute (ray P h p.toPanel a) (ray P h q.toPanel b) := by
  obtain ⟨r,d,hp,hq⟩ := p.union q
  rw [← ray_map P h hp, ← ray_map P h hq]
  exact (Commute.all _ _).map _

omit [A.Top] in
theorem ray_zero (p : Panels) (a : g.Chart C₁)
    (ha : s.Pass (.baseOn {x}) (g.read 1 a)) : ray P h p a = 0 := by
  obtain ⟨t,ht,hx⟩ := ha x rfl
  have pos : 0 < s.depth (A.inc x) (g.read 1 a) :=
    lt_of_lt_of_le (by simpa using (show 0 < t from ht)) hx.self_of_nhds
  change g.model.move _ (s.tan _ _) = 0
  rw [s.tan_eq_zero (h.strict a _).rat pos, map_zero]

variable [ContinuousConstSMul G.Z G.Pt] (m : g.SingleRules s)
include h m

theorem points (x : G.Pt) :
    ∃ (U : Aff k) (pts : Points g.system (net (stab x)) (label x) U),
      Geometric U ∧ ∀ p, (g.single s).OnPoint x (Record.Chart.test (pts.atPt p)) := by
  obtain ⟨P⟩ := colors g x
  have : Nontrivial g.R := s.nontrivial
  obtain ⟨U,z,geom,eq⟩ := specialize
    (fun p : Face (net (stab x)) => ray P h p.toPanel) (ray_comm P h)
  let pts : Points g.system (net _) (label x) U := {
    atPt p := (CommAlgCat.ofHom (z p)).op
    plan edge := P.plan edge
    eqn {p q d} edge := by
      apply Quiver.Hom.unop_inj
      ext a
      exact eq p _ q _ (ray_map P h edge a)
    comp := fun e f g i => P.plan_comp e f g i
  }

  refine ⟨U,pts,geom,fun p => ?_⟩
  unfold Marks.OnPoint Marks.m
  rw [(g.stage C₁).on_eq, m.single_on,
    Ideal.map_eq_bot_iff_le_ker, Stage.unaryIdeal, Ideal.span_le]
  intro a ha
  change z p a = 0
  rw [← map_zero (z p)]
  exact eq p a p 0 ((ray_zero P h _ a ha).trans (map_zero _).symm)


variable [G.Places] [G.OrbitRules]
    (cp : (g.single s).ClosedPoints (fun z => g.diagram.map (shift (free G.Z 1) z)))
include cp

theorem coherent : CoherentInertia g s where
  projects ψ X x geo hx f _ := by
    let S := quotientDeck g ψ
    let z := ψ (S.tag f)
    let M := g.single s
    let b := S.up X
    let Y := (S.move (S.tag f)).obj b
    have hb : (M.m {x}).on b = ⊥ := hx
    have hy : (M.m {x}).on Y = ⊥ := by
      obtain ⟨a,-⟩ := S.factor _ (X := b) (Y := b) f rfl
      change Y ⟶ b at a
      rw [← (M.m {x}).map a,hb,Ideal.map_bot]
    suffices z⁻¹ • x = x by exact (inv_smul_eq_iff.mp this).symm
    by_contra ne
    let := geo.field.toField
    let q : X.base.space := ⟨⊥,Ideal.isPrime_bot⟩
    have : q ∈ (M.patch {z⁻¹ • x} ⊔ M.patch {x}).on b := by rw [cp.disjoint _ _ ne]; trivial
    rw [← cp.equivariant, inv_inv] at this
    change q ∈ (M.patch {x}).on Y ∨ q ∈ (M.patch {x}).on b at this
    simp only [Marks.patch, Display.Eqn.patch_on, hb, hy, affD_bot] at this
    exact this.elim id id

  exists_section x := by
    obtain ⟨U,p,geom,hx⟩ := points h m x
    obtain ⟨θ,hθ⟩ := p.section_exists (Record.transport _ _)
    refine ⟨_,geom,hx (single _ aV),fun ψ => ?_⟩
    let u := ((stab x).comap ψ).subtype
    let v := (ψ.comp u).codRestrict (stab x) (fun z => z.property)
    exact retag _ θ hθ ((shiftHom C₁).comp ψ) u v (fun _ => rfl)

omit h m cp


/-- FC:rec:inertia, in fact at every level. -/
public theorem level_coherent [HaveCurve] {B : Base} [B.Valid] [B.R.NeutralTensor]
    {T : Tower B} [T.Valid] [SecondCountableTopology T.K] (L : T.Level) :
    CoherentInertia L.game L.score :=
  coherent L.operators (@Tower.Level.singleRules _ _ _ _ _ (by infer_instance) _) L.stackClosedPoints

end OAI.NumberTheory.Langlands.FundamentalCurve.Recovery.Crown
