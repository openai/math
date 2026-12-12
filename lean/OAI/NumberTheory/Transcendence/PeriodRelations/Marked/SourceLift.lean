module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.TableLift
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTate
import OAI.NumberTheory.Transcendence.Groups.RSys.Grade
import OAI.NumberTheory.Transcendence.Groups.RSys.MixedClosure
import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
import OAI.NumberTheory.Transcendence.Geo.Gauge.Construction
import OAI.NumberTheory.Transcendence.Geo.Spread.Models
import OAI.NumberTheory.Transcendence.Geo.Limit.SNC
import OAI.NumberTheory.Transcendence.Geo.Limit.Formal
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange

/-!
# Lifting sources

Use GenericSources over the function field. Spread the alternative
geometries; then LiftTable applies. This includes assembling
ReductionTables assuming FlagFlow.

Also, for FlagFlow this reduces to cell cohomology of smooth
projectives with direct frame.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked
open AlgebraicGeometry CategoryTheory Filter Matrix
open Groups ModelQ MumfordTate

variable {A : Type} [CommRing A]
variable {n : Type} [DecidableEq n] [Fintype n]
variable {K : IntermediateField ℚ ℂ}

/-! ## Tate shifts for template words -/

namespace Template

def Line (a : ℤ) (V : Template A Unit) : Prop :=
  (∀ {K : IntermediateField ℚ ℂ} (t : A →+* K),
    V.eval t = (tateSys.base bot_le).linePow a) ∧
  (∀ {k : Type} [Field k] (s : k →+* ℂ) (t : A →+* k),
    V.gsys s t = (GSys.tate s).linePow a)

lemma exists_line (a : ℤ) : ∃ V : Template A Unit, Line a V := by
  have add {a b : ℤ} (h : ∃ V : Template A Unit, Line a V)
      (k : ∃ V : Template A Unit, Line b V) : ∃ V : Template A Unit, Line (a+b) V := by
    obtain ⟨V,h⟩ := h
    obtain ⟨W,k⟩ := k
    refine ⟨(V.tens W).reindex (Equiv.prodPUnit _), ?_⟩
    simp [Line,h.1,h.2,k.1,k.2,RSys.linePow_add,RSys.lineTwist_eq_tens]
  induction a using Int.induction_on with
  | zero => exact ⟨.trivial _,by simp [Line]; constructor <;> intros <;> rfl⟩
  | succ _ h => exact add h ⟨.tate,by simp [Line]⟩
  | pred _ h => exact add h ⟨.dual .tate,by simp [Line]⟩

def shiftT (T : Template A n) (a : ℤ) : Template A n :=
  (T.tens (exists_line a).choose).reindex (Equiv.prodPUnit n)

lemma shiftT_eval (T : Template A n) (a) (t : A →+* K) :
    (T.shiftT a).eval t = (T.eval t).tateTwist (tateSys.base bot_le) a := by
  rw [shiftT,eval,eval,(exists_line a).choose_spec.1,RSys.tateTwist,RSys.lineTwist_eq_tens]

lemma shiftT_gsys (T : Template A n) (a)
    {k : Type} [Field k] (s : k →+* ℂ) (t : A →+* k) :
    (T.shiftT a).gsys s t = (T.gsys s t).tateTwist (GSys.tate s) a := by
  rw [shiftT,gsys,gsys,(exists_line a).choose_spec.2,RSys.tateTwist,RSys.lineTwist_eq_tens]

lemma shiftT_glSub (T : Template A n) (a) (u : A →+* ℂ) (V : Space n) :
    glSub ((T.shiftT a).period u) V = glSub (T.period u) V := by
  let X : RSys ⊥ Empty n := ⟨T.period u, Empty.elim⟩
  let L : RSys ⊥ Empty Unit := ⟨(exists_line a).choose.period u, Empty.elim⟩
  rw [shiftT,period,period,← gl1_smul_eq_reindex]
  exact X.lineTwist_dRSub L V

end Template

variable {k : Type} [Field k] [CharZero k] {s : k →+* ℂ} {M : ModelQ k}

lemma Template.shiftT_flow [ArchTateTheory] [ConstructibleMaps.Rel n] [ConstructibleMaps.Discrete n]
    (T : Template M n) (f : ∀ q, Flows s (T.dflag q)) (a) (q) :
    Flows s ((T.shiftT a).dflag q) := by
  cases q with
  | weight w =>
      unfold dflag bflag
      simp only [shiftT_glSub, FlagIx.sub, shiftT_gsys, gauge_tateAction.tateTwist_W]
      exact f (.weight (w + 2*a))
  | hodge p =>
      unfold dflag bflag
      simp only [shiftT_glSub, FlagIx.sub, shiftT_gsys, gauge_tateAction.tateTwist_F]
      exact f (.hodge (p+a))

/-! ## Spreading with direct frames -/

variable {i : ℤ}

lemma Soft.direct [CrossKit] {X : Cell (SchFT M)} (h : Soft X) (i : ℤ) :
    ∀ᶠ N in atTop, ∀ (e : M ≤ N) (x : Fiber X (into e)),
      ∃ (m : ℕ) (r : Frame x.cell i (Fin m)), r.Direct := by
  filter_upwards [h.eventually_build i] with N g e x
  obtain ⟨m,η,h⟩ := g e x
  obtain ⟨r,a⟩ := h.dframe.mark
  refine ⟨_,r,?_⟩
  unfold Frame.Direct
  rw [a]
  refine ⟨η,fun t _ y j => ?_⟩
  have z := h.eval t y y j
  rw [Fiber.map_id, Cell.pullD_id] at z
  exact z

namespace LiftSources

open OAI.NumberTheory.Transcendence.Spread

lemma proper [CrossKit] [Nonempty (ModelQ k)]
    {U : Cell (SchFT k)} (hU : SmoothProjCell U) (i : ℤ) :
    ∀ᶠ J : ModelQ k in atTop, ∃ (X : Cell (SchFT J)) (x : Fiber X J.inc)
      (m : ℕ) (r : Frame X i (Fin m)),
      SmoothProjCell X ∧ x.cell = U ∧ r.Direct := by
  have : Spreads (@Smooth ⊓ @IsProjective : MorphismProperty Scheme.{0}) :=
    ⟨fun hf hl hp => (hf.spread @Smooth hl hp.1).and (hf.spread @IsProjective hl hp.2)⟩
  obtain ⟨M,X,a,c,h⟩ := (spread_cell U (@Smooth ⊓ @IsProjective)
    (fun j => ⟨hU.smooth j,hU.projective j⟩)).exists
  have hs : Soft X := fun j => (h j).1
  let x : Fiber X M.inc := ⟨U,a,c⟩
  filter_upwards [eventually_ge_atTop M, hs.direct i] with J e g
  let y := Fiber.std X (into e)
  obtain ⟨m,r,d⟩ := g e y
  refine ⟨_,y.gen x,m,r,⟨hs.std _,fun j => ?_⟩,rfl,d⟩
  exact MorphismProperty.of_isPullback ((X.X j).cart _).pb (h j).2

attribute [local instance] smoothOfRelativeDimension_isStableUnderBaseChange

open Scheme in
-- As also in Proper.Marked (local there)
private lemma spreads_dim [CrossKit] (d : ℕ) :
    Spreads (@SmoothOfRelativeDimension.{0} d) := by
  constructor
  intro I _ _ _ X S _ _ f cart fp hp
  obtain ⟨h,g⟩ := Hom.smoothOfRelativeDimension_iff_rdim.mp hp
  filter_upwards [cart.spread @Smooth fp h, cart.spread_rdim fp (· = d) h g]
    with i h g
  exact Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨h,g⟩

open Cell.Along Scheme in
private lemma single [CrossKit] [Nonempty (ModelQ k)]
    (U : SchFT k) (d : ℕ) (h : Smooth U.π) (dim : ∀ x, U.π.rdim x = d)
    (p : MorphismProperty Scheme.{0}) [Spreads p] [p.IsStableUnderBaseChange]
    (hp : p U.π) (i : ℤ) :
    ∀ᶠ J : ModelQ k in atTop, ∃ (X : SchFT J) (x : Fiber (Cell.single X) J.inc)
      (m : ℕ) (r : Frame (Cell.single X) i (Fin m)),
      Smooth X.π ∧ (∀ z, X.π.rdim z = d) ∧ p X.π ∧
      x.cell = Cell.single U ∧ r.Direct := by
  have := spreads_dim d
  have : Spreads (@SmoothOfRelativeDimension d ⊓ p) :=
    ⟨fun hf hl hs => (hf.spread (@SmoothOfRelativeDimension d) hl hs.1).and (hf.spread p hl hs.2)⟩
  have fp : IsFP U.π := .mk
  obtain ⟨M,X,⟨g,b⟩,⟨u⟩⟩ := (sft_descends (tower k).spec U fp
    (@SmoothOfRelativeDimension d ⊓ p)
    ⟨Hom.smoothOfRelativeDimension_iff_rdim.mpr ⟨h,dim⟩,hp⟩).exists
  change SchFT M at X
  change U ≅ X.baseChange (Sp.map M.inc) at u
  let z := ((SFT.Cart.ofIso u).comp (X.cart _)).cast (Category.id_comp _)
  let x : Fiber (Cell.single X) M.inc := ⟨_,singleCart z,isCart_singleCart z⟩
  have hs : Soft (Cell.single X) :=
    fun _ => (Hom.smoothOfRelativeDimension_iff_rdim.mp g).1
  filter_upwards [eventually_ge_atTop M, hs.direct i] with J e h
  let c := X.cart (Sp.map (into e))
  let y : Fiber (Cell.single X) (into e) := ⟨_,singleCart c,isCart_singleCart c⟩
  obtain ⟨m,r,hd⟩ := h e y
  obtain ⟨sm,dm⟩ := Hom.smoothOfRelativeDimension_iff_rdim.mp
    (MorphismProperty.of_isPullback c.pb g)
  exact ⟨_,y.gen x,_,r,sm,dm,MorphismProperty.of_isPullback c.pb b,rfl,hd⟩

end LiftSources

section
variable [Core] {X : Cell (SchFT M)} {m : ℕ} {Y : GSys s n} {a : ℤ}

lemma TwistedSource.for_frame (x : Fiber X M.inc)
    (r : Frame X i (Fin m)) (h : TwistedSource Y x.cell i a) :
    Y.Subquotient (((Template.cell r).shiftT a).gsys s M.inc) := by
  rw [Template.shiftT_gsys,(Core.frame r).gsys_cell s x,Frame.gsys]
  obtain ⟨_,_,_,b,g⟩ := h
  exact g.trans ((Cell.isomorphic_gsys_basis s b _).subquotient.tateTwist _ _)

lemma EmbedsTwisted.for_frame (x : Fiber X M.inc)
    (r : Frame X i (Fin m)) (h : EmbedsTwisted Y x.cell i a) :
    ∃ f, Y.IsHom (((Template.cell r).shiftT a).gsys s M.inc) f ∧
      Function.Injective f.mulVec := by
  rw [Template.shiftT_gsys,(Core.frame r).gsys_cell s x,Frame.gsys]
  obtain ⟨_,_,_,b,c,hc,j⟩ := h
  obtain ⟨g,hg,v⟩ := Cell.isomorphic_gsys_basis s b (r.frames s x).b
  exact ⟨_,(hg.tateTwist _ _).comp hc, minj_mul v.1 j⟩

end

/-! ## Proper reduction and flags -/

class ProperFlow : Prop where
  flows {k : Type} [Field k] [CharZero k] {M : ModelQ k}
    {X : Cell (SchFT M)} (h : SmoothProjCell X) {i : ℤ}
    {m : ℕ} {r : Frame X i (Fin m)} (d : r.Direct)
    (s : k →+* ℂ) (q : FlagIx) : Flows s ((Template.cell r).dflag q)

lemma Template.proper_gen [CrossKit] [GenericSources] (T : Template M n) (s : k →+* ℂ) :
    ∃ (J : ModelQ k) (_ : M ≤ J) (X : Cell (SchFT J))
      (i a : ℤ) (m : ℕ) (r : Frame X i (Fin m)),
      SmoothProjCell X ∧ 0 ≤ a ∧ r.Direct ∧
        (T.gsys s M.inc).Subquotient (((cell r).shiftT a).gsys s J.inc) := by
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨U,i,a,h,g,p⟩ := (GenericSources.has _ ((Core.sound T).nori s M.inc)).proper
  obtain ⟨J,e,X,x,m,r,h,k,d⟩ :=
    ((eventually_ge_atTop M).and (LiftSources.proper h i)).exists
  exact ⟨J,e,X,i,a,m,r,h,g,d,TwistedSource.for_frame x r (k.symm ▸ p)⟩

theorem FlagFlow.of_hypotheses [CrossKit] [GenericSources] [ArchTateTheory] [ProperFlow] :
    FlagFlow where
  flows s T q := by
    obtain ⟨_,e,_,_,_,_,r,h,-,d,p⟩ := T.proper_gen s
    exact Template.flow_present e p ((Template.cell r).shiftT_flow (ProperFlow.flows h d s) _ q)

/-! ## Reduction tables -/

theorem ReductionTables.of_hypotheses [CrossKit] [GenericSources] [FlagFlow] :
    ReductionTables := by
  constructor
  intro k _ _ M n _ _ T
  have : Nonempty (ModelQ k) := ⟨M⟩
  obtain ⟨s⟩ := M.complex
  have nori := (Core.sound T).nori s M.inc
  have sources := GenericSources.has _ nori
  refine ⟨T.flag_table,?_,?_,?_⟩
  · -- smooth affine top degree
    obtain ⟨U,d,a,h,aff,dim,ha,p⟩ := sources.top
    obtain ⟨J,j,X,x,m,r,h,dim,hX,g,b⟩ :=
      ((eventually_ge_atTop M).and (LiftSources.single U d h dim
        @IsAffineHom (isAffineHom_of_isAffine _) d)).exists
    rw [← g] at p
    obtain ⟨N,e,c,l⟩ := Template.present_table j (p.for_frame x r)
    refine ⟨⟨J.base,show IsDomain J from inferInstance,X,h,
      isAffine_of_isAffineHom X.π,d,dim,a,ha,m,r,b⟩, N,j.trans e,into e,c,?_⟩
    intro K _ t
    specialize l K t
    rw [Template.shiftT_eval] at l
    exact l
  · -- proper cell
    obtain ⟨J,j,X,i,a,m,r,h,ha,b,p⟩ := T.proper_gen s
    obtain ⟨N,e,c,l⟩ := Template.present_table j p
    refine ⟨⟨J.base,show IsDomain J from inferInstance,X,h.smooth,h.projective,i,a,ha,m,r,b⟩,
      N,j.trans e,into e,c,?_⟩
    intro K _ t
    specialize l K t
    rw [Template.shiftT_eval] at l
    exact l
  · -- grade zero
    obtain ⟨r,Z,z⟩ := sources.weights.weights.exists_weightQuot 0
    obtain ⟨U,d,i,a,h,proj,dim,ha,w,p⟩ := (GenericSources.has Z
      ((tensorClosed_isNori s).subquotient nori z.subquotient)).pure _
        (z.pureWeight sources.weights.exhausts)
    obtain ⟨J,j,X,x,m,r,h,dim,hX,g,b⟩ :=
      ((eventually_ge_atTop M).and (LiftSources.single U d h dim
        @IsProjective proj i)).exists
    rw [← g] at p
    obtain ⟨_,hf,hi⟩ := p.for_frame x r
    obtain ⟨N,e,c,l⟩ := Template.grade_table j z hf hi
    refine ⟨⟨J.base,show IsDomain J from inferInstance,X,h,hX,d,dim,i,a,ha,
      sub_eq_zero.mp w,m,r,b⟩, N,j.trans e,into e,c,?_⟩
    intro K _ t
    specialize l K t
    rw [Template.shiftT_eval] at l
    exact l

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked
