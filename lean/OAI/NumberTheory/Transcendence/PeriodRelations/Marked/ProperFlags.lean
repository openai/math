module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Marked.ProperBaseChange
public import OAI.NumberTheory.Transcendence.Geo.Deligne.HodgeComparison
import OAI.NumberTheory.Transcendence.Geo.Proj.BaseChange
import OAI.NumberTheory.Transcendence.Geo.Deligne.Faithful
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Full

/-!
# The proper-cell flags

Apply the range criterion:

* for weight, use the cut projection;
* for Hodge, use truncation.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Marked.ProperFlow

open AlgebraicGeometry CategoryTheory Matrix
open Cell Geo MumfordTate Groups

variable {k : Type} [Field k] [CharZero k] {M : ModelQ k} {s : k →+* ℂ}
variable {U : Cell (SchFT M)} {i : ℤ} {m : ℕ}
variable {r : Frame U i (Fin m)}

lemma fiber_proj {S T : Scheme.{0}} (X : Cell (SFT T)) (d : ℤ) (u : S ⟶ T) :
    bchMap u (X.through d).proj = ((X.bch u).through d).proj := by
  ext i j
  exact ZArrow.mapZ_delta ..

lemma fiber_good (h : SmoothProjCell U) (t : M →+* ℂ) :
    SmoothProjCell (Fiber.std U t).cell :=
  ⟨Soft.std h.smooth _, fun j =>
    MorphismProperty.of_isPullback ((U.X j).cart _).pb (h.projective j)⟩

variable [CrossKit]
local notation "idc" => RingHom.id ℂ

lemma fiber_flag (r : Frame U i (Fin m)) {t : M →+* ℂ} (x : Fiber U t) (q : FlagIx) :
    (Template.cell r).dflag q (.complex t) =
      glSub (r.frames idc x).period
        (q.sub (x.cell.gsys idc i (r.frames idc x).b) (hodgeGauge idc)) := by
  change glSub ((Template.cell r).period ((idc).comp t))
    (q.sub ((Template.cell r).gsys idc t) _) = _
  rw [(Core.frame r).period_cell idc x, (Core.frame r).gsys_cell idc x]
  rfl

lemma cut_W [GenericSources]
    {X : Cell (SchFT ℂ)} (h : SmoothProjCell X)
    (b : X.Frames idc i (Fin m))
    (w d : ℤ) (hd : d = i - (w + 1)) :
    glSub b.period ((X.gsys idc i b.b).W (hodgeGauge idc) w) =
      LinearMap.range (b.d.equivFun.toLinearMap ∘ₗ pullD i (X.through d).proj) := by
  let f := (X.through d).proj
  obtain ⟨l,⟨a⟩⟩ := Frames.Existence.fin (X.through d).high idc i
  have z := GenericSources.cut idc h i d w 0 (by omega) b.b a.b
  rw [RSys.tateTwist_zero] at z
  rw [← z]
  let D := LinearMap.toMatrixOver idc a.d b.d (pullD i f)
  have g : D.mulVecLin ∘ₗ a.d.equivFun.toLinearMap =
      b.d.equivFun.toLinearMap ∘ₗ pullD i f := by
    apply LinearMap.ext
    intro x
    exact LinearMap.toMatrix_mulVec_repr a.d b.d _ x
  rw [msq_glSub_range (Frames.period_pull f a b), ← g,
    LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.mpr a.d.equivFun.surjective)]

lemma weight [GenericSources] [ArchTheory] (h : SmoothProjCell U) (hr : r.Direct) (w : ℤ) :
    Flows s ((Template.cell r).dflag (.weight w)) := by
  let d := i - (w+1)
  let Y := (U.through d).high
  have hY : SmoothProjCell Y := ⟨fun j => h.smooth j.val,fun j => h.projective j.val⟩
  refine via h hr s _ .all hY (pullN i (U.through d).proj) ?_
  intro t
  let x := Fiber.std U t
  let y := Fiber.std Y t
  let f : x.cell ⟶ y.cell := (x.cell.through d).proj
  refine ⟨y, ((coords r x).comp (pullD i f)).comp (y.cell.fromN i), ?_, ?_⟩
  · rw [fiber_flag _ x, FlagIx.sub,
      LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr (Soft.fromN hY.smooth idc y i).surjective)]
    exact cut_W (fiber_good h t) (r.frames idc x) w d rfl
  · intro z
    have sq : x.π.Comm y.π f (U.through d).proj := by
      have p := Along.comm_bc (Sp.map t) (U.through d).proj
      rw [fiber_proj] at p
      exact p
    rw [LinearMap.comp_apply, LinearMap.comp_apply, pullD_fromN]
    exact congrArg (fun v => coords r x (x.cell.fromN i v))
      (Cx.square_H_apply (sq.pull (Nbase t)) z)

section
omit [CrossKit]
open ZArrow
local notation "oF" => SnPair.openF (Sp ℂ)

lemma lift_sn (X : Cell (SchFT ℂ)) (h : SmoothProjCell X) :
    ∃ B : Cell (SNC ℂ), B.snCell = X ∧ ∀ j, IsIso (B.X j).j := by
  have := h.smooth
  have := h.projective
  let Y j := SnPair.compact (X.X j)
  have sur (i j) : Function.Surjective
      (mapZ oF : (Y i ⟶ℤ Y j) → (X.X i ⟶ℤ X.X j)) :=
    fun a => (FreeAbelianGroup.mem_range_map ((SnPair.openF _).map (X := Y i) (Y := Y j)) a).mpr
      (fun f _ => ⟨SnPair.compactMap f,rfl⟩)
  let B := X.lift oF Y (fun _ => Iso.refl _) (fun i j => sur i j _)
  refine ⟨B,?_,fun j => inferInstanceAs (IsIso (Y j).j)⟩
  have d : B.snCell.d = X.d := by
    funext i j
    change mapZ oF (B.d i j) = _
    erw [mapZ_lift_d]
    exact (id_comp _).trans (comp_id _)
  exact (Cell.mk.injEq ..).mpr ⟨rfl,HEq.rfl,HEq.rfl,HEq.rfl,heq_of_eq d⟩

open DiffSpace

attribute [local implicit_reducible] SnPair.openF

lemma memFD [HodgeComparison] (X : Cell (SchFT ℂ)) (h : SmoothProjCell X)
    (p) (x : X.HD i) :
    x ∈ X.FD i p ↔ ∃ y, X.fromN i ((X.cohNat (Ninc ℂ p)).H i y) = x := by
  obtain ⟨B,rfl,hj⟩ := lift_sn X h
  have sq :
      (B.cohAlong oF (LogOpen ℂ)).comp (B.cohNat (Loginc ℂ p)) =
      (B.snCell.cohNat (Ninc ℂ p)).comp (B.cohAlong oF (logsOpen (derivedF p) ℂ)) := by
    rw [cohAlong_pre, cohAlong_post]
    exact congrArg _ (logsMap_open _)
  rw [sn_mem_FD _ idc]
  have e := (B.qiso_cohAlong oF (a := logsOpen (derivedF p) ℂ)
    (fun _ => logsOpen_qiso_of_isIso _ _) i).surjective
  symm
  refine e.exists.trans (exists_congr fun y => ?_)
  rw [fromLog_eq,Cx.square_H_apply sq]

end

open DiffSpace

def nfMap {A : Type} [CommRing A] (X : Cell (SchFT A)) (i p : ℤ) :
    Coh (derivedF p) X i →ₗ[A] X.HN i :=
  (X.cohNat (Ninc A p)).HLinear (cohNat_linear (naiveMap_linear _)) i

variable [ArchTheory] [HodgeComparison]

omit [CrossKit] in
lemma rangeF {X : Cell (SchFT ℂ)} (h : SmoothProjCell X)
    (b : X.Frames idc i (Fin m)) (p : ℤ) :
    glSub b.period ((X.gsys idc i b.b).F (hodgeGauge idc) p) =
      LinearMap.range (b.d.equivFun.toLinearMap ∘ₗ X.fromN i ∘ₗ nfMap X i p) := by
  have z := b.arch_dRSub_F ⊥ p
  rw [vecSpan_id] at z
  rw [b.gsys_F,show glSub b.period (b.F p) = b.FD p from z]
  ext x
  rw [Frames.mem_FD,memFD X h]
  exact exists_congr fun _ => b.d.equivFun.eq_symm_apply.symm.symm

section
omit [CrossKit] [ArchTheory] [HodgeComparison]

-- Wrap Along.pull_square with an un-applied square hypothesis
-- before instantiating the large theories.
lemma square_arg {S T : Scheme.{0}} {u : S ⟶ T}
    {P P' : (SFT S)ᵒᵖ ⥤ Cx} {Q Q' : (SFT T)ᵒᵖ ⥤ Cx}
    {a : Cx.NatX Q ((SFT.baseChangeFunctor u).op ⋙ P)}
    {b : Cx.NatX Q' ((SFT.baseChangeFunctor u).op ⋙ P')}
    {c : Cx.NatX Q Q'} {e : Cx.NatX P P'}
    (h : (e.whisker (SFT.baseChangeFunctor u).op).comp a = b.comp c) (W : SFT T) :
    (e.app (.op (W.baseChange u))).comp (a.app (.op W)) =
      (b.app (.op W)).comp (c.app (.op W)) :=
  congrArg (fun f => f.app (.op W)) h
end

lemma hodge (h : SmoothProjCell U) (hr : r.Direct) (p : ℤ) :
    Flows s ((Template.cell r).dflag (.hodge p)) := by
  refine via h hr s _ (.cut p) h (nfMap U i p) ?_
  intro t
  let x := Fiber.std U t
  refine ⟨x, coords r x ∘ₗ x.cell.fromN i ∘ₗ nfMap x.cell i p, ?_, ?_⟩
  · rw [fiber_flag _ x]
    exact rangeF (fiber_good h t) (r.frames idc x) p
  · intro z
    exact congrArg (fun v => coords r x (x.cell.fromN i v))
      (Cx.square_H_apply
        (x.π.pull_square (naiveBase (derivedF p) t) (Nbase t) (Ninc M p) (Ninc ℂ p)
          (square_arg (naiveMap_base (incF p) t).symm)) z)

public theorem of_hypotheses [GenericSources] : ProperFlow := by
  constructor
  intro _ _ _ _ _ h _ _ _ d _ q
  cases q with
  | weight => exact weight h d _
  | hodge => exact hodge h d _

end OAI.NumberTheory.Transcendence.PeriodRelations.Marked.ProperFlow
