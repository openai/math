module

public import OAI.MeasureTheory.Langlands.MapOrZero

public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Scene
public import OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Graph
public import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.ConduitTrace

/-!
# Calibrating references from the cube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

open Gram Spec ArithmeticIntersections Arith ED _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius

variable {E : Ac.{0}} [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
    {S : Arith} {T : Trace S.G E}
variable {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
  {D : Data q.Mat} {B C : E} {Q : S.B}

variable {g : Cube d D B} {i : Mor C B} {b : T.Place Q C}
  {f : Frames d D} {r : Label (Q ⊗ₒ Q) (OrthoGroup d)}
  (h : Scene g T i b f r)
  {B' : E} {k : Mor B' B} {e : Set (D.W (Fin d))}

def evOne (y : BasisLabel d q.Mat) : BasisVal d := fun j => y j 1

namespace Scene

include h

theorem compact_ref : IsCompact (evOne '' f.K) :=
  h.frames.compact.image (by unfold evOne; fun_prop)

theorem spans {y} (hy : y ∈ evOne '' f.K) :
    Submodule.span ℝ (Set.range y) = ⊤ := by
  obtain ⟨x, hx, rfl⟩ := hy
  have hi : LinearIndependent ℝ (evOne x) := by
    unfold evOne
    simpa using h.frames.basis x hx 1
  exact hi.span_eq_top_of_card_eq_finrank (by simp [V])

variable [Division] {s : Scalar S}
  {F F' : Ref Q d} {c : T.Place (F.A 0) C} {c' : T.Place (F'.A 0) C}
  (p : Vistas.Partner g s T i b f F c F c)
  (p' : Vistas.Partner g s T i b f F c F' c')


include p' in
theorem ae_ref : ∀ᵐ y ∂F'.m.law, y ∈ evOne '' f.K := by
  rw [h.leafLaw p'.toLeaf h.meas_yref]
  apply (ae_map_iff h.meas_yref.aemeasurable h.compact_ref.measurableSet).mpr
  exact Filter.Eventually.of_forall fun w => ⟨_, h.frames.mem w, rfl⟩

include p in
theorem visible {x t} (hv : Bound f F x t) : VisibleCall F x t := by
  have cont : Continuous (fun y : BasisVal d => max (score (-2) x y - t) 0) :=
    ((continuous_score _ _).sub continuous_const).max continuous_const
  unfold VisibleCall
  rw [h.leafLaw p.toLeaf h.meas_yref,
    integral_map h.meas_yref.aemeasurable
      cont.aestronglyMeasurable]
  have he := selfFee h.laws h.frames h.frames.good Set.Subset.rfl x
  unfold Bound at hv
  apply le_trans hv
  apply le_of_eq
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with w hw
  simp [hw.1, score]

variable [S.Full] [Spec.FrameAPI] (hs : s.Valid)
include hs p

include p' in
theorem partner : Spec.Partner s r F' F where
  valid := h.leafValid p'.toLeaf h.meas_yref
  compact := ⟨_, h.compact_ref, h.ae_ref p'⟩
  neutral := h.leafNeutral p'.toLeaf
  metric := by
    intro x x' U hU
    dsimp only
    rw [h.price h.meas_yref p.toLeaf hs p' (Sum.elim x x') U hU,
      h.weaveLaw p'.toLeaf h.meas_yref p.toLeaf]
    have hm := (h.weaveRead p'.toLeaf h.meas_yref p.toLeaf).measurable

    change (∫ w in window f (yref f) ⁻¹' U, fee4 D 1 x x' w ∂quadLaw f f.good) =
      ∫ y in U, cost x x' y ∂(quadLaw f f.good).map (window f (yref f))
    rw [setIntegral_map hU (continuous_cost x x').aestronglyMeasurable hm.aemeasurable]
    exact setIntegral_congr_ae (hm hU)
      ((refFee h.laws h.frames x x').mono (fun _ hw _ => hw))

theorem reference : Reference s r F where
  toPartner := h.partner p p hs
  spans := (h.ae_ref p).mono (fun _ => h.spans)

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas

end
end

/-!
# Firmness in a scene
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Scene

open Gram Spec ArithmeticIntersections Arith ED _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius

variable {E : Ac.{0}} [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
    {S : Arith} {T : Trace S.G E}
variable {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
  {D : Data q.Mat} {B C : E} {Q : S.B}

variable {g : Cube d D B} {i : Mor C B} {b : T.Place Q C}
  {f : Frames d D} {r : Label (Q ⊗ₒ Q) (OrthoGroup d)}
  (h : Scene g T i b f r)
  {B' : E} {k : Mor B' B} {e : Set (D.W (Fin d))}
variable [Division] {s : Scalar S}
  {F F' : Ref Q d} {c : T.Place (F.A 0) C} {c' : T.Place (F'.A 0) C}
  (p : Vistas.Partner g s T i b f F c F c)
  (p' : Vistas.Partner g s T i b f F c F' c')

open Gauge

abbrev hub (C : E) : IndepPair (Sb (C ⊗ₒ C)) (Sb (C ⊗ₒ C)) (Sb ((C ⊗ₒ C) ⊗ₒ (C ⊗ₒ C))) :=
  (WireSys.ofCategory E).pair _ _

omit [Division] in
theorem hub_rect (x y) : (hub C).rect x y = x.tensor y :=
  ((WireSys.ofCategory E).pair_rect _ _ x y).trans (cat_rect x y)

abbrev dial (T : Trace S.G E) (b : T.Place Q C) (r : Label (Q ⊗ₒ Q) (OrthoGroup d)) :=
  edge24 (T.route.send (T.route.pair b b) r) C C

omit [NeZero d] in
theorem posesPair :
    PlacesPair r (hub C) (dial T b r) F' F
      (T.point (T.pair c' b)) (T.point (T.pair c b)) :=
  ⟨T.route.cut (T.route.pair (T.route.pair c' b) (T.route.pair c b)),
    T.route.cyl _ _, T.route.lcyl _ _, T.route.send_edge24 c' c b r⟩


include h

omit [Division] in
theorem hub_top : 0 < rk (⊤ : Sb (C ⊗ₒ C)) := by
  rw [Sb.rk_top, len_tObj]
  exact mul_pos h.len_pos h.len_pos

include p p' in
theorem placement :
    Placement r F F' (T.point (T.pair c b)) (T.point (T.pair c' b)) (hub C) (dial T b r) where
  top := h.hub_top
  agree := (h.leafRead p.toLeaf h.meas_yref).eq (h.leafRead p'.toLeaf h.meas_yref) .rfl
  first := posesPair
  second := posesPair

variable {core warm : Set (Sb (C ⊗ₒ C))} [S.Full]

include p

theorem promotes (hv : Vis T b f F c F' c' core warm) :
    Promotes F F' (T.point (T.pair c b)) (T.point (T.pair c' b)) core warm := by
  intro x hx q hq
  obtain ⟨j, j', hj⟩ := hv x hx q hq
  exact ⟨j, j', hj.mono (fun _ ht eq =>
    ⟨(ht eq).1, fun hq hw => h.visible p ((ht eq).2 hq hw)⟩)⟩

include p'

theorem firm [Spec.FrameAPI] [Calibration]
    (hs : s.Valid) (hsplit : Edge r → SplitsLater r)
    (hv : Vis T b f F c F' c' core warm)
    (hw : Cells warm (h.pairTape h.good))
    (hu : Upgrade (hub C) (dial T b r) core warm) : Firm F :=
  (Calibration.visible hs h.edgeValid (hsplit h.edgeValid)
    (h.reference p hs) (h.partner p p' hs) (h.placement p p') hu
    (hw.read (h.leafRead p.toLeaf h.meas_yref)) (h.promotes p hv)).2

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Scene

end
end

/-!
# Developing the films of shots
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Scene

open MeasureTheory.Langlands

open Gram Spec ArithmeticIntersections Arith ED _root_.MeasureTheory
open scoped Ac Analysis.Langlands.Frobenius

variable {E : Ac.{0}} [Tensor E] [Abel E] [Measured E] [TensorMeasured E]
    {S : Arith} {T : Trace S.G E}
variable {G : Type} [Group G] [TopologicalSpace G] {q : TimeMode G} {d : ℕ} [NeZero d]
  {D : Data q.Mat} {B C : E} {Q : S.B}

variable {g : Cube d D B} {i : Mor C B} {b : T.Place Q C}
  {f : Frames d D} {r : Label (Q ⊗ₒ Q) (OrthoGroup d)}
  (h : Scene g T i b f r)
  {B' : E} {k : Mor B' B} {e : Set (D.W (Fin d))}
variable [Division] {s : Scalar S}
  {F F' : Ref Q d} {c : T.Place (F.A 0) C} {c' : T.Place (F'.A 0) C}
  (p : Vistas.Partner g s T i b f F c F c)
  (p' : Vistas.Partner g s T i b f F c F' c')

open FrameBridge

variable [S.Full] [Spec.FrameAPI] (hs : s.Valid)
  {d₀ : Fin d → ℝ} {ε : ℝ}

def amount (g : Cube d D B) (e : Set (D.W (Fin d))) :=
  g.one.measure.real e

def joint (f : Frames d D) (e : Set (D.W (Fin d))) :=
  mapOrZero (window f f.Y) (quadLaw f e)

include h p hs

theorem predicts {j t A}
    (shot : Shot g s T i b f F c (event f d₀ ε) j t A) :
    Predicts (model f d₀) s r F ε (amount g (event f d₀ ε)) (joint f (event f d₀ ε)) j t A := by
  obtain ⟨B', k, a, pk⟩ := shot
  refine
    { valid := h.leafValid pk.toLeaf h.frames.meas_Y
      rank := ?_
      neutral := h.leafNeutral pk.toLeaf
      law := by
        rw [joint, mapOrZero_eq_map (h.weaveRead pk.toLeaf h.frames.meas_Y p.toLeaf).measurable.aemeasurable]
        exact h.weaveLaw pk.toLeaf h.frames.meas_Y p.toLeaf
      near := ?_
      price := ?_ }
  · rw [brank_place a, amount, Measure.real, ← Measure.restrict_apply_univ,
        ← pk.corner.measure_sub, Meter.measure_univ, Sb.rk_bot, Sb.rk_top,
        sub_zero, ENNReal.toReal_ofReal ((len E).nonneg _)]
  · rw [h.leafLaw pk.toLeaf h.frames.meas_Y]
    exact (event_band h.laws h.frames).mono (fun _ => band_near h.frames)

  · intro x U hU
    have hm := (h.weaveRead pk.toLeaf h.frames.meas_Y p.toLeaf).measurable
    rw [h.price h.frames.meas_Y p.toLeaf hs pk x U hU, joint, mapOrZero_eq_map hm.aemeasurable,
      setIntegral_map hU (continuous_square j t x).aestronglyMeasurable hm.aemeasurable]
    exact setIntegral_congr_ae (hm hU)
      ((slotFee h.laws h.frames pk.corner.meas Set.inter_subset_left j t x).mono
        (fun _ hw _ => hw))

variable {I : Type} {U : UFrame I} {R : Arith} [R.NeutralTensor]
  {L : PrimePlaces R} {m : PrimeMotion L G}
  {P : I → R.N} {pass : Passage U (fun _ => R) S}
  {u : Bridge pass (fun i => R.ofN (P i)) Q} {v : Place R}

theorem fits {W : Rod m P (Fin d) (Gram.BasisLabel d q.Mat)}
    (hw : Film g s T i b f F c u v (event f d₀ ε) W) :
    Fits (model f d₀) s r F u v ε (amount g (event f d₀ ε)) W (joint f (event f d₀ ε)) where
  pin := by
    obtain ⟨a, ha, he⟩ := hw.pin
    exact ⟨a, fun j => h.predicts p hs (ha j), he⟩
  move j _ _ hlim hc := by
    obtain ⟨a, ha⟩ := hw.move j hlim hc
    exact ⟨a, h.predicts p hs ha⟩


theorem develop
    (hc : Firm F) (hl : ClearCutLift u r)
    (hw : ∀ e, MeasurableSet e → e ⊆ f.good → 0 < D.law _ e →
      ∃ W : Rod m P _ _, Film g s T i b f F c u v e W) :
    ∃ M : Model q _ _, FrameBridge.Input M s r F u m v := by
  obtain ⟨d₀, hd⟩ := exists_event_pos h.laws h.frames
  refine ⟨model f d₀, {
    valid := hs
    good := model_good h.frames
    pos := h.pos
    edge := h.edgeValid
    reference := h.reference p hs
    firm := hc
    lift := hl
    fits := ?_
  }⟩
  intro ε hε
  obtain ⟨W, hW⟩ := hw _ (event_meas h.laws h.frames) Set.inter_subset_left (hd ε hε)
  exact ⟨_, W, _, h.fits p hs hW⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Vistas.Scene
