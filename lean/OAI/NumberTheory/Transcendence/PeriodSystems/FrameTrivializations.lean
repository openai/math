module

public import OAI.NumberTheory.Transcendence.PeriodSystems.FrameGluing
import OAI.NumberTheory.Transcendence.PeriodSystems.AffineCharts
import OAI.NumberTheory.Transcendence.Geo.Point.Residue

/-!
# Algebraic frames and trivializations

A frame is compatible with a valid atlas if it locally differs from a frame
on an affine chart by an invertible matrix of regular functions. Trivializations
on principal opens glue to a unique such frame precisely when the transition
matrices agree on double intersections.
-/

public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodSystems.FramedPeriodSystem

variable {n : Type} [DecidableEq n] [Fintype n]
  {W : MarkedBase} {K L : IntermediateField ℚ ℂ} {F : FramedPeriodSystem W n}
  {P : AffineProbe W K} {Q : AffineProbe W L}
  {X Y : P.Frame n}

theorem CompatibleFrame.via (x : F.CompatibleFrame X) (g : Q.Hom P) :
    F.CompatibleFrame (X ∘ g.map) where
  torus _ := x.torus _
  transition h _ := x.transition (h.trans g)

theorem CompatibleFrame.changed (x : F.CompatibleFrame X)
    (tor : ∀ v, (Y v).T = (X v).T) {d} (h : X.Changes Y d) :
    F.CompatibleFrame Y where
  torus v := (tor v).trans (x.torus v)
  transition g _ z := by
    obtain ⟨_, r⟩ := x.transition g z
    exact ⟨_, r.trans (h.via g)⟩

theorem Valid.glue (f : F.Valid) {s : Set P.A} (cover : Ideal.span s = ⊤)
    (x : ∀ a ∈ s, F.CompatibleFrame (X.away a)) :
    F.CompatibleFrame X where
  torus v := by
    obtain ⟨a, ha, hv⟩ := (P.span_eq_top_iff_exists_eval_ne_zero _).mp cover v
    obtain ⟨_, rfl⟩ := (P.mem_range_away a _).mpr hv
    exact (x a ha).torus _
  transition {_} {Q} g _ y := by
    apply AffineProbe.Frame.Changes.glue (s := g.r '' s)
    · rw [← Ideal.map_span, cover, Ideal.map_top]
    rintro _ ⟨a, ha, rfl⟩
    let k := (Q.awayMap (g.r a)).trans g
    have u : IsUnit (k.r a) := Q.away_unit _
    have e : X.away a ∘ (k.liftAway u).map = (AffineProbe.Frame.away (X ∘ g.map) (g.r a)) :=
      funext fun v => congrArg X (k.map_liftAway u v)
    rw [← e]
    exact (x a ha).transition (k.liftAway u) (f.via _ y)

theorem Valid.exists_chart_isFrame (v : F.Valid)
    (le : W.field ≤ K) (field_le_qbar : K ≤ qbar) (t : W.Cover) :
    ∃ P : AffineProbe W K, P.IsChart ∧ t ∈ Set.range P.lift ∧ ∃ X : P.Frame n, F.IsFrame X := by
  obtain ⟨P,hP,y,rfl⟩ := W.exists_chart le field_le_qbar t
  obtain ⟨a, ha, hy⟩ := (P.span_eq_top_iff_exists_eval_ne_zero _).mp (v.cover P) y
  obtain ⟨X,hX⟩ := ha
  obtain ⟨u,rfl⟩ := (P.mem_range_away _ _).mpr hy
  exact ⟨_, hP.away a, ⟨u,rfl⟩, X, hX⟩

open AlgebraicGeometry in
/-- Coverage through E-charts. -/
theorem span_eq_top_of_charts
    (c : ∀ t, ∃ Q : AffineProbe W W.field, Q.IsChart ∧ t ∈ Set.range Q.lift ∧
      ∃ Y : Q.Frame n, F.IsFrame Y)
    (P : AffineProbe W K) :
    Ideal.span {a | ∃ (Q : AffineProbe W W.field) (_ : (P.away a).Hom Q)
      (Y : Q.Frame n), Q.IsChart ∧ F.IsFrame Y} = ⊤ := by
  apply (P.span_eq_top_iff_exists_eval_ne_zero _).mpr
  intro v
  obtain ⟨Q, hQ, ⟨u,e⟩, _, y⟩ := c (P.lift v)
  obtain ⟨a, ha, g⟩ := hQ.exists_away_hom (P := P) (P.point v).pt.support
    ⟨(Q.point u).pt.support, by
      rw [← Scheme.pt.support_pt, ← Scheme.pt.support_pt, ← Q.coveringPoint, ← P.coveringPoint, e]⟩
  rw [Sp.support_asIdeal_field, Sol.toRingHom_pt] at ha
  exact ⟨a, ⟨_, g.some, _, hQ, y⟩, ha⟩

theorem Valid.compatibleFrame_iff_span_eq_top (f : F.Valid) (X : P.Frame n) :
    F.CompatibleFrame X ↔
    Ideal.span {a | ∃ (Q : AffineProbe W W.field) (g : (P.away a).Hom Q)
        (Y : Q.Frame n), Q.IsChart ∧ F.IsFrame Y ∧
      (∀ v, (X.away a v).T = (Y (g.map v)).T) ∧
      ∃ d, AffineProbe.Frame.Changes (Y ∘ g.map) (X.away a) d} = ⊤ := by
  constructor
  · intro x
    apply span_eq_top_of_subset (span_eq_top_of_charts (f.exists_chart_isFrame le_rfl W.field_le_qbar) P)
    rintro a ⟨Q,g,Y,hQ,y⟩
    exact ⟨Q,g,Y,hQ,y,fun v => (x.torus _).trans ((f.read y).torus (g.map v)).symm,
      x.transition _ (f.via g y)⟩
  intro h
  apply f.glue h
  rintro a ⟨_, g, _, -, y, tor, _, r⟩
  exact (f.compatibleFrame (f.via g y)).changed tor r

end OAI.NumberTheory.Transcendence.PeriodSystems.FramedPeriodSystem

/-! ## Algebraic transitions and operations

Similar to FramedPeriodSystem.Operations. Here complexPoint transition matrices.
-/

namespace OAI.NumberTheory.Transcendence.PeriodSystems.AffineProbe.Frame.Changes
open Groups Matrix

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
  {W : MarkedBase} {K : IntermediateField ℚ ℂ}
  {P : AffineProbe W K}
  {X X' : P.Frame n} {Y Y' : P.Frame m}
  {g : GL n P.A} {h : GL m P.A}

theorem sum (x : X.Changes X' g) (y : Y.Changes Y' h) :
    Changes (fun v => (X v).sum (Y v)) (fun v => (X' v).sum (Y' v)) (glSum (g,h)) := by
  intro v
  rw [map_glSum, RSys.sum_P, RSys.sum_P, x v, y v, ← map_mul]
  rfl

theorem tensor (x : X.Changes X' g) (y : Y.Changes Y' h) :
    Changes (fun v => (X v).tens (Y v)) (fun v => (X' v).tens (Y' v)) (glTens (g,h)) := by
  intro v
  rw [map_glTens, RSys.tens_P, RSys.tens_P, x v, y v, ← map_mul]
  rfl

theorem dual (x : X.Changes X' g) :
    Changes (fun v => (X v).dual) (fun v => (X' v).dual) (glDual g) := by
  intro v
  rw [map_glDual, RSys.dual_P, RSys.dual_P, x v, map_mul]

theorem reindex (x : X.Changes X' g) (e : n ≃ m) :
    Changes (fun v => (X v).reindex e) (fun v => (X' v).reindex e) (glReindex e g) := by
  intro v
  rw [map_glReindex]
  change glReindex e (X' v).P = glReindex e _ * glReindex e (X v).P
  rw [x v, map_mul]

end OAI.NumberTheory.Transcendence.PeriodSystems.AffineProbe.Frame.Changes

/-! ## Frames by trivialization matrices on a principal cover

Compatible local de Rham trivializations determine the comparison frame.
-/

namespace OAI.NumberTheory.Transcendence.PeriodSystems.FramedPeriodSystem

open Groups Matrix

variable {n : Type} [DecidableEq n] [Fintype n]
  {W : MarkedBase} {K : IntermediateField ℚ ℂ} {F : FramedPeriodSystem W n}
  {P : AffineProbe W K}

lemma awayMap_of_dvd_map {c a : P.A} (h : a ∣ c) (v) :
    (P.awayMap a).map ((P.awayMap_of_dvd h).map v) = (P.awayMap c).map v :=
  AffineProbe.Hom.map_liftAway ..

lemma frame_comp_awayMap_of_dvd {c a : P.A} (h : a ∣ c) (X : P.Frame n) :
    X.away a ∘ (P.awayMap_of_dvd h).map = X.away c :=
  funext fun _ => congrArg X (awayMap_of_dvd_map h _)

variable {s : Set P.A}

/-- Trivialization matrices on pages on D(a) give a frame:
on double intersections second matrix times transition
equals first matrix. -/
@[expose] def CompatibleTrivializations (Y : ∀ a : s, (P.away a).Frame n)
    (d : ∀ a : s, GL n (P.away a).A) : Prop :=
  ∀ a b : s,
    let i := P.awayMap_of_dvd (dvd_mul_right (a : P.A) (b : P.A))
    let j := P.awayMap_of_dvd (dvd_mul_left (b : P.A) (a : P.A))
    ∀ t, AffineProbe.Frame.Changes (Y a ∘ i.map) (Y b ∘ j.map) t →
      GeneralLinearGroup.map j.r (d b) * t = GeneralLinearGroup.map i.r (d a)

variable {Y : ∀ a : s, (P.away a).Frame n}

theorem CompatibleFrame.trivialization (p : ∀ a, F.IsFrame (Y a)) {X : P.Frame n} (x : F.CompatibleFrame X) :
    ∃! d, CompatibleTrivializations Y d ∧ ∀ a, (Y a).Changes (X.away a) (d a) := by
  have h : ∀ a : s, ∃ t, (Y a).Changes (X.away a) t :=
    fun a => x.transition _ (p a)
  choose d hd using h
  refine ⟨d, ⟨?_, hd⟩, fun _ k => funext fun a => (k.2 a).unique (hd a)⟩
  intro a b i j t ht
  have r := (hd a).via i
  have s := (hd b).via j
  unfold i at r
  unfold j at s
  rw [frame_comp_awayMap_of_dvd] at r s
  exact (ht.trans s).unique r

theorem Valid.trivialize (f : F.Valid) (cover : Ideal.span s = ⊤)
    (p : ∀ a, F.IsFrame (Y a)) {d} (h : CompatibleTrivializations Y d) :
    ∃! X : P.Frame n, F.CompatibleFrame X ∧ ∀ a, (Y a).Changes (X.away a) (d a) := by
  have lifts v : ∃ (a : s) (u : (P.away a).LiftedPoint), (P.awayMap a).map u = v := by
    obtain ⟨a, ha, hv⟩ := (P.span_eq_top_iff_exists_eval_ne_zero s).mp cover v
    exact ⟨⟨_,ha⟩, (P.mem_range_away a v).mpr hv⟩
  let C (a : s) (u) := (P.away a).evalGL u (d a) * (Y a u).P
  have same (a b : s) {w} {u v} (e : (P.awayMap a).map u = w) (l : (P.awayMap b).map v = w) :
      C a u = C b v := by
    let i := P.awayMap_of_dvd (dvd_mul_right (a : P.A) (b : P.A))
    let j := P.awayMap_of_dvd (dvd_mul_left (b : P.A) (a : P.A))
    obtain ⟨z,rfl⟩ := (P.mem_range_away ((a : P.A) * b) w).mpr (by
      rw [map_mul]
      exact mul_ne_zero ((P.mem_range_away _ w).mp ⟨_,e⟩) ((P.mem_range_away _ w).mp ⟨_,l⟩))
    rw [show u = i.map z from
      (P.isOpenEmbedding_away _).injective (e.trans (awayMap_of_dvd_map _ z).symm),
      show v = j.map z from
      (P.isOpenEmbedding_away _).injective (l.trans (awayMap_of_dvd_map _ z).symm)]
    obtain ⟨t, ht⟩ := f.transition (f.via i (p a)) (f.via j (p b))
    let m := (P.away ((a : P.A) * b)).evalGL (n := n) z
    change m (GeneralLinearGroup.map i.r (d a)) * ((Y a ∘ i.map) z).P =
      m (GeneralLinearGroup.map j.r (d b)) * ((Y b ∘ j.map) z).P
    rw [← h a b t ht, map_mul, mul_assoc, ht z]
  choose b u e using fun v => lifts v
  let X : P.Frame n := fun v => { P := C (b v) (u v), T := F.torus (P.lift v) }
  have changes a : (Y a).Changes (X.away a) (d a) :=
    fun _ => same _ _ (e _) rfl
  refine ⟨X, ⟨f.glue cover ?_, changes⟩, ?_⟩
  · intro a ha
    exact (f.compatibleFrame (p ⟨a,ha⟩)).changed (fun v => ((f.read (p ⟨a,ha⟩)).torus v).symm)
      (changes _)
  · intro Z hz
    funext v
    obtain ⟨a,v,rfl⟩ := lifts v
    exact RSys.ext ((hz.2 a v).trans (changes a v).symm) (hz.1.torus _)

end OAI.NumberTheory.Transcendence.PeriodSystems.FramedPeriodSystem
