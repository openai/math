module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.PairModels
public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Relative.BettiMarking
public import OAI.NumberTheory.Transcendence.Lefschetz.StiffGeometry
import OAI.NumberTheory.Transcendence.PeriodRelations.LogCharts.Interior
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GaussManin.ParallelTransport
import OAI.NumberTheory.Transcendence.Geo.Smooth.PD
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchTheory

/-!
# Flat Betti sections and their de Rham frames

A logarithmic witness computes an interior smooth de Rham frame.
Flat Betti sections have unique coordinates in the resulting
comparison, and a flat section on a path-connected probe is determined
by its value at one point.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread.SpreadFrame

open AlgebraicGeometry CategoryTheory TopologicalSpace
open scoped _root_.Topology
open PeriodRelations PeriodRelations.Marked PeriodRelations.Adelic.Relative.GenericFiber
open Cell Module

variable {W : MarkedSpread} {Z Y : Cell (SchFT W.A)} {i : ℤ}
variable {n : Type} [DecidableEq n] [Fintype n]
variable (F : SpreadFrame W Z i n)

@[expose] public section

/-- An interior cell computing the comparison. -/
structure InteriorFrame (Y : Cell (SchFT W.A)) where
  f : Y ⟶ Z
  e : Basis n W.A (Y.HN i)
  shows : F.frame.toDFrame.Shows f e
  stiff : Y.Stiff (SFT.anOver _) (.id _)

/-- Small diagram of smooth leaves and interior cell. -/
structure SmoothFrame where
  J : Type
  [small : SmallCategory J]
  U : Cell J
  G : J ⥤ SchFT W.A
  smooth : ∀ j, Smooth (G.obj j).π
  interior : F.InteriorFrame (U.map G)

attribute [instance] SmoothFrame.small

variable {F} in
/-- Axis Katz operator on ordinary relative de Rham, on the basis. -/
def SmoothFrame.axisMatrix (L : F.SmoothFrame) (a : Axis W.A) : Matrix n n W.A :=
  Matrix.of fun k j =>
    L.interior.e.repr (a.op L.U L.G i (L.interior.e j)) k

open Marked.LogRecipe in
/-- Relating smooth frames to a logarithmic witness as supplied by `F.backing.log`. -/
structure HasSmoothFrames : Prop where
  interior (V : Cell (SNC W.A)) (f : inside V ⟶ Z)
    (b : Basis n W.A (LogCharts.LH V i))
    (h : F.frame.toDFrame.Shows f (fun j => restrictClass V (b j))) :
    (∀ j, Smooth ((inside V).X j).π) ∧
    ∃ I : F.InteriorFrame (inside V),
      I.f = f ∧ ∀ j, I.e j = restrictClass V (b j)
  present (Y : Cell (SchFT W.A)) (sm : ∀ j, Smooth (Y.X j).π)
    (I : F.InteriorFrame Y) :
    ∃ (L : F.SmoothFrame) (e : L.U.map L.G = Y), (e ▸ L.interior : F.InteriorFrame Y) = I
  nonempty : Nonempty F.SmoothFrame

/-- De Rham coordinates of the Betti class at this point. -/
def ReadsBettiCoordinates (p : W.A →+* ℂ) (z : Z.HB (Sp.pt p) ℂ i) (v : n → ℂ) : Prop :=
  let x := Fiber.std Z p
  let s := RingHom.id ℂ
  ∑ l, v l • x.cell.period s i (F.frame.d s x l) =
    x.π.pullB ℂ i (by rw [Sp.map_pt, Sp.toRingHom_pt]; rfl) z

def HasUniqueBettiCoordinates : Prop :=
  ∀ p z, ∃! v, F.ReadsBettiCoordinates p z v

/-- The given comparison matrix is the actual one in these frames. -/
def RealizesComparison (P : W.Cover → Matrix n n ℂ) : Prop :=
  ∀ t (x : Fiber Z (W.pointAt t).toRingHom),
    (F.atFiber (.id ℂ) x t rfl).period.val = P t

/-- A flat Betti section on the probe `p`, written in de Rham coordinates. -/
def IsFlatBettiSection {T : Type} [TopologicalSpace T]
    (p : T → W.A →+* ℂ) (v : T → n → ℂ) : Prop :=
  ∃ h : Continuous (Sp.pt ∘ p),
    ∃ z, ∀ t, F.ReadsBettiCoordinates (p t) (Z.evB ℂ i ⟨_, h⟩ t rfl z) (v t)

end

open Marked.LogRecipe in
private lemma exists_interiorFrame [Betti.StiffGeometry]
    (V : Cell (SNC W.A)) (f : inside V ⟶ Z)
    (b : Basis n W.A (LogCharts.LH V i))
    (h : F.frame.toDFrame.Shows f (fun j => restrictClass V (b j))) :
    (∀ j, Smooth ((inside V).X j).π) ∧
    ∃ I : F.InteriorFrame (inside V),
      I.f = f ∧ ∀ j, I.e j = restrictClass V (b j) := by
  have : IsRegularRing W.A := IsRegularRing.of_smooth W.E W.A
  obtain ⟨restriction, hrestriction⟩ := LogCharts.exists_interiorLinearEquiv V i
  let e := b.map restriction
  have he : ⇑e = fun j => restrictClass V (b j) := by
    funext j
    exact hrestriction (b j)
  refine ⟨fun j => inferInstanceAs (Smooth (V.X j).U.π),
    ⟨f, e, he.symm ▸ h, stiff_of_rigid (fun j => ?_)⟩, rfl, congrFun he⟩
  change ((SFT.anOver _).obj (V.X j).U).Rigid _
  exact SFT.rigid_of_sncAt _ (V.X j).j
    (fun _ _ => (V.X j).snc.sncAt _) (fun p => ∀ i, ¬ p i) (V.X j).range

public theorem hasSmoothFrames [Betti.StiffGeometry] : F.HasSmoothFrames := by
  have present (Y : Cell (SchFT W.A)) (sm : ∀ j, Smooth (Y.X j).π)
      (I : F.InteriorFrame Y) :
      ∃ (L : F.SmoothFrame) (e : L.U.map L.G = Y), (e ▸ L.interior : F.InteriorFrame Y) = I := by
    obtain ⟨U, e⟩ := PeriodRelations.Adelic.GaussManin.induce Y
    revert I
    rw [← e]
    intro I
    exact ⟨⟨_, U, inducedFunctor Y.X, sm, I⟩, rfl, rfl⟩
  refine ⟨exists_interiorFrame F, present, ?_⟩
  obtain ⟨V, _, f, b, h⟩ := F.backing.log
  obtain ⟨sm, I, _⟩ := exists_interiorFrame F V f b h
  obtain ⟨L, _⟩ := present _ sm I
  exact ⟨L⟩

public theorem hasUniqueBettiCoordinates [MumfordTate.FrameMixed] : F.HasUniqueBettiCoordinates := by
  intro p z
  dsimp [ReadsBettiCoordinates]
  let r := F.frame.frames (.id ℂ) (Fiber.std Z p)
  change ∃! v, r.D v = _
  exact r.bijective_D.existsUnique _

variable {F}
variable {T T' : Type} [TopologicalSpace T] [TopologicalSpace T']

public theorem IsFlatBettiSection.comp {p : T → W.A →+* ℂ} {v : T → n → ℂ}
    (h : F.IsFlatBettiSection p v) (c : C(T', T)) :
    F.IsFlatBettiSection (p ∘ c) (v ∘ c) := by
  obtain ⟨hp, z, hz⟩ := h
  let a : C(T, (Sp W.A).pt ℂ) := ⟨_, hp⟩
  refine ⟨hp.comp c.continuous, Z.resB ℂ i (a.comp c) a c (fun _ => rfl) z, fun t => ?_⟩
  erw [evB_resB]
  exact hz (c t)

public theorem RealizesComparison.isFlatBettiSection [MumfordTate.FrameMixed] [ContractibleSpace T]
    {P : W.Cover → Matrix n n ℂ} (h : F.RealizesComparison P) (c : C(T, W.Cover)) (j : n) :
    F.IsFlatBettiSection (fun t => (W.pointAt (c t)).toRingHom) (fun t => (P (c t)).col j) := by
  obtain ⟨z, hz⟩ := F.flat _ c j
  refine ⟨(W.coverPoint.comp c).continuous,
    Z.postS _ i (algebraMap ℚ ℂ).toAddMonoidHom z, fun t => ?_⟩
  erw [← postS_evB, hz]
  let x := Fiber.std Z (W.pointAt (c t)).toRingHom
  let r := F.atFiber (.id ℂ) x (c t) rfl
  change r.D ((P (c t)).col j) =
    x.π.pullB ℂ i (coverPoint_eq _ rfl) (Z.castB _ i ℚ ℂ (F.b (c t) j))
  rw [← h (c t) x]
  refine (r.expresses_period.eq j).symm.trans ?_
  simp only [r, SpreadFrame.atFiber, Frames.bc, Basis.map_apply, Along.IsCart.pullBEquiv_apply,
    castB_apply, Along.postS_pullB]

private lemma readsBettiCoordinates_iff [MumfordTate.FrameMixed] (I : F.InteriorFrame Y)
    (p : W.A →+* ℂ) (z : Z.HB (Sp.pt p) ℂ i) (v : n → ℂ) :
    ∑ l, v l • Y.periodN p i (I.e l) = pullB (Sp.pt p) ℂ i I.f z ↔
      F.ReadsBettiCoordinates p z v := by
  let x := Fiber.std Z p
  let y := Fiber.std Y p
  let s := RingHom.id ℂ
  let g := pullB (Sp.pt s) ℂ i (y.map x I.f)
  have hg : Function.Bijective g :=
    (IsBC.map_bijective_iff (Frames.PeriodBC.bc x.cell s i) (Frames.PeriodBC.bc y.cell s i)
      (b := g) (fun a => (period_pullD s i _ a).symm)).mpr (I.shows.computes s x y)
  let hpt : (Sp.map p).pt (Sp.pt s) = Sp.pt p := by
    rw [Sp.map_pt, Sp.toRingHom_pt]
    rfl
  have hd (l) : y.π.pullB ℂ i hpt (Y.periodN _ i (I.e l)) =
      g (x.cell.period s i (F.frame.d s x l)) := by
    rw [Along.pullB_periodN_complex]
    change y.cell.period _ i (y.evalN i (I.e l)) = _
    rw [← I.shows.eqn s x y l, period_pullD]
  rw [← (y.cart.bijective_pullB ℂ i hpt).injective.eq_iff,
      ← (y.comm x I.f).pullB ℂ i hpt]
  simp_rw [map_sum, map_smul, hd, ← map_smul g, ← map_sum g]
  exact hg.injective.eq_iff

public lemma eq_of_agree_at_point [MumfordTate.FrameMixed] (I : F.InteriorFrame Y)
    [PathConnectedSpace T]
    {p : T → W.A →+* ℂ} {v : T → n → ℂ} (hv : F.IsFlatBettiSection p v)
    (hp : Continuous (Sp.pt ∘ p))
    (b : T → n → ℂ) (t : T) (ht : b t = v t)
    (x : Y.probeB ⟨_, hp⟩ ℂ i)
    (hx : ∀ u, Y.evB ℂ i ⟨_, hp⟩ u rfl x =
      ∑ l, b u l • Y.periodN (p u) i (I.e l)) (u : T) :
    b u = v u := by
  obtain ⟨_, z, hz⟩ := hv
  let a : C(T, (Sp W.A).pt ℂ) := ⟨_, hp⟩
  let y : Y.probeB a ℂ i := pullS _ ℂ i I.f z
  have iff (w) : Y.evB ℂ i a w rfl x = Y.evB ℂ i a w rfl y ↔ b w = v w := by
    unfold y
    rw [hx, ← pullS_evB]
    refine (readsBettiCoordinates_iff I (p w) _ _).trans ⟨fun h => (hasUniqueBettiCoordinates F _ _).unique h (hz w), fun h => ?_⟩
    rw [h]
    exact hz w
  let q : Path.Homotopic.Quotient t u := .mk (PathConnectedSpace.somePath _ _)
  exact (iff u).mp ((I.stiff.tr_map_ev ℂ i a q x).symm.trans
    ((congrArg _ ((iff t).mpr ht)).trans (I.stiff.tr_map_ev ℂ i a q y)))

end OAI.NumberTheory.Transcendence.IteratedPeriods.MarkedSpread.SpreadFrame
