module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.FrameAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spec.Placement
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ClearSplitAPI
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Splitting the relative frame

Wrapper for the arithmetic `ClearSplitAPI`. Includes comparisons between
the two wire systems on neutrals (in spec, neutral spectators are simply
used as bundles).
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open ArithmeticIntersections Arith ED
open scoped Ac

variable {R : Arith}

section Neutrals

variable [R.NeutralTensor]


lemma n_cyl (X Y : R.N) :
    R.wires.rankCyl Y (X := X) =
      (Spec.wires R).rankCyl (R.nIncl Y) (X := R.nIncl X) := by
  refine RankHom.ext (fun p ↦ ?_) rfl
  let f := (R.genT.mul (R.nIncl X) (R.nIncl Y)).hom
  let q := (tRight (R.genT (R.nIncl Y))).sub (X := R.genT (R.nIncl X)) p
  change (f ≫ₐ R.genT.map (aid _)).push q = f.push q
  rw [AF.map_aid, Mor.seq_aid]

private lemma lcyl_exp (C : Ac) [Tensor C] (S : WireSys C) (X Y : C) :
    S.rankLCyl X (Y := Y) =
      (S.rankIso (tBraid Y X)).comp (S.rankCyl X) := by
  refine RankHom.ext (fun _ ↦ rfl) ?_
  simp

lemma n_lcyl (X Y : R.N) :
    R.wires.rankLCyl X (Y := Y) =
      (Spec.wires R).rankLCyl (R.nIncl X) (Y := R.nIncl Y) := by
  rw [lcyl_exp, lcyl_exp, n_cyl]
  rfl

lemma n_cyl12 (X Y Z : R.N) :
    R.wires.rankCyl12 Z (X := X) (Y := Y) =
      (Spec.wires R).rankCyl12 (R.nIncl Z) (X := R.nIncl X) (Y := R.nIncl Y) := by
  unfold WireSys.rankCyl12
  rw [n_cyl]
  rfl

lemma n_cyl13 (X Y Z : R.N) :
    R.wires.rankCyl13 Y (X := X) (Z := Z) =
      (Spec.wires R).rankCyl13 (R.nIncl Y) (X := R.nIncl X) (Z := R.nIncl Z) := by
  unfold WireSys.rankCyl13
  rw [n_cyl12]
  rfl

variable {G : Type} [Group G] [MeasurableSpace G] [MeasurableMul₂ G] {X : R.N}

lemma n_triangle {Y Z : R.N} (p : R.wires.Label (X ⊗ₒ Y) G)
    (q : R.wires.Label (Y ⊗ₒ Z) G) (r : R.wires.Label (X ⊗ₒ Z) G) :
    R.wires.Triangle X Y Z p q r ↔
    (Spec.wires R).Triangle (R.nIncl X) (R.nIncl Y) (R.nIncl Z) p q r := by
  unfold WireSys.Triangle Meter.cyl12 Meter.cyl13 Meter.lcyl
  rw [n_cyl12, n_cyl13, n_lcyl]

lemma n_cocycle (r : R.wires.Label (X ⊗ₒ X) G) :
    R.wires.IsCocycle X r ↔ (Spec.wires R).IsCocycle (R.nIncl X) r :=
  ⟨fun h ↦ ⟨h.pos, (n_triangle ..).mp h.triangle⟩,
   fun h ↦ ⟨h.pos, (n_triangle ..).mpr h.triangle⟩⟩

lemma n_splits [MeasurableInv G] (r : R.wires.Label (X ⊗ₒ X) G) (u : R.wires.Label X G) :
    R.wires.Splits X r u ↔ (Spec.wires R).Splits (R.nIncl X) r u := by
  unfold WireSys.Splits Meter.edge Meter.cross Meter.cyl Meter.lcyl
  rw [n_cyl, n_lcyl]

end Neutrals

lemma clear_all {P : R.B} {Y : Type} [MeasurableSpace Y] {m : Label P Y}
    (h : Clear m) (s : Set Y) : Bundle.Clear P (m.cell s) := by
  by_cases hs : MeasurableSet s
  · exact h _ hs
  · rw [m.cell_not_meas hs, ← m.cell_empty]
    exact h _ MeasurableSet.empty

variable [ClearSplitAPI]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {P : R.B} {r : Label (P ⊗ₒ P) G}

lemma Edge.splits [R.NeutralTensor] (hr : Edge r) (hd : R.DescentScope) :
    ∃ u : Label P G, Clear u ∧ r = u.edge := by
  let X : R.N := ⟨P, hr.neutral⟩
  let p : R.wires.Label (X ⊗ₒ X) G := r
  have hx : R.wires.IsCocycle X p := (n_cocycle ..).mpr hr.cocycle
  have hc (s) : R.wireDeg (p.cell s) = 0 := clear_all hr.clear s
  obtain ⟨u, hu, hu'⟩ := ClearSplitAPI.splits hd hx hc
  exact ⟨u, fun s _ ↦ hu' s, (n_splits ..).mp hu⟩

variable [Division] [FrameAPI] [StandardBorelSpace G]

lemma Edge.splitsLater [R.Full] (hr : Edge r) {S : Arith} [S.Full]
    (m : Arith.Map R S) (hm : m.Strong) (hd : S.DescentScope) : SplitsLater r := by
  let i := IsoA.refl (m.bundleAF P)
  exact ⟨S, inferInstance, m, hm, _, i, (FrameAPI.post_edge hr m hm i).splits hd⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
