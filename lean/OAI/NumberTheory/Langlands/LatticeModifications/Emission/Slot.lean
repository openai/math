module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloudYears.Slit
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Screen

/-!
# Mullion slot
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Supply PIT Stamen
open scoped Ac

lemma Notch.mullion {ι : Type} {V : Studio ι} {L : Lab ι} {c : Seal.Mode}
    {a i Y} (h : Notch V L c a i Y)
    {picker : V.seed.Obj → Prop} (hi : picker i) {slits : Set (Scalar V.heart.C)} (ha : a ∈ slits) :
    Y ∈ V.mullion L c V.heart (.id _) picker slits := by
  obtain ⟨sill,r,map⟩ := h
  refine ⟨i, r, hi, sill, fun p hp D hd => ?_⟩
  have v := map p hp D hd
  exact ⟨v.1, Or.inr ⟨a,ha,v.2⟩⟩

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {A : I → Cloud} [∀ i, QLinear (A i).C] [Wires.ExtensionKit.{0,0}]
    [∀ i, (A i).Central]
    [Serre.Available.{0}]
    (x : CloudYears K S A) {w v : {x : ℝ // 0 < x}} (U : UFrame I)

lemma CloudYears.sifted [NotchLaw] (h : w ≤ v) {b n F m}
    (d : (x.pair w v).Both U b n F m) {H : Qty} {s : ℚ}
    {i : (x.keys U F m).Obj} (hi : (x.years v).picks U F m H s i)
    {slits : Set (Scalar ((x.years v).pane U).C)}
    (ha : slit U A w v ∈ slits) :
    ((x.pair w v).widen U .direct F m).obj (((x.years w).plate U .direct F m).gen.obj i)
      ∈ (x.years v).sifted U F m slits H s :=
  (x.notch U h d _ _).mullion hi ha

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
