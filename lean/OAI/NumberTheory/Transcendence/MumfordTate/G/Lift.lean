module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.Comparing
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.SysBase
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent
import OAI.NumberTheory.Transcendence.Groups.RSys.GenericFull
import OAI.NumberTheory.Transcendence.Groups.RSys.FullRestrict

/-! # Lifting archimedean systems -/

namespace OAI.NumberTheory.Transcendence

open Matrix Groups MumfordTate Deep

variable {K : IntermediateField ℚ ℂ} {n m : Type}
  [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]

namespace Groups.RSys

public lemma Subquotient.descend {I : Type*} {X : RSys K I n} {Y : RSys K I m}
    (hx : X.Subquotient Y) (hk : K ≤ qbar) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), L ≤ K ∧
      (X.restrict L id).Subquotient (Y.restrict L id) := by
  have : Algebra.IsAlgebraic ℚ K := (le_algebraicClosure_iff ..).mp hk
  obtain ⟨u, Z, i, p, hi, hj, hp, hs⟩ := hx
  let x := (Z.dR Y i, Z.dR X p)
  have hd : DefinedOver K {x} :=
    definedOver_singleton_iff.mpr (isRationalPoint_prod_iff.mpr ⟨hi.rat_dR, hp.rat_dR⟩)
  obtain ⟨E, _, he⟩ := zClosed_singleton.definedOver_finite ℚ hd
  let L := E.map K.val
  have hl : L ≤ K := fun _ ⟨y, _, e⟩ => e ▸ y.prop
  have : FiniteDimensional ℚ L :=
    .of_surjective _ (E.equivMap K.val).toLinearEquiv.surjective
  have hxl : IsRationalPoint L x := by
    intro σ hσ
    exact definedOver_singleton_iff.mp he σ (fun y => hσ ⟨_, ⟨y, y.prop, rfl⟩⟩)
  obtain ⟨hi', hp'⟩ := isRationalPoint_prod_iff.mp hxl
  exact ⟨L, NumberField.of_module_finite ℚ _, hl, u, Z.restrict L id, i, p,
    ⟨hi.rat, hi', hi.comm⟩, hj, ⟨hp.rat, hp', hp.comm⟩, hs⟩

end Groups.RSys

public section

namespace MumfordTate

variable {geo : GeoPred}

lemma Liftable.descend {X : RSys K HT n} (hx : Liftable geo K X) (hk : K ≤ qbar) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), L ≤ K ∧
      Liftable geo L (X.restrict L id) := by
  obtain ⟨m, Y, hy, hs⟩ := hx
  obtain ⟨L, hnf, hl, hs⟩ := hs.descend hk
  exact ⟨L, hnf, hl, m, Y, hy, hs⟩

lemma Liftable.lift [NumberField K] {X : RSys K HT n} (hx : Liftable geo K X)
    (hc : GeoClosed geo) (h : ComparisonAll geo) :
    ∃ Y : Sys K n, geo K Y ∧ Y.restrict K RI.hod = X := by
  obtain ⟨m, Z, hz, hs⟩ := hx
  have hz' := hc.base hz (L := K) bot_le
  obtain ⟨Y, he, hy⟩ := ((h _ hz').generic.fullOn RI.hod).lift_subquotient hs
  exact ⟨Y, (hc.tens K).subquotient hz' hy, he⟩

lemma ArchGeometric.descend {X : RSys K HT n} (hx : ArchGeometric K X) (hk : K ≤ qbar) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), L ≤ K ∧
      ArchGeometric L (X.restrict L id) := by
  rw [← weaken_arch bot_le] at hx
  obtain ⟨m, Y, hy, hs⟩ := hx
  obtain ⟨L, hnf, hl, hs⟩ := hs.descend hk
  refine ⟨L, hnf, hl, ?_⟩
  rw [← weaken_arch bot_le]
  exact ⟨m, Y, hy, hs⟩

variable (pp : PP) [pp.Comparing]

lemma ArchGeometric.lift [NumberField K] {X : RSys K HT n}
    (hx : ArchGeometric K X) :
    ∃ Y : Sys K n, Geometric pp K Y ∧ Y.restrict K RI.hod = X :=
  (hx.liftable pp).lift (geoClosed_geometric pp) pp.comparison

lemma ArchGeometric.finite_lift {X : RSys K HT n} (hx : ArchGeometric K X)
    (hk : K ≤ qbar) :
    ∃ (L : IntermediateField ℚ ℂ) (_ : NumberField L), L ≤ K ∧
      ∃ Y : Sys L n, Geometric pp L Y ∧ Y.restrict K RI.hod = X := by
  obtain ⟨L, hnf, hl, hx⟩ := hx.descend hk
  obtain ⟨Y, hy, he⟩ := hx.lift pp
  exact ⟨L, hnf, hl, Y, hy, congrArg (·.restrict K id) he⟩

lemma HGeometric.lift {X : HSys n} (hx : HGeometric X) :
    ∃ (K : IntermediateField ℚ ℂ) (_ : NumberField K) (Y : Sys K n),
      Geometric pp K Y ∧ Y.restrict qbar RI.hod = X := by
  obtain ⟨K, hnf, -, he⟩ := ArchGeometric.finite_lift pp hx le_rfl
  exact ⟨K, hnf, he⟩

variable {pp} [NumberField K]

lemma Geometric.ext {X Y : Sys K n} (hx : Geometric pp K X) (hy : Geometric pp K Y)
    (he : X.P = Y.P) : X = Y := by
  apply ((pp.comparison (X.sum Y) (.sum hx hy)).generic.fullOn Empty.elim).restrict_inj
  exact RSys.ext he (Subsingleton.elim _ _)

end MumfordTate
end
end OAI.NumberTheory.Transcendence
