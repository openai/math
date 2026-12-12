module

public import OAI.NumberTheory.Transcendence.MumfordTate.Example.Witness
public import OAI.NumberTheory.Transcendence.Geo.Deligne.PeriodOps
import OAI.NumberTheory.Transcendence.MumfordTate.Example.Period
import OAI.NumberTheory.Transcendence.MixedTate.MT.Double
import OAI.NumberTheory.Transcendence.MixedTate.Nori.MarkMore

/-!
# Concrete period vectors via the connecting map
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open AlgebraicGeometry AlgebraicGeometry.SFT Betti Cell

variable {k ι : Type} [Field k]

lemma Cell.bijective_pullD_markIn [Geo.Comparison]
    (s : k →+* ℂ) (I : Type) [Finite I] (i : ℤ) :
    Function.Bijective (fun x (j : I) => pullD i (singleMap (markIn (Sp k) j)) x) := by
  have hg := IsBC.pi (fun _ : I => isBC_period (single (base (Sp k))) s i)
  let f j := singleMap (markIn (Sp k) (j : I))
  exact ((isBC_period _ s i).map_bijective_iff (g := hg.linearMap)
    (a := LinearMap.pi fun j => pullD i (f j))
    (b := LinearMap.pi fun j => pullB (Sp.pt s) ℂ i (f j)) hg
    (fun x => funext fun j => (period_pullD s i (f j) x).symm)).mp
    (bijective_pullB_markIn _ _ _ _)

namespace MumfordTate.Example

section
variable [Finite ι] (marks : ι → kˣ)

lemma cycle_dlogRel :
    PairFormCycle (i := 1) (includeMarks marks) ((Gm k).dlog (Gm.coord k)) 0 :=
  pairFormCycle_one _ (cycle_dlog ..)

lemma restrict_dlogRel :
    pullD 1 (inCone (singleMap (includeMarks marks))) (dlogRel marks) = Gm.dlogD k :=
  inCone_pairForm (cycle_dlogRel marks)

variable [Geo.Comparison] [DecidableEq ι] (s : k →+* ℂ)

include s in
lemma exists_boundary (i : ι) : ∃ x, Boundary marks i x := by
  obtain ⟨η,hη⟩ := (bijective_pullD_markIn s (Option ι) 0).surjective
    (fun j => unitD k (if some i = j then 1 else 0))
  exact ⟨_, η, (fun j => congrFun hη j), rfl⟩

lemma Indicator.value {i : ι} {η : (single (markObj (Sp k) (Option ι))).HD 0}
    (h : Indicator i η) (j) :
    value (Choice.label ι s j)
      (singleB (Sp.pt s) ℂ 0 _ ((single (markObj (Sp k) (Option ι))).period s 0 η)) =
      if some i = j then 1 else 0 := by
  let x : (base (Sp k)).pt (Sp.pt s) := basePt (Sp.pt s)
  rw [show Choice.label ι s j = (markIn (Sp k) j).an (Sp.pt s) x from rfl,
    ← value_pull, ← pullH_apply, ← singleB_pullB, ← period_pullD, h j, period_unitD,
    singleB_unitB, value_constClass]
  simp

variable {s marks}

lemma Boundary.eval_period {i : ι} {x} (h : Boundary marks i x) (L : Choice s marks) (j) :
    L.eval j ((cell marks).period s 1 x) = if some i = j then 1 else 0 := by
  obtain ⟨η,hη,rfl⟩ := h
  rw [Choice.eval_apply, period_δD, pairB_δB, δH_apply, relValue_δ, hη.value, hη.value]
  simp

end

open Groups

variable [Geo.Comparison] [Frames.PeriodBC]

/-- If dlog integrates correctly on the paths then we get the desired frames. -/
lemma Choice.exists_witness [Fintype ι] [DecidableEq ι]
    {s : k →+* ℂ} {marks : ι → kˣ} (L : Choice s marks)
    (h : ∀ j, L.eval j ((cell marks).period s 1 (dlogRel marks)) = row L.logs j) :
    ∃ r : (cell marks).Frames s 1 (Option ι),
      L.Witness r ∧ glDual r.period = (system L.logs).P := by
  choose x hx using exists_boundary marks s
  let d (i : Option ι) := i.elim (dlogRel marks) x
  have e (i j) : L.eval j ((cell marks).period s 1 (d i)) = (system L.logs).P i j := by
    cases i with
    | none => exact h j
    | some i => exact (hx i).eval_period L j
  obtain ⟨r,hb,hd,hp⟩ := L.frames_of_period d e
  exact ⟨r, {
    beta y j := by rw [hb, L.basis_repr]
    cycle := cycle_dlogRel _
    dlog := hd none
    restrict := by rw [hd]; exact restrict_dlogRel _
    boundary i := by rw [hd]; exact hx i
    eval_period i j := by rw [hd]; exact e i j
  }, hp⟩

end MumfordTate.Example

end OAI.NumberTheory.Transcendence
