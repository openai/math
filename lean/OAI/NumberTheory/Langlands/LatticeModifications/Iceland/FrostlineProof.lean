module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iceland.Frostline
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Iceland.External

/-!
# Viewing direction qualifications via any invited coefficients

After upgrading the law to all horizontal coefficients by HC, restrict
again. The new coefficients really see any resulting port rank as
admissible by the horizontal approximation property of Rote.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iceland

open Pair Illum Calibration Law
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false
set_option autoImplicit false

variable [Calc] [PortCriterion]
variable {M : Ac.{0}} [Tensor M] [Abel M] [Measured M] [TensorMeasured M]

section

variable {f : Starlight} {r : TFun M f.H}

omit [Calc] in
private lemma test (g : Greeting r) {x y} {n} {s : Fmt f.H (Fin n) → ℝ}
    (h : AdmissiblePort f.H x y s) :
    AdmissiblePort M x y (fun q ↦ s (q.map r)) := by
  let p (u : ℝ × ℝ × (Fmt f.H (Fin n) → ℝ)) :=
    (u.1, u.2.1, fun q : Fmt M (Fin n) ↦ u.2.2 (q.map r))
  change p (x, y, s) ∈ _
  have cp : Continuous p := by unfold p; fun_prop
  refine closure_minimal ?_ (isClosed_closure.preimage cp) h
  rintro _ ⟨q, rfl⟩
  have a := PortCriterion.admissible (rote_external g.rote f.scale) q
  rw [observe_mass, observe_mass] at a
  exact a

variable {N : Ac.{0}} [Tensor N] [Abel N] [Measured N] [TensorMeasured N]
    {C : TriCat.{0}} {D : Ac.{0}} [Tensor D] {i : TFun f.H D}
    {S : ActionA C.ac D} {j : TFun N f.H}

private lemma cold_probe (hc : j.HC) (g : Greeting r) {w}
    (p : Probe (S.restrict (j.seq i)) w) :
    Probe (S.restrict (r.seq i)) w := by
  obtain ⟨L, hL⟩ := p.exists_witness
  have hs := hL.compatible.realizable.respectsSplit
  have h₀ : Compatible ((S.restrict i).restrict j) L :=
    ⟨hL.compatible.realizable, hL.compatible.balanced⟩
  have h := hc h₀
  refine ⟨p.bounded, internal (S.restrict (r.seq i)) L.rk, ⟨?_, ?_, ?_⟩⟩
  · refine PortCriterion.of_endo _ _ hs ?_
    intro X n u
    have a := PortCriterion.admissible h.realizable (n := n) ⟨X, X, u⟩
    simp only [TLaw.mass, hs.rk_internal] at a
    exact test g a
  · simpa only [Cohomological, TLaw.mass, hs.rk_internal] using hL.cohom
  · simpa only [TLaw.mass, hs.rk_internal] using hL.mass

private lemma cold {P} (hc : j.HC) (g : Greeting r) :
    dir (S.restrict (j.seq i)) P ≤ dir (S.restrict (r.seq i)) P :=
  Submodule.span_mono (by
    rintro _ ⟨_, p, br, e⟩
    exact ⟨_, cold_probe hc g p, br, e⟩)

end

public theorem first_frost [Serre.Available.{0}] [DG.Db.Law] : Frostline where
  bora b hc g := { b with
    greeting := g
    lengths := inferInstance
    admits := fun x _ k _ hz a ↦
      let h := b.admits x k hz a
      ⟨cold hc g h.1, cold hc g h.2⟩ }

end OAI.NumberTheory.Langlands.LatticeModifications.Iceland
