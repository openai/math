module

public import OAI.NumberTheory.Langlands.LatticeModifications.FlowsInto.Influx
public import OAI.NumberTheory.Langlands.LatticeModifications.Fanfare

/-!
## Fanfare via sewing and well-stock
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticGeometry.Langlands

open Wall FieldSetup Crochet

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {I : Type} [Fintype I] [DecidableEq I] {g : Rise l I}

lemma FieldSetup.Scope.crown_amounts (l : S.Scope p) [HaveLocale] :
    Setting.Trace.Amounts (l.trace I) (l.setting I).crownMass := by
  intro s hs f e
  refine (l.trace_amount I _ hs f (fun d => ?_)).symm
  let := (l.setting I).action
  let q := (l.setting I).plaques
  let x : (l.setting I).D := d
  have iff : q.diagram x ∈ q.extend s ↔ x ∈ s :=
    Set.ext_iff.mp (q.diagram_preimage_extend hs) x
  rw [e]
  change (q.extend s).indicator _ (q.diagram x) = s.indicator _ x
  by_cases h : x ∈ s
  · rw [Set.indicator_of_mem h, Set.indicator_of_mem (iff.mpr h)]
  · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem (iff.not.mpr h)]

private lemma tuned (D : Diadem g) : D.A.Tuned where
  field := ⟨l.field⟩
  note := by
    obtain ⟨q,e⟩ := l.field.value (x := (D.stamp.t : l.field.K))
      (by exact_mod_cast D.stamp.nonzero)
    refine ⟨q,?_⟩
    change -Real.log ‖(D.stamp.t : l.field.K)‖ = _
    rw [e]
    have hp : (0 : ℝ) < l.ground.p := by exact_mod_cast p.property.pos
    simp [pRad,Real.log_rpow hp]


private lemma walk {g : Rise l Unit} {D : Diadem g} (k : Crown D) (X : D.Rig) :
    Walkup X.farm where
  chart := X.nice.charted
  sp := (k.day X).chart
  arr := ((k.day X).airy.arr (k.day X).chart).1

theorem Census.fanfare [HaveLocale] [MintRaw l] {r : Reservoir} {c : Census}
    (flow : FlowsInto r c) (res : r.Resounding) (sew : c.Sewing) : c.Fanfare l where
  piano g := by
    obtain ⟨a,t⟩ := res (g.shape g.base)
    exact ⟨a,fun {D} {_} acc => t (tuned D) (flow.accept acc) l.crown_amounts⟩
  motet {_} {_} {k} acc {_} hX {_ _ _} deal ss :=
    exists_motet sew acc hX (walk k) deal ss

end OAI.NumberTheory.Langlands.LatticeModifications
