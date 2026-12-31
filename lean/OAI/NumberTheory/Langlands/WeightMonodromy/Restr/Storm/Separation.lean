module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Product
public import OAI.NumberTheory.Langlands.WeightMonodromy.Listen
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm.Signatures
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Basic

/-!
# Separation test in a finite-stage precursor

Supplement to the Wild recovery review. Suppose two solar ramp readings A,B
agree (an alias), but do not dominate a third reading C. We show
that eventually even a single state can pass both A's and B's
literal tests while failing C's.

Use with A and B on the individual labels in a pair stack and C
on the joint, at low amplitude.
-/

noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
open Thick Packet EN Arrows MT Filter

section

variable {G : Geo finiteKit} {A : Lab finiteKit}
    {R : Type} [AddCommGroup R] {x y : State G A}

private def patch (Q : Echo G R) (f : A → R) (z : State G A) :=
  promote Q.display.e z (Q.display.map ∘ f)

private lemma both [Echo.API G] [FiniteAPI G] {f : A → R} {P Q : Echo G R}
    (hx : LowAll x 0 ∧ P.Reads x f) (hy : LowAll y 0 ∧ Q.Reads y f) :
    let z := patch Q f x
    (LowAll z 0 ∧ P.Reads z f ∧ Q.Reads z f) ∧ dist z x ≤ 2 * dist x y := by
  have imp := promote_improves Q.display.e x (Q.display.map ∘ f)
  have low := imp.low hx.1
  refine ⟨⟨low, (P.display_rep.reads_iff low).mpr ?_, (Q.display_rep.reads_iff low).mpr
    (promote_sees _ hx.1 _)⟩, (promote_move ..).trans
      ((miss_le _ x y _).trans ?_)⟩
  · have old : Sees P.display.e x (P.display.map ∘ f) :=
      (P.display_rep.reads_iff hx.1).mp hx.2
    exact imp.sees old
  · have ok : Sees Q.display.e y (Q.display.map ∘ f) :=
      (Q.display_rep.reads_iff hy.1).mp hy.2
    rw [ok.zero, add_zero]

end

private theorem escape
    {gs : ℕ → Geo finiteKit} {A : ℕ → Lab finiteKit} {R : Type} [AddCommGroup R]
    {Y : Type} [MetricSpace Y] [Zero Y]
    (L : XUL U.ultra temp.distFactor (fun j => State (gs j) (A j)) Y) (p : Y)
    (P Q T : ∀ j, Echo (gs j) R) (f : ∀ j, A j → R)
    (ok : ∀ᶠ j in U.f, Echo.API (gs j) ∧ FiniteAPI (gs j)) :
    let pass := fun (E : ∀ j, Echo (gs j) R) =>
      ∃ z, L.Rep z p ∧ ∀ᶠ j in U.f, LowAll (z j) 0 ∧ (E j).Reads (z j) (f j)
    pass P → pass Q → ¬pass T →
    ∀ᶠ j in U.f, ∃ z : State (gs j) (A j),
      LowAll z 0 ∧ (P j).Reads z (f j) ∧ (Q j).Reads z (f j) ∧ ¬(T j).Reads z (f j) := by
  rintro _ ⟨x, rx, hx⟩ ⟨y, ry, hy⟩ bad
  let z := fun j => patch (Q j) (f j) (x j)
  have hz : ∀ᶠ j in U.f, (LowAll (z j) 0 ∧ (P j).Reads (z j) (f j) ∧
      (Q j).Reads (z j) (f j)) ∧ dist (z j) (x j) ≤ 2 * dist (x j) (y j) := by
    filter_upwards [ok, hx, hy] with j h a b
    obtain ⟨_, _⟩ := h
    exact both a b
  have rz : L.Rep z p := by
    apply rx.rep_iff.mpr
    have h := (ry.rep_iff.mp rx).const_mul 2
    rw [mul_zero] at h
    refine squeeze_zero' (Eventually.of_forall fun _ => by positivity) ?_ h
    filter_upwards [hz] with j a
    rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left a.2 (by positivity)
  have miss : ∀ᶠ j in U.f, ¬(T j).Reads (z j) (f j) := by
    apply Ultrafilter.eventually_not.mpr
    intro h
    exact bad ⟨z, rz, hz.and h |>.mono fun _ a => ⟨a.1.1.1, a.2⟩⟩
  filter_upwards [hz, miss] with j a b
  exact ⟨z j, a.1.1, a.1.2.1, a.1.2.2, b⟩

/-- When two ramps alias but don't dominate a third, even the
finite-stage predicates witness separation.

First inputs: `Product.result` and `Echo.hasConsole`. -/
public theorem literal_separation
    (prod : Product.Result) (console : ∀ B : Bank, ∀ [B.OK], Echo.Console B)
    [EmAtlasTheorem] [AtlasTheorem] [Win.RoomAPI] {K P : GField}
    {r : Request K P} {S : Stock P} {L : Loom (weights P)}
    {m : S.Limit L} {ds : S.JetSeq} {layer : Layer r L}
    {v : FinPlace P} {I J K' : Band K.G} {w t D : ℝ}
    (hw : 0 < w) (ht : 0 < t) (jets : S.WithJets ds) (ag : layer.Agrees m ds)
    (hi : (r.phase v).cost (I.profile w) ≤ D)
    (hj : (r.phase v).cost (J.profile w) ≤ D)
    (hk : (r.phase v).cost (K'.profile w) ≤ D) :
    let read := fun (X : Band K.G) => (layer.press.prism D v).send
      ((layer.press.ink.cue D (X.profile w)).scale t)
    let b := tile K r.anchor D
    let ramp := fun (X : Band K.G) j =>
      (S.slots ds r.le v j).ramp X Set.univ (steps w j) (t * N j)
    read I = read J → ¬ read K' ≤ read I →
    ∀ᶠ j in U.f, ∃ z : State (S.loc v j) (b.seq j).lab,
      let f := literal K r.anchor D j
      LowAll z 0 ∧ (ramp I j).Reads z f ∧ (ramp J j).Reads z f ∧ ¬(ramp K' j).Reads z f := by
  intro read b ramp eq sep
  obtain ⟨-, order, -, x, hxi, -, hx⟩ := slot_solar ag hw ht hi
  obtain ⟨-, -, -, y, hyj, -, hy⟩ := slot_solar ag hw ht hj
  obtain ⟨-, -, -, z, hzk, -, hz⟩ := slot_solar ag hw ht hk
  have alias_eq : x = y := by
    have e := hx.trans (eq.trans hy.symm)
    exact le_antisymm ((order ..).mp e.le) ((order ..).mp e.ge)
  rw [← alias_eq] at hyj
  refine escape ((m.loc v).space (family.lens.base b.label.lab)) x.state
    (ramp I) (ramp J) (ramp K') _ ?_ hxi.1 hyj.1 ?_
  · filter_upwards [S.exh v] with j hj'
    obtain ⟨h, -, a, -⟩ := prod jets v j hj'
    exact ⟨a.1, (@console _ h).finite⟩
  · intro h
    have le := (order z x).mpr (hzk.2 h)
    exact sep (hz.ge.trans (le.trans hx.le))

end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Storm
