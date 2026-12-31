module

public import OAI.NumberTheory.Langlands.LatticeModifications.Worth.Swivel
public import OAI.NumberTheory.Langlands.LatticeModifications.Matched
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Voltage
public import OAI.NumberTheory.Langlands.LatticeModifications.Airspace.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Trade

/-!
# Matching the joint lamp

`Swivel.weight` is the sum of both sides' tolls per slot.
It is a **negative** signed width (span). Thus, after summer
and negated sign restoration, we recover the width contribution
for the *total* jumps. The lamp's vertical part is zero because
the slots are ordinary.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Wall FieldSetup FieldSetup.Scope

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {s : Spire l}

private lemma named {J : Type} [Fintype J] [DecidableEq J] {P : Viewlet l y J}
    {v} {q} (h : P.Shows v q) (i j) :
    h.sees.named i j = ⟨i, ((q i).arr (P.side i)).panelEquiv.symm j⟩ := by
  have e : q = fun t => v.quake (P.slot t) := funext fun t => (h t).symm
  subst q
  rfl

lemma Schedule.add_tolls {Leg : Type} {c : ClockData Leg} (d : Schedule c)
    (x P A k) :
    d.tolls x P A k true + d.tolls x P A k false =
    -c.signed (c.span (c.bleed (d.dab x P (A.atSlot k)))) := by
  unfold tolls
  rw [add_comm, ← neg_add, ← map_add, ← map_add]
  rfl

namespace Worth.Swivel
variable {r : Station I l y} {A : Badges} {a : Airspace s} (h : Swivel r A a) (P : Reserve)

def weight (k : a.shape.duo.Panel) : ℝ :=
  (r.s0.tolls r.x P A (h.view.slot k.1) true + r.s0.tolls r.x P A (h.view.slot k.1) false)
    ((s.q.arr false).panelEquiv k.2)

lemma matched :
    h.watch.view.Matched r.v0 r.s0 r.x P A a.scene.duo (h.weight P) 0 where
  curve g i j := by
    have e : g.named i j = ⟨i, (s.q.arr false).panelEquiv.symm j⟩ :=
      named (h.shows_spire h.stays) i j
    rw [e]
    change (_ + _ : _ → ℝ) ((s.q.arr false).panelEquiv
      ((s.q.arr false).panelEquiv.symm j)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  shift _ z e _ := by
    symm
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    rw [Quake.vchg_of_ordinary _ _ (h.ordinary _ (h.views.mem i))]
    simp

include h in
lemma split_dab :
    r.s0.dab r.x P A = r.s0.dab r.x P (A.atSlot s.x) + r.s0.dab r.x P (A.atSlot s.y) := by
  unfold Schedule.dab
  have hd : Disjoint (A.atSlot s.x) (A.atSlot s.y) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ => h.valid.sane.diff
      (((Badges.mem_atSlot.mp h₁).2.symm).trans (Badges.mem_atSlot.mp h₂).2)
  have hu : A.atSlot s.x ∪ A.atSlot s.y = A := by
    ext b
    rw [Finset.mem_union, Badges.mem_atSlot, Badges.mem_atSlot, ← and_or_left]
    refine and_iff_left_of_imp fun hb => ?_
    have : b.slot ∈ A.slots := Finset.mem_image_of_mem _ hb
    simpa [h.slots, Spire.slots] using this
  rw [← Finset.sum_union hd, hu]

lemma sumWave :
    Duo.sumWave (h.weight P) =
      -a.shape.signed (a.rows (S.clock.bleed (r.s0.dab r.x P A))) := by
  rw [h.split_dab, map_add, map_add, map_add, neg_add]
  funext j
  rw [Duo.sumWave, weight, Schedule.add_tolls, weight, Schedule.add_tolls]
  rcases j with ⟨⟨⟩,j|j⟩ <;> rfl

lemma restore :
    -a.shape.signed (Duo.sumWave (h.weight P)) =
      a.rows (S.clock.bleed (r.s0.dab r.x P A)) := by
  rw [h.sumWave, map_neg, Shape.signed_signed, neg_neg]

end Worth.Swivel
end OAI.NumberTheory.Langlands.LatticeModifications
