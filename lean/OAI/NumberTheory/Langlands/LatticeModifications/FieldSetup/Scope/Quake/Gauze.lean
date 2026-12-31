module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Ahead
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Glaze
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Detect
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge

import OAI.NumberTheory.Langlands.LatticeModifications.TrajResidue

/-!
# Agreement of period and padding through tests

For sites at the same label whose terminal vertices agree to a positive
depth, use iterated glaze. Loupe shell cover gives such agreement if the
depths are clear.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Fr Real

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {q : l.Quake} {s : Bool}

namespace Quake.Site

variable {x y : q.Site s} {r : ℝ}

lemma common_of_close
    (h : Coset.Close (Tags.depth p (Grain p) r)
      (x.string.lat (Fin.last _)) (y.string.lat (Fin.last _)))
    (hr : 0 < r) (he : x.label = y.label) : x.Common y := by
  refine ⟨he,?_⟩
  rw [plate_degree,plate_degree]
  exact h.redDegree hr

lemma glaze [HaveBridge]
    (h : Coset.Close (Tags.depth p (Grain p) r)
      (x.string.lat (Fin.last _)) (y.string.lat (Fin.last _)))
    (hr : 0 < r) (he : x.label = y.label)
    {n} (hn : 0 < n) {d : S.Dial} {b j t}
    (ht : t * exp (j - d.zeroHour b) ≤ (p : ℝ)^n * r) :
    (x.path d b j).Λ = (y.path d b j).Λ ∧
      Padded t (x.plate.glaze d b j n) (x.path d b j).M (y.path d b j).M := by
  have c := common_of_close h hr he
  refine ⟨c.period d b j, Plate.padded_glaze x.realized y.realized
    (fun e => ?_) c.base rfl hr.le ?_ hn _ _ ht⟩
  · constructor
    · rw [SubAt,inv_one,one_mul]
      exact l.bridge.int e
    · rw [SubAt,mul_one]
      exact l.bridge.intInv e
  · unfold Plate.lat plate
    rw [(q.presents_plate ..).vertex,(q.presents_plate ..).vertex]
    exact h

end Quake.Site

namespace Quake

/-- Shell coverage to a uniform clearance gap. -/
lemma Ahead.gauze (ha : q.Ahead)
    {w} {X : q.Loupe w} {c} (hc : q.Toll c)
    {gap} (hg : 0 < gap) {z} (hz : q.shape.Clear w p ((p : ℝ)*c + gap) z)
    {y} (hy : y ∈ X.shell z) (s) :
    Tags.String.Box (Tags.depth p (Grain p)) (fun _ => gap)
      (X.center.string s) (y.string s) := by
  apply ha.coarse hc (hz.mono_margin (le_add_of_nonneg_right hg.le)) hy s hg
  intro i
  have hp : 1 ≤ (p : ℝ) := (Nat.one_lt_cast.mpr p.property.one_lt).le
  linarith [hz.pos i, le_mul_of_one_le_left hc.1 hp]

end Quake
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
