module

public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Fan
import OAI.NumberTheory.Langlands.LengthRanked

/-! A paired annual activation. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Socket

open scoped Ac
variable {b : Bench} (s : Socket b) {X Y Z R F : b.N}

lemma spark_le (m : Mor (X ⊗ₒ Y) Z) (g : Mor R (Y ⊗ₒ F))
    (i : b.rank R = 1) (o : b.rank F = 1)
    (H H' : s.Jar X) (K K' : s.Jar Z) :
    s.spark m g H K ≤ s.spark m g H' K' + gap H H' + gap K' K := by
  have e := (s.jet m g).gap_push (s.rcyl R H) (s.rcyl R H')
  rw [s.gap_rcyl,i,mul_one] at e
  unfold spark
  rw [add_comm _ (gap H H')]
  refine (gap_triangle _ (s.rcyl F K') _).trans
    (add_le_add ((gap_triangle ..).trans (add_le_add e le_rfl)) ?_)
  rw [s.gap_rcyl,o,mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Socket

lemma OAI.NumberTheory.Langlands.ArithmeticShtukas.Sparks.AtMost.raise {I : Type} {U : UFrame I} {u : I → ℝ} {x y}
    (h : AtMost U u x) (e : x ≤ y) : AtMost U u y :=
  fun _ t => h _ (e.trans_lt t)

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
open scoped Ac _root_.Topology
open LatticeModifications Coat Cloud PIT Filter

variable [Wires.ExtensionKit.{0,0}]


namespace Fleet
open Gyro
variable (q : Fleet) (w : Height) {h : Grade} {T E R : q.N}

theorem squall
    (c : Cell q.D.B (q.coeff h) T E R) (valid : c.Valid)
    (cover : Cover (q.D.socket w) (q.cameoD w h).hi c.trim 0)
    {g : q.Cannon h R (E ⊗ₒ R)}
    (p : q.DPass w c.nozzle g) {a}
    (k : q.Watt w g 0 a) :
    ∃ d : q.Kindling h, q.Squall w d a := by
  refine ⟨q.CD.reheat c.fuel,valid.good.send _,k.good,k.rain.raise (add_zero _).le,?_⟩
  intro u v e H K S T
  apply (k.sparks e S T).raise
  apply le_trans ((q.E.socket w).spark_le _ _ k.input k.output _ (q.priceD w u H) _
    (q.priceD w v K))
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact (Boat.d_spark (X := q.coeff u) (Y := q.coeff h) (Z := q.coeff v) (F := E ⊗ₒ R)
    (q.link_mul e) p ((q.cameoD w u).pull H) ((q.cameoD w v).pull K)).trans
      (q.CD.spark_reheat (q.D.socket w) c.fuel (cover.lands (c := c)) e H K).ge

end Fleet
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Yard
