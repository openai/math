module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Fare
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Tooth
public import OAI.NumberTheory.Langlands.LatticeModifications.Bridge
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Glaze
import OAI.NumberTheory.Langlands.Plumb
import OAI.NumberTheory.Langlands.Harness
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Normal

/-! # The cost of a clock move through all depths -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Coil Fr Digit

variable {p : Nat.Primes} {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

local notation "P" => (Fintype.card S.clock.Panel : ℝ)
variable (d e : S.Dial) (u : ℝ)

@[expose] public section
def bill (g : ℝ → ℝ) (b : Option S.clock.Aux) : ℝ :=
  (∑ t : S.Tooth b, d.mult t * |g (d.time t) - g (e.time t)|) +
  3 * P * (|g (Cursor.base d) - g (Cursor.base e)| +
    ∑ j, |g (d.color j) - g (e.color j)|)
end

private def atTime (p : Nat.Primes) (u x : ℝ) : ℝ := after p x u

lemma census_le (x y : ℝ) (h : x ≤ y) (p : Nat.Primes) (j) :
    Totals p (fun u => |atTime p (u+j) y - atTime p (u+j) x|) |y-x| := by
  rw [abs_of_nonneg (sub_nonneg.mpr h),
    show y-x = (y-j+logP p) - (x-j+logP p) by ring]
  refine ((totals_after_add ..).sub (totals_after_add ..)).congr fun u _ =>
    (abs_of_nonneg (sub_nonneg.mpr (Int.cast_le.mpr (after_mono p h)))).symm

lemma totals (p : Nat.Primes) (b j) :
    Totals p (fun u => bill d e (atTime p (u+j)) b) (bill d e id b) := by
  have h x y : Totals p (fun u => |atTime p (u+j) x - atTime p (u+j) y|) |x-y| := by
    rcases le_total y x with le|le
    · exact census_le y x le p j
    · simp_rw [abs_sub_comm (atTime _ _ x), abs_sub_comm x]
      exact census_le _ _ le p j
  exact (Totals.sum (fun _ => (h _ _).mul _)).add
    (((h _ _).add (Totals.sum (fun _ => h _ _))).mul _)

lemma single_move (ι : Type) [Fintype ι] [DecidableEq ι] (t : StringTag p) (x y) :
    Coach ι (single t.z x u) (single t.z y u) |atTime p u x - atTime p u y| := by
  have h (n) : Coach ι (load t.z n) (load t.z (n+1)) 1 := by
    simpa [load_add_one (normal_tag _)] using
      (Coach.refl (a := load t.z n)).mul (Coach.one_unit ι ((Shellac.tag t).twist n))
  unfold single
  rw [div_eq_mul_inv,div_eq_mul_inv, ← add_zero |_-_|]
  refine Coach.mul ?_ .refl
  rw [← one_mul |_-_|]
  exact Fare.walk _ h _ _


namespace Scope.Plate

variable {l : S.Scope p} {a : S.QuakeShape} {s : Bool}
  {X : l.Plate a s} (hx : X.Realized)

include hx in
lemma amplitude_move (b) (h : d.power = e.power) :
    Coach (S.Idx b) (amplitude d X.z b u) (amplitude e X.z b u)
      (∑ t : S.Tooth b, d.mult t * |atTime p u (d.time t) - atTime p u (e.time t)|) := by
  obtain ⟨_,_,g⟩ := hx
  rw [amplitude_eq,amplitude_eq]
  refine Coach.prod (fun i => ?_) _
  rw [show e.mult i = d.mult i from by rw [Dial.mult,Dial.mult,h],g.z]
  exact (single_move ..).pow _

variable (p)
def hits : ℝ :=
  |atTime p u (Cursor.base d)-atTime p u (Cursor.base e)| +
    ∑ j, |atTime p u (d.color j) - atTime p u (e.color j)|

lemma le_hits :
    |atTime p u (Cursor.base d)-atTime p u (Cursor.base e)| ≤ hits p d e u :=
  le_add_of_nonneg_right (by positivity)

lemma hits_pos : 0 ≤ hits p d e u := by unfold hits; positivity

set_option backward.isDefEq.respectTransparency.types false in
lemma quiet (h : hits p d e u < 1) :
    (∀ A, Cursor.main A p d u = Cursor.main A p e u) ∧
    (∀ i, Cursor.aux p d i u = Cursor.aux p e i u) := by
  have eq x y (le : |atTime p u x - atTime p u y| ≤ hits p d e u) :
      after p x u = after p y u := by
    unfold atTime at le
    have : |after p x u - after p y u| < 1 := by exact_mod_cast le.trans_lt h
    rw [abs_lt] at this
    omega
  have hj j : after p (d.color j) u = after p (e.color j) u := by
    apply eq
    unfold hits
    apply le_add_of_nonneg_of_le (abs_nonneg _)
    exact Finset.single_le_sum (f := fun j => |atTime p u (d.color j) - atTime p u (e.color j)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  constructor
  · intro A
    have std i : after p (d.std A.step i) u = after p (e.std A.step i) u := by
      unfold Dial.std; split <;> exact hj _
    have dual i : after p (d.dual A.step i) u = after p (e.dual A.step i) u := by
      unfold Dial.dual; split <;> exact hj _
    simp only [Cursor.main,eq _ _ (le_hits ..),std,dual]
  · simp [Cursor.aux,Dial.a₁,Dial.a₂,hj]


variable {p}
include hx
lemma aux_near (i c) : Fare 1 (X.auxAt i c) P := by
  rw [auxAt]; split
  · have h : Fare 1 (MGL.contragredient (X.aux i)) P :=
      ⟨_,_,hx.resin,fun r => by simpa using (hx.aux_resin i r).dual,le_rfl⟩
    simpa using h.turn c.1
  · exact (Fare.refl _).mono (by positivity)

lemma aux_move (i) :
    Fare (X.auxAt i (Cursor.aux p d i u)) (X.auxAt i (Cursor.aux p e i u))
      (3 * P * hits p d e u) := by
  rcases lt_or_ge (hits p d e u) 1 with h|h
  · rw [(quiet _ _ _ _ h).2]
    exact (Fare.refl _).mono (mul_nonneg (by positivity) (hits_pos ..))
  · refine ((aux_near hx i _).symm.trans (aux_near hx i _)).mono ?_
    nlinarith [show 0 ≤ P by positivity]

variable [HaveBridge]

lemma main_near (c) : Fare (X.mainAt (c.1,0,0)) (X.mainAt c) P := by
  refine Fare.turn ⟨_,_,hx.resin,fun r => ?_,le_rfl⟩ _
  exact duo_combine (l.integral_Bf _) (hx.resin.whole _)
    (hx.vertex_resin _ _) (hx.vertex_resin _ _)

lemma main_walk (k) :
    Fare (X.mainAt (k,0,0)) (X.mainAt (k+1,0,0)) P := by
  have h : Fare (X.mainAt (k,0,0)) (X.mainAt (k+1, Fin.last _, Fin.last _)) 0 := by
    dsimp only [mainAt]
    rw [twist_add, l.bridge.twist_combine 1,zpow_one]
    exact Fare.turn (Fare.of_mate fun r => mate_combine r |>.mpr ⟨hx.start r,hx.start r⟩) _

  simpa only [zero_add] using h.trans (main_near hx _).symm

local notation "cur" b:arg => Cursor.main (QuakeShape.arr a s) p b u

lemma main_move :
    Fare (X.mainAt (cur d)) (X.mainAt (cur e))
      (3 * P * hits p d e u) := by
  rcases lt_or_ge (hits p d e u) 1 with h|h
  · rw [(quiet _ _ _ _ h).1]
    exact (Fare.refl _).mono (mul_nonneg (by positivity) (hits_pos ..))
  have hw := Fare.walk (fun k => X.mainAt (k,0,0)) (main_walk hx) (cur d).1 (cur e).1
  refine ((main_near hx _).symm.trans (hw.trans (main_near hx _))).mono ?_
  have le : |((cur d).1 : ℝ) - (cur e).1| ≤ hits p d e u := le_hits ..
  nlinarith [show 0 ≤ P by positivity]

lemma ride (b) (h : d.power = e.power) :
    Fare ((X.traj d b).M u) ((X.traj e b).M u) (bill d e (atTime p u) b) := by
  cases b with
  | some i =>
    exact (amplitude_move d e u hx (some i) h).ride (aux_move d e u hx i)
  | none =>
    change Fare (X.mainM d u) (X.mainM e u) _
    rw [mainM,mainM,mul_assoc,mul_assoc]
    exact ((amplitude_move d e u hx none h).ride (main_move d e u hx)).left _


public lemma fare (b j) (h : d.power = e.power) :
    ∃ c, Totals p c (bill d e id b) ∧
      ∀ u, Fare ((X.path d b j).M u) ((X.path e b j).M u) (c u) :=
  ⟨_,totals d e p b j,fun _ => ride _ _ _ hx _ h⟩

end Scope.Plate
end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

