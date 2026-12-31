module

public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fillet
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.Clarity.Lucid

/-!
# Cube estimates including extras
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open CategoryTheory.Langlands
open Seed Filter _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type u} {U : UFrame I} [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
variable {K : LabelKit} {R : RateAtlas K}
  {D : ∀ i, Vox R p (C i)}
  {f : Fleet R p} {r : Station I l y} {d : Drum S I} {A : Badges}
variable {δ : ℝ} (T : Settings U f r A δ)
local notation "Q" => f.gears S.chassis

omit [GenericKit] in
private lemma court {i n} (x : r.poses A i) (hx : x.Tier n) :
    r.Court A n i {x with offset := fun _ => 1} := by
  refine ⟨fun k => (hx k).bound,fun b hb => ?_⟩
  simp only [map_one,inv_one,one_smul]
  exact (hx _).label

variable [VelocityKit.{0}] [BT.AptAPI.{0}]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  (rig : f.Rigorous) (hc : f.Clarity l)
  (hr : r.Valid U A) (hD : ∀ i, f.has (D i))
  (P : Reserve)

local notation "cap" => d.capsule r D Q P A

include rig hc hr hD

public theorem Settings.gilt
    (t : d.Tape A) (ht : d.Good r U t) (n : ℕ) {a : ℝ} (ha : a < 1 - δ) :
    ∀ᶠ i in U.f, ∀ x : r.poses A i, x.Tier n →
      Fills (fun g : T.grid i => (cap t).cut i {x with offset := g.1})
        (a * r.cashbox Q A (cap t) i) ∧
      ∃ z, r.Sheen A Q (cap t) i x δ z := by
  choose v hv eq using fun i => rig.member (hD i)
  let E := fun j => (v j).vox
  have eq' : E = D := funext eq
  subst D
  let c := d.capsule r E Q P A
  let B := r.cashbox (C := C) Q A
  induction t generalizing a with
  | nil =>
    filter_upwards [T.panel_cost P rig hD n] with i hi x hx
    obtain ⟨fib,sheen⟩ := hi x hx
    refine ⟨fun H hH => ?_,sheen⟩
    exact le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ha.le
      (cashbox_pos ..).le) hH.le) (fib H hH)
  | cons k t ih =>
    have vd := ht (by simp)
    obtain ⟨b,hab,hb⟩ := exists_between ha
    have hm : BigMicro U (d.micro r) :=
      hr.flight.big _ (Badges.mem_atSlot.mp vd.fast.1).1
    filter_upwards [ih (fun _ => vd) hb,
      ((Drum.mills hm).mul_const b).eventually
        (le_mem_nhds (show a < 1*b by simpa using hab)),
      hc.note hD hr vd n k] with i hi cheap clear x hx
    obtain ⟨fib,z,hz⟩ := hi x hx
    let m := d.micro r i
    let w := d.pin r (E i) i (x.pair ⟨_,k.2⟩) k
    have wp := (hv i).toValid
    have hw : rk w = m.leafTail 0 := wp.rkFor.rk_leaf _ _ _ (clear _ (court x hx)).1
    have small : rk w ≤ m.tail := hw.le.trans (by simpa using m.leafTail_le 0)
    have big : a * m.tail ≤ rk w * b := by
      rwa [hw, ← le_div_iff₀ m.tail_pos, mul_div_right_comm]
    have e : B (c (k :: t)) i = m.tail * B (c t) i :=
      mul_assoc m.tail ((c t).mass i) _

    have h0 : 0 ≤ B (c t) i := (cashbox_pos ..).le
    constructor
    · intro H hH
      have le : a * B (c (k :: t)) i ≤ rk w * (b * B (c t) i) := by
        rw [e,← mul_assoc, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right big h0
      exact (mul_le_mul_of_nonneg_right le hH.le).trans (wp.mul_fills w fib H hH)
    · refine ⟨(E i).weave.mul w z,?_,?_⟩
      · refine (wp.rkFor.weave.mul w z).le.trans ?_
        change _ ≤ (1+δ) * B (c (k :: t)) i
        rw [e,mul_left_comm (1+δ)]
        exact mul_le_mul small hz.cost (rk_nonneg _) (by positivity)
      · intro g hg
        refine (wp.mul_notch w ((c t).cut i {x with offset := g}) z).trans ?_
        change _ ≤ δ * (m.tail * (c t).mass i)
        rw [mul_left_comm δ]
        exact mul_le_mul small (hz.for_offset g hg) (gap_nonneg ..) (by positivity)

end OAI.NumberTheory.Langlands.LatticeModifications.Station
