module

public import OAI.NumberTheory.Langlands.SingleGate
public import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Port.WingCore
import OAI.NumberTheory.Langlands.LatticeModifications.Seed.Fill

/-! # Single slot poses to seed-pair arrays -/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands

open scoped Ac
namespace Seed
variable [GenericKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {A B : FB C} {I : Type*}

public lemma gross_gap (s : Finset I) (x : I → Sb (gen C A)) (W h : ℝ) :
    gap (s.sup fun i => genTail W h (x i)) (s.sup fun i => genTail W 0 (x i)) =
      rk (s.sup fun i => genTail W h (x i)) := by
  simp [genTail_nonpos _ (le_refl (0:ℝ)),gap]

open Rates in
public lemma gross_unit (s : Finset I) (x : I → Sb (gen C A)) (f : IsoA A B)
    {W h} (le : h ≤ W) :
    rk (s.sup fun i => genTail W h (((gen C).iso f).sub (x i))) =
      rk (s.sup fun i => genTail h h (x i)) := by
  change rk (s.sup fun i => genTail W h (((gen C).map f.hom).push (x i))) = _
  simp_rw [genTail_push f.hom_isIso.strictMono,← genTail_up le_rfl le, ← push_fin_sup,Sb.rk_eq]
  rw [(len C).sb_push_monic (show ((win W).map f.hom).Monic from ((win W).iso f).hom_monic),
    (len C).sb_push_monic (monic_up _ _)]

end Seed

namespace Station
open Seed

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type*}
  (r : Station I l y) (Q : Gears) (P : Reserve) (b : Badge) (i : I)

local notation "M" => (r.micro i b)
local notation "s" => (r.s i)
local notation "bq" => (TrimBits.quota (P.bits b) M (Schedule.score s b))
local notation "L" => (Q.seedDensity S.clock (Schedule.color s b.col) (r.x b) M)

public lemma quota_single : r.quota P {b} i = bq := by
  rw [Station.quota,Fintype.prod_eq_single (⟨b,Finset.mem_singleton_self b⟩) _]
  exact fun _ n => (n (Subsingleton.elim ..)).elim

public lemma unit_single :
    P.unit {b} Q s r.x (r.micro i) * (s).sigma {b} = bq * L := by
  let t : Port r {b} := {
    i := i
    z := ⟨b.slot, by simp [Badges.slots]⟩
    only := by simp [Badges.slots]
    lead := ⟨b,Finset.mem_singleton_self b⟩
    fastest := fun _ h n => (n (Finset.mem_singleton.mp h)).elim
  }
  have empty : IsEmpty t.Rest := ⟨fun a => a.property (Subsingleton.elim ..)⟩
  have w : t.wind Q = 1 := Fintype.prod_empty _
  exact (t.unit_sigma Q P).trans (by rw [w,mul_one,quota_single])


variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] [VelocityKit.{0}]
  (v : Vocalist R p C)

open scoped Classical in
public lemma ink_of_gross (lots : Finset (r.poses {b} i)) {k z W h : ℝ} (le : h ≤ W)
    (budget : lots.card * r.quota P {b} i ≤
      k * (P.unit {b} Q s r.x (r.micro i) * (s).sigma {b}))
    (price : z * (P.unit {b} Q s r.x (r.micro i) * (s).sigma {b}) ≤
      rk (lots.sup fun x => genTail W h (r.cut v.vox P {b} i x))) :
    r.InkInput v.vox Q P b i (lots.image (r.focal b i)) 0 h k z := by
  rw [quota_single,unit_single,mul_comm bq,← mul_assoc] at budget
  have bound := le_of_mul_le_mul_right budget (TrimBits.quota_pos ..)
  refine ⟨(Nat.cast_le.mpr Finset.card_image_le).trans bound,?_⟩
  rw [gross_gap,Finset.sup_image]
  simp_rw [r.cut_single] at price
  rw [unit_single,gross_unit _ _ _ le] at price
  exact price

end Station
end OAI.NumberTheory.Langlands.LatticeModifications
