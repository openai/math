module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Ribbon.Rollback.CarryDown
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Mul

/-! Rollback multiplication. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Code Torsion
open scoped Ac Space

set_option autoImplicit false
variable {L : Type} [AddCommGroup L]
variable [Phases]

variable {C : Ac.{0}} [Abel C] [Tensor C] {X Y : C}

namespace Ribbon

def Product (a : Ribbon X) (b : Ribbon Y) (c : Ribbon (X ⊗ₒ Y)) :=
  ∀ d u e v, (a.tape d u).multiplies (b.tape e v) (c.tape (d+e) (u+v))

def Constants (a : Ribbon X) := (a.tape 0 0).has (fun _ => aid X)

variable {a : Ribbon X} {b : Ribbon Y} {c : Ribbon (X ⊗ₒ Y)}

omit [Phases] in
lemma Product.left (h : a.Product b c) (hb : b.Constants) (d u) :
    (a.tape d u).Carry (c.tape d u) (tRight Y) (aid _) := by
  unfold Tape.Carry
  simp only [Mor.seq_aid]
  exact (by simpa only [add_zero] using (h d u 0 0).has (a.tape d u).has_val hb :
    (c.tape d u).has (fun s => (a.tape d u).val s ▷ₐ Y))

omit [Phases] in
lemma Product.right (h : a.Product b c) (ha : a.Constants) (d u) :
    (b.tape d u).Carry (c.tape d u) (tLeft X) (aid _) := by
  unfold Tape.Carry
  simp only [Mor.seq_aid]
  exact (by simpa only [zero_add] using (h 0 0 d u).has ha (b.tape d u).has_val :
    (c.tape d u).has (fun s => X ◁ₐ (b.tape d u).val s))

variable [Space C] {n : ℤ}

omit [Tensor C] in
lemma Rollback.deck {r} (ha : a.Rollback r n) (d u s) {l} (hl : Period l) :
    (r.tape d u).val (s+l) = multiplier d u l s • (r.tape d u).val s := by
  apply Mor.ext; intro x
  rw [Space.smul_apply]
  exact (ha.mp ((r.tape d u).read_mem x)).2 _ hl

lemma Product.down [SpaceTensor C] [PhaseLaws] (h : a.Product b c)
    {r s t} (ha : a.Rollback r n) (hb : b.Rollback s n) (hc : c.Rollback t n) :
    r.Product s t := by
  intro d u e v x
  refine hc.mpr ⟨?_,fun z l hl => ?_⟩
  · rw [mul_add,mul_add]
    exact (h _ _ _ _).has
      (f:=fun z => (r.tape d u).val (n*z)) (fun y => (ha.mp ((r.tape d u).read_mem y)).1)
      (g:=fun z => (s.tape e v).val (n*z)) (fun y => (hb.mp ((s.tape e v).read_mem y)).1) x
  · dsimp only
    rw [ha.deck _ _ _ hl,hb.deck _ _ _ hl,smul_tMap,tMap_smul,Space.smul_apply,
      Space.smul_apply,multiplier_mul,mul_smul]

end Ribbon

omit [Tensor C] in
lemma Aerial.constants [Space C] [Measured C] [LengthComplete C]
    [Division] [TorsionData] [UnaryLaws] [PhaseLaws]
    {R : L → Ribbon X} (h : Aerial R) : (R 0).Constants := by
  intro x
  have he : phase 0 ∈ code 0 0 := (code_zero period_zero).symm ▸
    Submodule.subset_span (Set.mem_singleton _)
  simpa using h.scalar he x

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
