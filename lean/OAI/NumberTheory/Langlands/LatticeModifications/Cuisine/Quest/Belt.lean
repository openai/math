module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Sheath

/-!
# A soft raw record and effective naturality

Take the preliminary cash kernels for Rich slower drives. Each is contained
in the actual preliminary kernel by Sheath. Their supremum is thus contained
in it, but can still be used as a raw kernel: it enjoys the same colength upper
bound against additive income on every mask, since income is continuous as we
approach the speed through slower variants. We allow taking the supremum
over drives also satisfying any additional neighborhood predicate.

Apply with no additional predicate for the raw recipe, and with eligibility
at an additional packet for the sending property: the cash map along a tape
sends these soft kernels into actual effective kernels by single-drive
naturality, since the actual preliminary kernel contains slower preliminary
kernels. Hence it sends actual effective kernels too — by the record
criterion (resolving-family comparison can be tested on such a raw family).
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Filter _root_.Topology Mandate PIT LongBridge Supply

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type} {M : Machine I} {P : Site l y}

namespace Dyno

lemma effective_le {C : Ac} [Abel C] [Measured C] [LengthComplete C]
    {V : C} {A : Type*} [GeneralizedBooleanAlgebra A] {K D : A → Sb V} (le : K ≤ D) :
    effective K ≤ effective D := by
  intro m
  refine (le_effective_iff _ _).mpr fun i hi Ω X b h =>
    (le_effective_iff _ _).mp le_rfl i hi Ω X b
      { h with kill := fun z => (le z).trans (h.kill z) }

end Dyno

namespace GoodCab

variable [Serre.Available.{0}]

/-- Raw kernel (parameter C, e.g. trivial, will hold throughout
some neighborhood). -/
def soft (r : Cab M P) (c : CurtainFor r) [LengthComplete (till r.U r.lamp).C]
    (j : ℚ) (x : Qty) (a : Batch M.N)
    (C : (S.clock.Panel → ℝ) → Prop) (m : Worth.Mask S) : Sb (cash r a) :=
  ⨆ w, ⨆ (_ : Rich (r.drive w) c ∧ w ≤ P.s.w ∧ Snow (P.drive w) j x ∧ C w),
    pre (r.drive w) j x a m

variable {r : Cab M P} {c : CurtainFor r} {j : ℚ} {x : Qty} {a : Batch M.N} {k : ℝ}
variable [LengthComplete (till r.U r.lamp).C]

variable {C : (S.clock.Panel → ℝ) → Prop} (h : GoodCab r c)

set_option backward.isDefEq.respectTransparency.types false in
/-- Supremum elimination, assuming the packet is admitted. -/
lemma soft_le_iff (wx : Admitted r j x a k) {m} {H : Sb (cash r a)} :
    soft r c j x a C m ≤ H ↔
    ∀ w, Rich (r.drive w) c → w ≤ P.s.w → Admitted (r.drive w) j x a k →
      C w → pre (r.drive w) j x a m ≤ H := by
  simp only [soft, iSup_le_iff]
  exact ⟨fun e w R l p t => e w ⟨R,l,p.1,t⟩,
    fun e w g => e w g.1 g.2.1 ⟨g.2.2.1, wx.2⟩ g.2.2.2⟩

variable [ReceiptAPI] [Strike]
include h

lemma soft_le_eff (wx : Admitted r j x a k) :
    soft r c j x a C ≤ effective (pre r j x a) :=
  fun m => ((soft_le_iff wx).mpr (fun _ _ le _ _ => h.pre_le wx le m)).trans
    (le_effective (h.locals wx).maskBound.anti m)

lemma soft_bound (wx : Admitted r j x a k) (near : ∀ᶠ w in 𝓝 P.s.w, C w) :
    MaskBound (soft r c j x a C) (income r j x k) where
  anti := by
    intro m n le
    refine (soft_le_iff wx).mpr fun w R l p t => ?_
    exact ((ReceiptAPI.league R j).locals p).maskBound.anti le |>.trans
      ((soft_le_iff wx).mp le_rfl w R l p t)
  mass := (h.locals wx).maskBound.mass
  bound m := by
    have T : Tendsto (fun w => income (r.drive w) j x k m)
        (𝓝 P.s.w) (𝓝 (income r j x k m)) :=
      tendsto_const_nhds.mul (fee_cont h.1.sane.native.pos j x m)
    refine ge_of_tendsto_of_frequently T ?_
    exact (h.often.and_eventually ((h.admit wx).and near)).mono
      (fun w ⟨⟨R,l⟩,p,t⟩ =>
        ((len _).quot_anti ((soft_le_iff wx).mp le_rfl w R l p t)).trans
          (((ReceiptAPI.league R j).locals p).maskBound.bound m))

lemma sends {x' : Qty} {a' : Batch M.N} {k' : ℝ}
    (wx : Admitted r j x a k) (wx' : Admitted r j x' a' k') (f : Tape M a a') (m) :
    ((vault r).map (vault r) r.U f).push (effective (pre r j x a) m) ≤
      effective (pre r j x' a') m := by
  let D := fun z => ((vault r).map (vault r) r.U f).pull (effective (pre r j x' a') z)
  have d : Resolves D := by
    have e := resolves_effective (pre r j x' a')
    exact ⟨by simp only [D, e.bot, Mor.pull_top], fun _ _ => by simp only [D, e.sup, Mor.pull_inf]⟩
  refine Mor.push_le_iff.mpr
    ((h.locals wx).revenue.le_of_record
      (h.soft_le_eff wx) (h.soft_bound wx (h.admit wx')).bound d ?_ m)
  -- It suffices to send the soft raw piece.
  intro z
  refine (soft_le_iff wx).mpr fun w R l p p' => Mor.push_le_iff.mp ?_
  have t := ReceiptAPI.league R j
  have g := (Mor.push_mono _ (le_effective (t.locals p).maskBound.anti z)).trans
    (t.sends p p' f z)
  have e : pre (r.drive w) j x' a' ≤ pre r j x' a' := h.pre_le wx' l
  exact g.trans (Dyno.effective_le e z)

end GoodCab

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
