module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Land
public import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Fuel
public import OAI.NumberTheory.Langlands.Search.LowerResults.LowerApi
import OAI.NumberTheory.Langlands.WeightMonodromy.Dawn.Yard.West
import OAI.NumberTheory.Langlands.Search.LiftPair
import OAI.NumberTheory.Langlands.Place.Weight

/-!
# Putting together one-axis compression
-/

set_option autoImplicit false
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
open Restr Restr.Packet Fold Search Beacon Filter

section

variable {L S : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice S] [Ranked S] [CutOK S]
  {Λ : ℝ} {D : Degree L} {E : Degree S}
  {H : Score L → Score S} (h : BasicCompartment Λ D E H)

include h

omit [CutOK L] [CutOK S] in
lemma budget : IsBudget (fun u => -E u) where
  bot := by simp
  nonneg u := by simpa using h.target.1 u
  submod u v := by
    have e (a b : S) : -(E a + E b) = -E a + -E b :=
      EReal.neg_add (.inr (E.ne_top b)) (.inl (E.ne_top a))
    rw [← e, ← e, add_comm]
    exact EReal.neg_le_neg_iff.mpr (E.supermod u v)

lemma free : Cheap H (fun u => -E u) 0 0 := by
  intro t
  rw [h.zero, Score.zero_def, Score.ge_constant]
  split <;> simp [h.target.2]

omit [CutOK L] [CutOK S] in
lemma tribe (n) : ExtendsLift Λ H (T 0 n ^ 3) := by
  rw [T_eq,N_eq, ← pow_mul, ← pow_mul]
  exact h.tuple _

end

variable [OrbitLaw] [LowerResults] [UpperResults] [Prism.FluidAPI]
  [BT.AptAPI.{0}] [Win.RoomAPI] [AR.UltraQuotAPI]

lemma burn (price : Pricing) (sound : Sound)
    {K P : GField} {r : Request K P} (y : Yard r) {c : ℝ}
    (hp : y.s.Price c) (hc : 1 ≤ c)
    {Ω : Type} {l : Panel.Law Ω}
    {f : PosReal → Stage y.s.rooms (y.s.tile y.W) Ω} (hf : ∀ Λ, (f Λ).Valid Λ.val l) :
    ∃ A : Source y.s Ω y.W, A.Good l ∧ Nonempty (Trail f l A.toCartridge) := by
  let H w := (f (size w)).H
  let h w u := -(f (size w)).degree u
  have b w := (hf (size w)).basic
  have ready : y.b.Ready H h y.W :=
    ⟨y.geometry, y.pos, fun w => (b w).toIsGLift, fun w => budget (b w), fun w => free (b w),
     (price y hp hc).mono (fun w hw => hw (b w)), .of_forall fun w => sound y hp hc (hf _)⟩
  obtain ⟨x,hx⟩ := y.launch ready (fun w => tribe (b w) _)
  have o := UpperResults.search _ _ _ _ hx.input
  obtain ⟨k,m,t⟩ := o.cast_net (fun _ _ => rfl) hx.finite (fun _ => id) b
  obtain ⟨D,valid,recog,trail⟩ := land hf (fun v => v.toPlace.weight_pos) size t
  refine ⟨⟨D⟩, ⟨valid,y.law,y.pos,?_⟩, trail⟩
  intro ℓ w hℓ hw h g z
  have hv : Valid ℓ (w / y.V) := by
    refine ⟨hℓ.1,hℓ.2,div_pos hw y.vpos,(div_le_one y.vpos).mpr ?_⟩
    unfold Yard.V
    rw [le_div_iff₀ y.L_pos]
    exact y.law.star_L.symm ▸ h
  simpa only [atom,Yard.b,Yard.cell,div_mul_cancel₀ _ y.vpos.ne'] using
    recog _ (hx.award hv g z)

public theorem fire (price : Pricing) (sound : Sound) : DawnAPI where
  fire law hp hc hw _ hf := burn price sound ⟨_,law,_,hw⟩ hp hc hf

end OAI.NumberTheory.Langlands.WeightMonodromy.Dawn
