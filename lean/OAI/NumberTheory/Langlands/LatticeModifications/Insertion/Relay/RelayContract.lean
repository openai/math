module

public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Relay
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Contract
public import OAI.NumberTheory.Langlands.LatticeModifications.SplitFacts
import OAI.NumberTheory.Langlands.LocalStrict

/-!
# Relay makes a contract
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Insertion

open CategoryTheory.Langlands

open Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
    {I : Type*} {U : UFrame I}
    {r : Station I l y} {A : Badges}

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}
    {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
    [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
    [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
    [VelocityKit.{0}] (V : ∀ i, Vocalist R p (C i))
    (q : Gears)
    {v : Viewport U} {H : ℝ}

open Rates


lemma Relay.contract {P Q : Reserve} {T : Take} {m : I → Micro}
    {claim : (Σ i, r.poses A i) → ℝ → ℝ → Prop}
    (h : Relay r A (fun i => (V i).vox) v H T m claim) (sp : T.Splits A P Q) :
    Contract (r.capsule (fun i => (V i).vox) q P A)
      (r.capsule (fun i => (V i).vox) q Q A) v H claim where
  same := by
    filter_upwards [h.uniform] with i hm
    simp only [Station.capsule]
    rw [sp.unit q _ _ hm,sp.mass r.x hm,mul_assoc,mul_div_mul_left _ _ (by positivity)]
  ships δ d := by
    have hi : Tendsto (fun i => (m i).M⁻¹) U.f (nhds 0) := tendsto_inv_atTop_zero.comp h.fast
    have hc : Tendsto m U.f (comap Micro.M atTop) :=
      tendsto_comap_iff.mpr h.fast
    filter_upwards [h.uniform,h.handles δ d,hc.eventually T.few,
      hc.eventually Stock.target_close,hi.eventually (ge_mem_nhds d)] with i hm e few close le
    obtain ⟨W,u,lo,up,pos,cov,pay⟩ := e
    simp only [Station.capsule]
    rw [sp.unit q _ _ hm,mul_div_cancel_right₀ _ (by positivity)]
    let w := T.stock r.x (m i)
    refine ⟨W,w.target,w.toll u,lo,up,?_,⟨?_,?_⟩,?_⟩
    · exact le_trans (mul_le_mul_of_nonneg_right (sub_le_sub_left le _) w.bill_pos.le)
        (close w (few r.x))
    · unfold Stock.toll; positivity
    · rw [Stock.toll,mul_assoc,← mul_assoc δ,mul_comm (δ*_)]
      exact mul_le_mul w.target_le_bill cov (by positivity) w.bill_pos.le
    · exact ⟨_,_,_,(IsoA.hom_isIso _).strictMono,
        sp.solder (V i) r i hm,pay⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Insertion
