module

public import OAI.NumberTheory.Langlands.LatticeModifications.Messages
public import OAI.NumberTheory.Langlands.LatticeModifications.Faster
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.ThermalAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Ripe

/-!
# Ripe messages: universal laws
-/

@[expose] public section

noncomputable section

open Real Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open Compression EN

/-- Message hardware bit budget. -/
class RipeAPI : Prop where
  ripe_msg {Leg : Type} {c : ClockData Leg} (h : Chassis c) (t : Tuner) :
    ∀ᶠ m in comap Micro.M atTop, ∀ l r, Ripe m (h.msg t m l r)
  msg_size {Leg : Type} {c : ClockData Leg} (h : Chassis c) (t : Tuner) :
    ∀ᶠ m in comap Micro.M atTop, ∀ l r j, ‖((h.msg t m l r).m j).1‖ ≤ exp (m.lg ^ 10)

lemma BigMicro.ripe_msg [RipeAPI] {I : Type*} {U : UFrame I} {m : I → Micro}
    (hm : BigMicro U m)
    {Leg : Type} {c : ClockData Leg} (h : Chassis c) (t : Tuner) :
    ∀ᶠ i in U.f, ∀ l r, Ripe (m i) (h.msg t (m i) l r) :=
  (show Tendsto m U.f (comap Micro.M atTop) from tendsto_comap_iff.mpr hm).eventually
    (RipeAPI.ripe_msg h t)

namespace Compression
variable {ι : Type} [Fintype ι] {M : Lab finiteKit}
variable {m : Micro} {K : ℝ} {z : Msg ι Unit M}

lemma RipeAt.step (hz : RipeAt m K z) {s} (hs : z.smooth = some s) (j : ℤ) :
    RipeAt m K (z.step s j) where
  valid := hz.valid.step ..
  dim_pos := hz.dim_pos
  dim_le := hz.dim_le
  logs := hz.logs
  smooth h := hz.smooth h
  k_ok := hz.k_ok
  separation := hz.separation
  peels := by
    intro Z _ _ g hg
    obtain ⟨P,Q,_,e,r,h⟩ := hz.peels g hg
    let a : Z := Classical.ofNonempty
    let off (b : M) := s.offset z.σ j b
    refine ⟨P,Q,inferInstance,e,(fun q => ((r q).1 + off (e (a,q)).1, ())), ?_⟩
    refine ⟨h.bit, (fun _ _ => Subsingleton.elim ..), ?_, h.pad⟩
    refine le_trans (le_of_eq ?_) h.err
    refine Finset.expect_congr rfl ?_
    rintro ⟨z',q⟩ _
    have eq : off (e (z',q)).1 = off (e (a,q)).1 := by
      unfold off; funext i
      rw [Smooth.offset, Smooth.offset, Smooth.sign, Smooth.sign, h.bit s hs z' a q]
    change ‖scaled z.σ
      ((z.m (e (z',q)).1).1 + off (e (z',q)).1 - ((g z').1 + ((r q).1 + off (e (a,q)).1)))‖ = _
    rw [eq, ← add_assoc, add_sub_add_right_eq_sub]
  size := hz.size

lemma RipeAt.disp [ThermalAPI] {H w} (hz : RipeAt m K z) (hw : Good H w)
    (h : thermalC + 2 ≤ m.lg) : z.disp H w ∈ Set.Icc (m.lg ^ 4) (m.lg ^ 11) := by
  have c := one_le_thermalC
  have u : correction H w z ≤ 0 :=
    Finset.sum_nonpos fun _ _ => hw.thermal.nonpos _
  have l : -(m.lg ^ 2) ≤ correction H w z := by
    calc
      -(m.lg ^ 2) ≤ (Nat.card ι : ℝ) * (-thermalC) := by
        rw [sq, mul_neg, neg_le_neg_iff]
        exact mul_le_mul hz.dim_le (by linarith) (by linarith) m.lg_pos.le
      _ ≤ _ := by
        simpa only [Nat.card_eq_fintype_card, correction, Finset.sum_const, Finset.card_univ,
          nsmul_eq_mul] using
          Finset.sum_le_sum (s := Finset.univ) (fun i _ => hw.thermal.lower (z.scale i))
  unfold Msg.disp
  obtain ⟨a,b⟩ := hz.weight
  refine ⟨?_, by linarith⟩
  have h1 : m.lg ^ 4 * 2 ≤ m.lg ^ 4 * m.lg :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h2 : m.lg ^ 2 ≤ m.lg ^ 4 := pow_le_pow_right₀ m.lg_gt.le (by decide)
  linarith

end Compression
end OAI.NumberTheory.Langlands.LatticeModifications
