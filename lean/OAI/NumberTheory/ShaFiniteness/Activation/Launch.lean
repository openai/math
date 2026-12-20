module

public import OAI.NumberTheory.ShaFiniteness.Gauge.Vane

public import OAI.NumberTheory.ShaFiniteness.Activation.Inertia
public import OAI.NumberTheory.ShaFiniteness.Activation.Transfer
public import OAI.NumberTheory.ShaFiniteness.Activation.Interest
public import OAI.NumberTheory.ShaFiniteness.Direct.WarpAPI

@[expose] public section
noncomputable section
set_option synthInstance.maxSize 4096

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.HeckeWeil.AR Stage Obj OAI.NumberTheory.RankCircuits EC Param Function Filter Activation MeasureTheory


namespace Activation

variable {E : Geo} {u : Param} {D : ActData E u}
variable {M : Type} {q : ℚ}
variable {W : WC D.script.wt} [W.Sound]
variable (P : Plate D.script W (actSlot q))

private lemma rr (D : Script) (q r) : (actSlot q).ram D r = 6 * diffLog D.K r := by
  rw [OAI.NumberTheory.RankCircuits.Square.Stamp.ram, actSlot_t, actSlot_a,
    mul_right_comm, mul_div_cancel_right₀ _ (scale_pos q).ne']

def rows (D : Script) := Finset.range (Module.finrank ℚ D.K + 1)

/-- The canonical lattice shrunk per the extra rows. -/
structure Harness (g : Gauge D.script) (L : P.Bases) : Prop where
  ok : g.OK
  fin : ∀ᶠ v in cofinite, L v = P.base v
  le (v) : L v ≤ P.base v
  ram (v) : (P.enf v).down ((actSlot q).ram D.script v.1) ≤ L v
  extra (v) : ∀ i ∈ rows D.script, (P.hot v (g.extra i)).Sends (L v) (P.base v)

variable [FlagTheory.{1}]

/-- Comparison hypotheses at nonexceptional ramified places.
The indicated `X` witnesses path-invariance up to a small error. -/
def Bridge (S : Switch D.arena M) (g : Gauge D.script) (B : D.script.Bop)
    (Ω : F P.obj.Cut) : Prop :=
  ∀ (v : FinPlace D.K), D.arena.Hot v.1 →
    ∃ X : D.script.Bop, X.Rat ∧ X.IntegralAt v.2 ∧ Bijective (P.act X) ∧
      (¬S.Involved v.2 → X = B) ∧
      gap (unwarp (P.act B) Ω) (unwarp (P.act X) Ω) ≤ fringe u q ∧
      ∃ C : ℕ → D.script.Bop, (∀ i, (C i).Local v.2 ∧ (C i).BlockConst v.2) ∧
        (∑ i ∈ rows D.script, C i * g.G i) * X = g.G 0

variable {S : Switch D.arena M} {g : Gauge D.script} {B : D.script.Bop}
variable {L : P.Bases} {Ω : F P.obj.Cut}

open Classical in
private lemma local_tally
    (full : P.Full) (vol : P.obj.vol ≤ scale q)
    (hl : Harness P g L)
    (br : Bridge P S g B Ω)
    {x y : F P.obj.Cut}
    (hx : Simple x) (hy : Simple y)
    (ox : x = warp (P.act (g.G 0)) (unwarp (P.act B) Ω))
    (oy : y = warp (P.act (g.G 0)) Ω)
    (v : FinPlace D.K) :
    (∫ t in Set.Ioc (-3*C0) (2*C0),
      (P.gainAt v (P.base v) (cut x t) - P.gainAt v (L v) (cut y t))) ≤ interest q S v := by
  let δ := (actSlot q).ram D.script v.1
  have hr : δ = 6 * diffLog D.K v.1 := rr _ _ _
  have nn : 0 ≤ δ := hr.symm ▸ (mul_nonneg (by norm_num) (diffLog_nonneg ..))
  let I := Set.Ioc (-3*C0) (2*C0)
  have hint : Integrable (fun t =>
      P.gainAt v (P.base v) (cut x t) - P.gainAt v (L v) (cut y t)) (volume.restrict I) :=
    (hx.integrableOn (P.gainAt v _)).sub (hy.integrableOn (P.gainAt v _))
  by_cases hot : D.arena.Hot v.1
  · obtain ⟨X,a,b,bx,off,close,C,c,id⟩ := br v hot
    let z := unwarp (P.act X) Ω
    let r := warp (P.act (g.G 0)) z

    have k t : (P.act X).map (cut z t) ≤ cut Ω t := by
      rw [cut_unwarp bx, Hom.map_comap_of_surjective bx.2]
    calc
      _ ≤ ∫ t in I, δ * gap (cut x t) (cut r t) := by
        refine integral_mono hint
          (((integrable_gap_cut x r).const_mul δ).restrict) (fun t => ?_)
        rw [oy, cut_warp (hl.ok.bijective _), cut_warp (hl.ok.bijective _)]
        exact P.gainAt_inertia v full nn (hl.ram _) (hl.le _) hl.ok _ (hl.extra _)
          a b (k t) _ c id
      _ ≤ δ * gap x r := by
        rw [integral_const_mul, ← integral_gap_cut]
        exact mul_le_mul_of_nonneg_left (setIntegral_le_integral (integrable_gap_cut ..)
          (.of_forall fun _ => gap_nonneg ..)) nn
      _ ≤ interest q S v := by
        rw [interest_hot _ _ hot, ← hr, ox, gap_warp]
        refine mul_le_mul_of_nonneg_left ?_ nn
        split
        · exact close
        · rename_i h
          rw [← off h, gap_self]
  · calc
      _ ≤ ∫ _ : ℝ in I, δ * scale q := by
        refine integral_mono hint (integrable_const _) (fun t => ?_)
        refine (sub_le_self _ ?_).trans
          ((P.gainAt_can_le v full nn _).trans
            (mul_le_mul_of_nonneg_left ((cut x t).len_le_vol.trans vol) nn))
        exact Tower.Sub.idx_nonneg _ ((hl.le _).trans (P.le_enf v))

      _ = interest q S v := by
        have vI : volume.real I = 5*C0 := by
          rw [Real.volume_real_Ioc]; norm_num [C0]
        rw [setIntegral_const, vI, smul_eq_mul, hr]
        by_cases h : v.1 ∈ D.arena.exc
        · rw [interest_exc _ _ h]; ring
        · have unram : Unram D.K v.1 := by_contra fun e => hot ⟨h,e⟩
          rw [interest_unram _ _ unram, unram.diffLog_eq]; ring

/-- Canonical tally transfer through the gauge and the actual switch. -/
theorem launch
    (full : P.Full) (vol : P.obj.vol ≤ scale q)
    (hl : Harness P g L)
    (br : Bridge P S g B Ω)
    (b : Bijective (P.act B)) (rb : B.Rat)
    (bc : Commute B (g.G 0))
    {w : ℝ} (low : (P.sep w).Fee (P.sep w) (P.act B) (scale q * u.X ^ 39))
    (tin : SimpleOn (P.can w).stock (warp (P.act (g.G 0)) Ω)) :
    tally (P.can w).balance
        (warp (P.act (g.G 0)) (unwarp (P.act B) Ω)) (-3*C0) (2*C0) ≤
      tally ((P.can w).receipt L hl.fin)
        (warp (P.act (g.G 0)) Ω) (-3*C0) (2*C0) + scale q * u.X ^ 40 := by
  obtain ⟨I,hI⟩ := D.script.patch_adequate (P.enf_fin.and hl.fin)
  have e := unwarp_warp_commute (P.act_commute rb (hl.ok.Ggood 0).rat bc) Ω
  rw [← e]
  have hx := tin.simple.unwarp (P.act B)
  refine (WC.Bundle.tally_transfer (A := P.can w)
    (L := L) (l := hl.fin) low b.2 _ hI hx tin
    (fun t => (cut_unwarp b _ t).symm)
    (by money) (interest q S)
    (fun v _ => local_tally P full vol hl br hx tin.simple e rfl v)).trans ?_
  rw [add_assoc]
  exact add_le_add le_rfl
    ((add_le_add le_rfl (interest_sum q S I)).trans (by money))

end Activation
end OAI.NumberTheory.ShaFiniteness
