module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Fee

import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Hall
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Saturate
import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.VisibleFee

/-! Fixed-width cocones with prescribed rank limits. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT Pulse Filter
open scoped ENNReal

variable [Serre.Available.{0}] {I : Type} (g : Fog I)

open scoped Topology

private lemma delta_range {X H Y : g.world} (a : Mor X H) (p : Mor H Y) :
    deltaGap g a.range p.ker = fee g (a ≫ₐ p).range.obj := by
  unfold deltaGap Sb.defect
  rw [← Mor.range_seq]
  refine fee_iso g ((a ≫ₐ p.ker.proj).factor_epic.iso (a ≫ₐ p).factor_epic ?_)
  rw [← (a ≫ₐ p.ker.proj).range.incl_monic.ker_seq _,
    ← (a ≫ₐ p).range.incl_monic.ker_seq _, Mor.factor_incl, Mor.factor_incl,
    Mor.ker_seq, Mor.ker_seq, Sb.ker_proj]

private lemma delta_top {H Y : g.world} (p : Mor H Y) (hp : p.Epic) :
    deltaGap g ⊤ p.ker = fee g Y := by
  have hr : (aid H).range = ⊤ := by
    exact top_unique (fun x _ => ⟨x,Mor.aid_apply x⟩)
  rw [← hr, delta_range, Mor.aid_seq]
  exact fee_iso g (p.range.incl_monic.isIso
    (Mor.epic_iff_range.mpr (p.range.range_incl.trans hp.range))).iso

private lemma shots {n} [g.U.CI] (X : ℕ → g.world) (hx : ∀ i, Out g.τ n (X i))
    (f : ∀ i j, Mor (X i) (X j)) (self : ∀ i, f i i = aid _)
    : ∃ H, Out g.τ n H ∧
      ∃ (a : ∀ i, Mor (X i) H) (p : ∀ i, Mor H (X i)),
        (∀ i, (p i).Epic) ∧ (∀ i j, i ≤ j → a i ≫ₐ p j = f i j) := by
  obtain ⟨H,h,a,b,diag,zero⟩ := hall g X hx
  let p j := ∑ i ∈ Finset.range (j+1), b i ≫ₐ f i j
  have hp i j (h : i ≤ j) : a i ≫ₐ p j = f i j := by
    unfold p
    rw [Mor.seq_sum, Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr (Nat.lt_succ_of_le h))]
    · rw [← Mor.seq_assoc, diag, Mor.aid_seq]
    · intro k _ ne
      rw [← Mor.seq_assoc, zero _ _ ne.symm, Mor.zero_seq]
  refine ⟨H,h,a,p,?_,hp⟩
  intro i
  apply Mor.Epic.of_seq (f := a i)
  rw [hp i i le_rfl, self]
  exact fun x => ⟨x,Mor.aid_apply x⟩

lemma cocone [g.U.CI] {n} (X : ℕ → g.world) (hx : ∀ i, Out g.τ n (X i))
    (f : ∀ i j, Mor (X i) (X j)) (self : ∀ i, f i i = aid _)
    (comp : ∀ i j k, i ≤ j → j ≤ k → f i j ≫ₐ f j k = f i k)
    (V : Ultrafilter ℕ) (hv : (V : Filter ℕ) ≤ atTop) :
    ∃ (Y : g.world) (q : ∀ i, Mor (X i) Y),
      Out g.τ n Y ∧
      (∀ i j, i ≤ j → f i j ≫ₐ q j = q i) ∧
      Tendsto (fun j => fee g (X j)) V (𝓝 (fee g Y)) ∧
      ∀ i, Tendsto (fun j => fee g (f i j).range.obj) V (𝓝 (fee g (q i).range.obj)) := by
  obtain ⟨H,h,a,p,epi,ap⟩ := shots g X hx f self
  let e i j := f i j ≫ₐ a j - a i
  let T : Option (ℕ ⊕ ℕ × ℕ) → Sb H
    | none => ⊤
    | some (.inl i) => (a i).range
    | some (.inr (i,j)) => (e i j).range
  obtain ⟨S,hS⟩ := saturate h T V (fun j => (p j).ker)
  refine ⟨S.quot, fun i => a i ≫ₐ S.proj, h.quot S.proj_epic, ?_, ?_, ?_⟩
  · intro i j hij
    have he := (hS (some (.inr (i,j)))).1
    have hz : deltaGap g (e i j).range S = 0 := by
      apply tendsto_nhds_unique he
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hv (eventually_ge_atTop j)] with k hk
      change 0 = deltaGap g (e i j).range _
      symm
      rw [deltaGap, defect_zero_iff, Mor.range_le_ker_iff, Mor.sub_seq,
        Mor.seq_assoc, ap _ _ hk, comp _ _ _ hij hk, ap _ _ (hij.trans hk), sub_self]
    rw [deltaGap, defect_zero_iff] at hz
    rw [← Mor.seq_assoc, ← sub_eq_zero, ← Mor.sub_seq,
      ← Mor.range_le_ker_iff, Sb.ker_proj]
    exact hz
  · have hep := (hS none).1
    change Tendsto _ _ (𝓝 (deltaGap g ⊤ S)) at hep
    have e := delta_top g S.proj S.proj_epic
    rw [Sb.ker_proj] at e
    rw [e] at hep
    exact hep.congr fun j => delta_top g (p j) (epi j)
  · intro i
    have ha := (hS (some (.inl i))).1
    change Tendsto _ _ (𝓝 (deltaGap g (a i).range S)) at ha
    have e := delta_range g (a i) S.proj
    rw [Sb.ker_proj] at e
    rw [e] at ha
    apply ha.congr'
    filter_upwards [hv (eventually_ge_atTop i)] with j hij
    change deltaGap g (a i).range _ = _
    rw [delta_range, ap i j hij]

end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
