module

public import OAI.NumberTheory.Langlands.CouplingAttainment
public import OAI.NumberTheory.Langlands.Transverse.Balance
public import OAI.NumberTheory.Langlands.RankedUltralimitTensor
import OAI.NumberTheory.Langlands.ULPlan.TensorSub
import OAI.NumberTheory.Langlands.ULPlan.Eventually
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.UFrame.Diagonal
import OAI.NumberTheory.Langlands.TransverseWeight
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Step battery properties

In a ranked ultraproduct over a countably incomplete ultrafilter:
* diagonalize to pack together any sequence of batteries;
* approximate projection theorem yields exact transverse projections,
  hence matching and splitting up to batteries.
-/

public section
namespace OAI.NumberTheory.Langlands

open scoped Ac Topology
open Filter

namespace UFrame

open CategoryTheory.Langlands

variable {I : Type} (U : UFrame I) [U.CI] (C : I → Ac.{0})
  [∀ i, Abel (C i)] [∀ i, Measured (C i)] [∀ i, Tensor (C i)] [∀ i, TensorMeasured (C i)]
  [Serre.Available.{0}]

local notation "P" => U.ranked C
local notation "B" => ULPlan.cat P

omit [Serre.Available] in
private theorem seqTail {A : Ac} [Abel A] [Measured A] [Tensor A] [TensorMeasured A]
    (D : ℕ → A) (h : ∀ n, len A (D n) = 1) (m : ℕ) :
    ∃ E : ℕ → A, (∀ n, len A (E n) = 1) ∧ ∀ n < m, E n = D n ⊗ₒ E (n+1) := by
  induction m generalizing D with
  | zero => exact ⟨_,h,by simp⟩
  | succ m ih =>
    obtain ⟨E,b,k⟩ := ih (fun n => D (n+1)) (fun n => h _)
    refine ⟨fun n => Nat.casesOn n (D 0 ⊗ₒ E 0) E, ?_,?_⟩
    · rintro (_|n)
      · change len A (_ ⊗ₒ _) = _
        rw [len_tObj,h,b,mul_one]
      · exact b n
    · rintro (_|n) lt
      · rfl
      · exact k n (Nat.lt_of_succ_lt_succ lt)

theorem ranked_batterySequences : BatterySequences B := by
  intro D h
  have t := U.ranked_transfers C
  choose E b k using seqTail D h
  obtain ⟨e,-,he,lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ))
  obtain ⟨f,hf⟩ := U.diagonal_countable atTop (fun a : ℕ × ℕ => fun m i =>
      a.1 < m ∧ dist (len (C i) ((E m a.1).rep i)) 1 < e a.2) (by
    rintro ⟨n,r⟩
    filter_upwards [eventually_gt_atTop n] with m lt
    rw [← b m n]
    exact (Metric.tendsto_nhds.mp (t _) _ (he r).1).mono fun _ => And.intro lt)
  have s (n) : Tendsto (fun i => len (C i) ((E (f i) n).rep i)) U.f (𝓝 1) := by
    refine Metric.tendsto_nhds.mpr fun ε hp => ?_
    obtain ⟨r,lt⟩ := (lim.eventually (gt_mem_nhds hp)).exists
    exact (hf (n,r)).mono fun i g => g.2.trans lt
  let V (n) : B := (P).obj (fun i => (E (f i) n).rep i)
    ⟨_, (s n).eventually (ge_mem_nhds (lt_add_one _))⟩
  refine ⟨V,fun n => tendsto_nhds_unique (t (V n)) (s n),fun n => ?_⟩
  let Y := D n ⊗ₒ V (n+1)
  have : ∀ᶠ i in U.f, ∃ g : Mor ((V n).rep i) (Y.rep i), g.IsIso := by
    filter_upwards [hf (n,0)] with i hi
    have eq := congrArg (fun z : B => z.rep i) (k _ n hi.1)
    change (V n).rep i = Y.rep i at eq
    rw [eq]
    exact ⟨_,.aid _⟩
  obtain ⟨g,hg⟩ := U.eventually_exists.mp this
  exact ⟨((P).map_isIso (V n) Y hg).iso⟩

open Transverse

variable [∀ i, QLinear (C i)] [∀ i, AllLengths (C i)] [ApproxAPI]

theorem ranked_projects (X Y : B) :
    ∃ (W : B) (p : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), len B W = 1 ∧
      ∀ D : Sb X, min ((len B).sb D) (len B Y) ≤ (len B).sb (p.push ((tRight W).sub D)) := by
  obtain ⟨e,-,he,lim⟩ := exists_seq_strictAnti_tendsto' (zero_lt_one (α := ℝ))
  obtain ⟨m,hm⟩ := CI.exists_tendsto (U := U)
  choose w f hw hf using fun i =>
    ApproxAPI.approx (weighting_len (C i)) AllLengths.exists_len
      (X.rep i) (Y.rep i) 1 _ zero_lt_one (he (m i)).1
  let W : B := (P).obj w ⟨_,Eventually.of_forall (fun i => (hw i).le)⟩
  have t := U.ranked_transfers C
  refine ⟨W,(P).map (X ⊗ₒ W) (Y ⊗ₒ W) f,
    tendsto_nhds_unique (t W) (tendsto_const_nhds.congr' <|
      Eventually.of_forall (fun i => (hw i).symm)),fun D => ?_⟩
  obtain ⟨d,rfl⟩ := (P).sub_surjective X D
  rw [← Sb.tensor_top, ← (P).sub_top W, ← (P).sub_tensor, ← (P).sub_push]
  conv_lhs => rw [← sub_zero (min _ _)]
  apply le_of_tendsto_of_tendsto' (((t.sb X d).min (t Y)).sub (lim.comp hm)) (t.sb _ _)
  intro i
  have h := (hf i).image_flat (by ext; simp) ((WireSys.ofCategory (C i)).flat_of_independent (d i))
  rw [hw,mul_one] at h
  dsimp only
  rw [Sb.tensor_top]
  exact h

theorem ranked_batteryRich : BatteryRich B := by
  have row {Z X : B} (f : Mor Z X) (hf : f.Monic) (Y : B) (h : len B Z = len B Y) :
      ∃ (W : B) (p : Mor (X ⊗ₒ W) (Y ⊗ₒ W)), len B W = 1 ∧ (f ▷ₐ W ≫ₐ p).IsIso := by
    obtain ⟨W,p,b,v⟩ := U.ranked_projects C X Y
    have k := v f.range
    rw [(tRight_exact W).sub_range, ← Mor.range_seq, ← Length.rk, (len B).rk_monic hf, h,
      min_self, ← Length.rk] at k
    have r : (len B).rk (f ▷ₐ W ≫ₐ p) = len B (Y ⊗ₒ W) :=
      le_antisymm ((len B).rk_le_tgt _) (by rw [len_tObj,b,mul_one]; exact k)
    exact ⟨W,p,b,(len_faithful B).isIso_iff.mpr ⟨by rw [r, len_tObj,len_tObj,h], r⟩⟩
  refine ⟨fun X Y h => ?_,fun {X Y} f hf => ?_,U.ranked_batterySequences C⟩
  · obtain ⟨W,p,b,k⟩ := row _ (Mor.IsIso.aid X).monic Y h
    exact ⟨W,b,⟨k.iso⟩⟩
  · obtain ⟨W,p,b,k⟩ := row f hf _ rfl
    exact ⟨W,b,p ≫ₐ k.iso.inv,by rw [← Mor.seq_assoc]; exact k.iso.hom_inv⟩

end UFrame
end OAI.NumberTheory.Langlands

