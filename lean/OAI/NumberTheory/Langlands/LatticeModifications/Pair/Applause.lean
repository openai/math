module

import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
public import OAI.NumberTheory.Langlands.AssemblyDefs
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.AF.ScalesBasic
public import OAI.NumberTheory.Langlands.ClimbDirected

/-!
# Recasting assemblies

Preservation under isomorphism and scaling.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open scoped Ac RankMetric
open Filter Topology

variable {C : Ac} [Abel C] [Measured C] {M : Type*} [GeneralizedBooleanAlgebra M]
  {V X : C} {K : M → Sb V} {μ : M → ℝ} {b : M → Mor V X} {Ω : M}

lemma recast_assembly (hb : Assembly Ω K μ b)
    {U Y : C} (f : IsoA U V) (g : IsoA X Y) :
    Assembly Ω (fun a => f.hom.pull (K a)) μ (fun a => f.hom ≫ₐ b a ≫ₐ g.hom) where
  add := ⟨by rw [hb.add.bot, Mor.zero_seq, Mor.seq_zero],
    fun _ _ h => by rw [hb.add.add h, Mor.add_seq, Mor.seq_add]⟩
  supp a := by rw [hb.supp]
  kill a := by
    rw [Mor.ker_seq]
    exact Mor.pull_mono _ ((hb.kill a).trans (Mor.ker_le_seq ..))
  anti _ _ h := Mor.pull_mono _ (hb.anti h)
  mass := hb.mass
  bound a := by
    let q := (K a).proj
    have k : (f.hom ≫ₐ q).ker = f.hom.pull (K a) := by rw [Mor.ker_seq, Sb.ker_proj]
    rw [← k, ← Length.rk_eq_quot_ker]
    exact ((len C).rk_le_tgt _).trans (hb.bound a)
  attains := (len C).iso g.symm |>.trans hb.attains
  generates s h := by
    have : g.hom.pull s = ⊤ := hb.generates _ fun a => by
      rw [← Mor.push_le_iff, ← Mor.range_seq, ← f.hom_epic.range_seq]
      exact h a
    have h' : g.hom.pull s = g.hom.pull ⊤ := by rw [this, Mor.pull_top]
    rw [← g.hom_epic.push_pull s, h', g.hom_epic.push_pull]

lemma recast_assembly_of (hb : Assembly Ω K μ b)
    {U Y : C} (f : IsoA U V) (g : IsoA X Y)
    {L : M → Sb U} {e : M → Mor U Y}
    (kl : ∀ a, L a = f.hom.pull (K a))
    (eq : ∀ a, e a = f.hom ≫ₐ b a ≫ₐ g.hom) :
    Assembly Ω L μ e := by
  rw [funext kl, funext eq]
  exact recast_assembly hb ..

variable {D : Ac} [Abel D] [Measured D] [LengthComplete C]

lemma scale_span {I : Type*} (c : I → Sb X) (h : (⨆ i, c i) = ⊤)
    {F : AF C D} {r} (hf : F.Scales r) (s : Sb (F X))
    (hs : ∀ i, F.sub (c i) ≤ s) :
    s = ⊤ := by
  classical
  let v (t : Finset I) := t.sup c
  have claim (t : Finset I) : F.sub (v t) ≤ s := by
    induction t using Finset.induction_on with
    | empty => simp [v]
    | @insert i _ _ ih =>
      unfold v
      rw [Finset.sup_insert, hf.exact.sub_sup]
      exact sup_le (hs i) ih
  have hv : (⨆ t, v t) = ⊤ := by
    refine top_unique ?_
    rw [← h]
    refine iSup_le fun i => le_iSup_of_le {i} ?_
    simp [v]
  have lim : Tendsto v atTop (𝓝 ⊤) := by
    rw [← hv]
    exact tendsto_atTop_iSup fun _ _ e => Finset.sup_mono e
  have bound : rk (⊤ : Sb (F X)) ≤ rk s := by
    rw [Sb.rk_top, hf.len_mul, ← Sb.rk_top]
    refine le_of_tendsto
      (((continuous_rk.tendsto _).comp lim).const_mul r)
      (Eventually.of_forall fun t => ?_)
    exact (hf.sb_mul (v t)).symm.le.trans (rk_mono (claim t))
  by_contra ne
  exact (rk_strictMono (lt_of_le_of_ne le_top ne)).not_ge bound

lemma scale_assembly (hb : Assembly Ω K μ b)
    {F : AF C D} {r} (hf : F.Scales r) :
    Assembly Ω (fun a => F.sub (K a)) (fun a => r * μ a) (fun a => F.map (b a)) where
  add := ⟨by rw [hb.add.bot, AF.map_zero],
    fun _ _ h => by rw [hb.add.add h, AF.map_add]⟩
  supp a := by rw [hb.supp]
  kill a := F.sub_le_ker (hb.kill a)
  anti _ _ h := F.sub_mono (hb.anti h)
  mass := ⟨by rw [hb.mass.bot, mul_zero],
    fun _ _ h => by rw [hb.mass.add h, mul_add]⟩
  bound a := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (hb.bound a) hf.nonneg)
    apply (add_le_add_iff_left ((len D).sb (F.sub (K a)))).mp
    rw [Length.sb_add_quot, hf.len_mul, hf.sb_mul, ← mul_add, Length.sb_add_quot]
  attains := by rw [hf.len_mul, hb.attains]
  generates s h := by
    let c a := (b a).range
    exact scale_span c (hb.generates _ (fun a => le_iSup c a)) hf s fun a =>
      (hf.exact.sub_range (b a)).le.trans (h a)

lemma carry_assembly (hb : Assembly Ω K μ b)
    {F : AF C D} (hf : F.Scales 1) :
    Assembly Ω (fun a => F.sub (K a)) μ (fun a => F.map (b a)) := by
  simpa only [one_mul] using scale_assembly hb hf

end OAI.NumberTheory.Langlands.LatticeModifications.Pair
