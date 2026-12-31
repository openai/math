module

public import OAI.NumberTheory.Langlands.Revenue
public import OAI.NumberTheory.Langlands.AF.SubFrame
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.AF.SaturatedEmbedding
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Applause
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Ops
import OAI.NumberTheory.Langlands.AF.ScalesBasic

/-!
# Making effective kernels & revenue across based subobjects

Driven by the Era seam in paper 5, vertical. Given a candidate K with
an assembly on every Ω (e.g. from sticker ledger), construct its
effective version, which actually earns Revenue; it has exactly
the same assemblies. This is a way to compare the kernels of b for
different Ω. Everything is in a single aperture. No limit across
masks needed in the definition.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {M : Type*} [GeneralizedBooleanAlgebra M] {V : C}

def effective (K : M → Sb V) (a : M) : Sb V :=
  ⨅ (i) (_ : i ≤ a) (Ω : M) (X : C) (b : M → Mor V X) (_ : Contrib Ω K b), (b i).ker

variable {K : M → Sb V} {μ : M → ℝ} {Ω : M}

theorem le_effective_iff (S : Sb V) (a : M) :
    S ≤ effective K a ↔
      ∀ i ≤ a, ∀ Ω (X : C) (b : M → Mor V X), Contrib Ω K b → S ≤ (b i).ker := by
  simp [effective]

theorem effective_anti (K : M → Sb V) : Antitone (effective K) := by
  intro a c h
  rw [le_effective_iff]
  exact fun i hi => ((le_effective_iff _ c).mp le_rfl i (hi.trans h))

theorem le_effective (h : Antitone K) (a : M) : K a ≤ effective K a :=
  (le_effective_iff _ _).mpr fun i hi _ _ _ hb => (h hi).trans (hb.kill i)

theorem Contrib.toEffective {X : C} {b : M → Mor V X}
    (h : Contrib Ω K b) : Contrib Ω (effective K) b :=
  { h with kill i := (le_effective_iff _ _).mp le_rfl i le_rfl _ _ _ h }

theorem resolves_effective (K : M → Sb V) : Resolves (effective K) where
  bot := top_unique <| (le_effective_iff _ _).mpr fun i hi _ _ _ hb => by
    rw [le_bot_iff.mp hi, hb.add.bot, Mor.ker_zero]
  sup a c := le_antisymm (le_inf (effective_anti _ le_sup_left) (effective_anti _ le_sup_right)) (by
    rw [le_effective_iff]
    intro i hi Ω X b hb
    have d : Disjoint (i ⊓ a) (i \ a) := Disjoint.mono_left inf_le_right disjoint_sdiff_self_right
    have e : i \ a ≤ c := sdiff_le_iff.mpr hi
    set S := effective K a ⊓ effective K c
    have u : S ≤ (b (i ⊓ a)).ker := (le_effective_iff _ a).mp inf_le_left _ inf_le_right _ _ _ hb
    have v : S ≤ (b (i \ a)).ker := (le_effective_iff _ c).mp inf_le_right _ e _ _ _ hb
    rw [Mor.le_ker_iff] at u v ⊢
    rw [← sup_inf_sdiff i a, hb.add.add d, Mor.seq_add, u, v, add_zero])

theorem MaskBound.toEffective (h : MaskBound K μ) : MaskBound (effective K) μ where
  anti := effective_anti _
  mass := h.mass
  bound a := le_trans (by
    exact (len C).quot_anti (le_effective h.anti a)) (h.bound a)

theorem Assembly.toEffective {X : C} {b : M → Mor V X} (h : Assembly Ω K μ b) :
    Assembly Ω (effective K) μ b where
  toContrib := h.toContrib.toEffective
  toMaskBound := h.toMaskBound.toEffective
  attains := h.attains
  generates := h.generates

theorem Assembly.effective_ker {X : C} {b : M → Mor V X}
    (h : Assembly Ω K μ b) (i : M) :
    effective K (Ω ⊓ i) = (b i).ker := by
  rw [← h.supp i]
  exact (h.toEffective.ker_eq (resolves_effective K) inf_le_left).symm

theorem revenue_of_assemblies
    (h : ∀ Ω : M, ∃ (X : C) (b : M → Mor V X), Assembly Ω K μ b) :
    Revenue (effective K) μ where
  toMaskBound := by
    obtain ⟨_,_,hb⟩ := h ⊥
    exact hb.toEffective.toMaskBound
  toResolves := resolves_effective _
  attain Ω ε hε := by
    obtain ⟨_,b,hb⟩ := h Ω
    obtain ⟨p,hp⟩ := (hb.tendsto_leg_rk.eventually (lt_mem_nhds (sub_lt_self _ hε))).exists
    rw [hb.leg_rank] at hp
    refine ⟨p, hp.le.trans <| Finset.sum_le_sum fun i hi => ?_⟩
    rw [← hb.toEffective.ker_eq (resolves_effective K) (p.le hi)]
    exact le_of_eq ((len C).rk_eq_quot_ker _)

end OAI.NumberTheory.Langlands.LatticeModifications
end
end

/-!
# Revenue transfer in both directions along based subobject maps
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac
variable {C : Ac} [Abel C] {D : Ac} [Abel D]
  {V : C} {W : D} {F : AF C D}

theorem AF.SaturatedEmbedding.atSub_surj (hf : F.SaturatedEmbedding) (i : IsoA (F V) W) :
    Function.Surjective (F.atSub i) :=
  i.sub.surjective.comp (hf.sub_surj _)

variable [Measured C] [Measured D]

theorem AF.Scales.sb_atSub (hf : F.Scales 1) (i : IsoA (F V) W) (S : Sb V) :
    (len D).sb (F.atSub i S) = (len C).sb S :=
  ((len D).sb_push_monic i.hom_monic _).trans (hf.sb_eq S)

theorem AF.Scales.quot_atSub (hf : F.Scales 1) (i : IsoA (F V) W) (S : Sb V) :
    len D (F.atSub i S).quot = len C S.quot := by
  apply add_left_cancel (a := (len D).sb (F.atSub i S))
  rw [Length.sb_add_quot, hf.sb_atSub, Length.sb_add_quot, ← (len D).iso i, hf.len_eq]

namespace LatticeModifications

variable {M : Type*} [GeneralizedBooleanAlgebra M] {K : M → Sb V} {L : M → Sb W} {μ : M → ℝ}

theorem revenue_across (hf : F.Scales 1) (i : IsoA (F V) W) (eqn : ∀ a, F.atSub i (K a) = L a) :
    Revenue K μ ↔ Revenue L μ := by
  have ff := hf.faithful_one
  have qc (a : M) : len D (L a).quot = len C (K a).quot := by rw [← eqn, hf.quot_atSub]
  constructor
  · intro h
    exact {
      anti := fun a b t => by rw [← eqn, ← eqn, ff.atSub_le_iff]; exact h.anti t
      mass := h.mass
      bound := by simpa only [qc] using h.bound
      bot := by rw [← eqn, h.bot, F.atSub_top]
      sup := fun a b => by rw [← eqn, ← eqn, ← eqn, h.sup, hf.exact.atSub_inf]
      attain := by simpa only [qc] using h.attain }
  · intro h
    exact {
      anti := fun a b t => by rw [← ff.atSub_le_iff i, eqn, eqn]; exact h.anti t
      mass := h.mass
      bound := by simpa only [qc] using h.bound
      bot := ff.atSub_injective i (by rw [eqn, h.bot, F.atSub_top])
      sup := fun a b => ff.atSub_injective i (by rw [hf.exact.atSub_inf, eqn, eqn, eqn, h.sup])
      attain := by simpa only [qc] using h.attain }

variable {X : C} {Y : D} {Ω : M} {ν : M → ℝ} {b : M → Mor V X} {g : M → Mor W Y}

theorem Assembly.iso_across [LengthComplete C] [LengthComplete D] {r : ℝ}
    (hb : Assembly Ω K μ b) (hg : Assembly Ω L ν g) (hf : F.Scales r)
    (i : IsoA (F V) W) (eqn : ∀ a, F.atSub i (K a) = L a) :
    ∃ j : IsoA (F X) Y, ∀ a, F.atMor i j (b a) = g a := by
  let c a := F.map (b a)
  have hc := Pair.scale_assembly hb hf
  have ht (a) : i.hom.push (F.sub (K a)) ≤ L a := (eqn a).le
  have hs (a) : i.inv.push (L a) ≤ F.sub (K a) := by
    rw [← i.pull_eq_push, ← show i.hom.push (F.sub (K a)) = L a from eqn a, i.hom_monic.pull_push]
  let j : IsoA (F X) Y := ⟨
    act c g i.hom, act g c i.inv,
    (hc.act_seq hg hc ht hs).symm.trans (by simp [hc.act_id]),
    (hg.act_seq hc hg hs ht).symm.trans (by simp [hg.act_id])⟩
  exact ⟨j, fun a => by rw [F.atMor_eq_iff]; exact hc.comm hg ht a⟩

variable {i : IsoA (F V) W} {j : IsoA (F X) Y}

omit [Abel C] [Measured C] in
/-- Naturality of any comparisons interchanging β. Only joint generation on the destination
side is relevant; no scaling needed. -/
theorem Assembly.square_across
    {V' X' : C} {W' Y' : D} {b' : M → Mor V' X'} {g' : M → Mor W' Y'}
    {i' : IsoA (F V') W'} {j' : IsoA (F X') Y'}
    {u : Mor V V'} {v : Mor W W'} {f : Mor X X'} {f' : Mor Y Y'}
    (hg : Assembly Ω L ν g)
    (cmp : ∀ a, F.atMor i j (b a) = g a) (cmp' : ∀ a, F.atMor i' j' (b' a) = g' a)
    (sq : ∀ a, u ≫ₐ b' a = b a ≫ₐ f)
    (sq' : ∀ a, v ≫ₐ g' a = g a ≫ₐ f')
    (uv : F.atMor i i' u = v) :
    F.atMor j j' f = f' := by
  apply hg.ext
  intro a
  simpa only [F.atMor_seq i j j' (b a), F.atMor_seq i i' j' u, uv, cmp, cmp', sq'] using
    congrArg (F.atMor i j') (sq a).symm

open OrderDual

/-- K effective, S raw stronger record (potentially with classification that is lost when
taking the effective closure). If S with its colength bound is available then every comparison
to D at the raw level where D is resolved descends to K. -/
theorem Revenue.le_of_record [LengthComplete C]
    (h : Revenue K μ) {S D : M → Sb V}
    (s : S ≤ K) (bound : ∀ a, len C (S a).quot ≤ μ a) (d : Resolves D) (le : S ≤ D) :
    K ≤ D := by
  obtain ⟨hs, hr⟩ := (revenue_iff h.mass).mp h
  change toDual ∘ D ≤ toDual ∘ K
  rw [← hs.shed_eq hr (x := toDual ∘ S) s (by simpa only [Function.comp_apply, rk_flip])]
  have hD : Mask.Split (toDual ∘ D) μ := by
    rw [Mask.split_iff]
    exact ⟨d.bot, d.sup, fun a =>
      (rk_mono (show toDual (D a) ≤ toDual (S a) from le a)).trans
        ((rk_flip _).le.trans (bound a))⟩
  intro a
  exact le_iInf fun p => (hD.split a p).ge.trans (Finset.sup_mono_fun fun i _ => le i)

end LatticeModifications
end OAI.NumberTheory.Langlands
