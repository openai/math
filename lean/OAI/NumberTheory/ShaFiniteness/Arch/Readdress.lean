module

public import OAI.NumberTheory.ShaFiniteness.Arch.Recipe

/-!
# Moving a recipe to new addresses
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits NSA Pas Op Stage Obj OAI.NumberTheory.HeckeWeil.AR

lemma Gate.avoid (I B : Finset ℕ) {J : Finset ℕ} (d : Disjoint J B) :
    ∃ (g : Gate) (p : Equiv.Perm ℕ), g.On (J : Set ℕ)ᶜ ∧ g.Addr p ∧
      Disjoint (I.map p.toEmbedding) B := by
  let k := (I ∪ J).sup id + 1
  let e : ℕ ↪ ℕ := ⟨fun i => k + i, fun _ _ => Nat.add_left_cancel⟩
  have he (i : ℕ) : e i ∉ I ∪ J := by
    intro h
    have : e i ≤ (I ∪ J).sup id := Finset.le_sup (f := id) h
    change k+i ≤ _ at this
    omega
  obtain ⟨g, hg,p,hp,h⟩ := Gate.exists_addr_between e (.refl ℕ) B.finite_toSet
  refine ⟨g,p, hg.mono ?_, hp, Finset.disjoint_left.mpr ?_⟩
  · rintro _ (⟨i, -, rfl⟩ | ⟨i, hi, rfl⟩) hJ
    · exact he i (Finset.mem_union_right _ hJ)
    · exact Finset.disjoint_left.mp d hJ hi
  intro j hj hb
  obtain ⟨i,hi,hij⟩ := Finset.mem_map.mp hj
  have : e j = i := p.injective ((h j hb).trans hij.symm)
  subst i
  exact he j (Finset.mem_union_left _ hi)

namespace Tape

variable {D : Script} {S : Square D} {t : Tape S} [t.Register]
  {I : Set ℕ} {g : Gate} {p : Equiv.Perm ℕ}

lemma Auto.rename {f : D.R} (hf : t.Auto I f) (a : g.Addr p) :
    t.Auto (p '' I) (Op.gate g * f * Op.gate g⁻¹) where
  good := ((good_gate _).mul hf.good).mul (good_gate _)
  bij := by
    rw [t.act_mul ((rat_gate _).mul hf.rat) (rat_gate _), t.act_mul (rat_gate _) hf.rat]
    exact ((t.act_gate_bijective g).comp hf.bij).comp (t.act_gate_bijective _)
  supp := by
    refine (((supported_gate _).mul hf.supp).mul (supported_gate _)).mono ?_
    rintro _ ⟨_,⟨y,(hy : _ = g), x,hx,rfl⟩,_,(rfl : _ = g⁻¹),rfl⟩
    subst y
    change (g*x*g⁻¹).On _
    rw [a.mul_eq x, mul_inv_cancel_right]
    exact Gate.On.rename p.toEmbedding hx

variable [FlagTheory.{1}] {m : Meter (F t.Cut)}

lemma Recipe.rename {X : t.Cut} (h : t.Recipe m I X) (hm : t.Calibrated m) (a : g.Addr p) :
    t.Recipe m (p '' I) (t.motion g X) := by
  induction h with
  | bot =>
    rw [(t.motion g).toOrderIso.map_bot]
    exact .bot
  | top =>
    rw [(t.motion g).toOrderIso.map_top]
    exact .top
  | ray hz r =>
    rw [← hm.action, ← cut_gateAct]
    rw [← Meter.act, m.act_eval_addr a]
    exact Recipe.ray (hz.rename p.toEmbedding) r
  | proj hf hp hi =>
    have he := (t.act_commute hf.rat (rat_gate g) (hp.commute _)).symm.eq
    rw [motion_apply, ← Hom.map_top, ← Hom.mul_map, he, Hom.mul_map,
      Hom.map_top, Hom.range_eq_top.mpr (t.act_gate_bijective g).2, Hom.map_top]
    exact .proj hf hp hi
  | map hf _ ih =>
    refine Eq.mp ?_ (Recipe.map (hf.rename a) ih)
    rw [motion_apply, motion_apply, ← Hom.mul_map, ← Hom.mul_map,
      ← t.act_mul (rat_gate _) hf.rat, ← t.act_mul (hf.rename a).rat (rat_gate _),
      mul_assoc, ← gate_mul, inv_mul_cancel, gate_one, mul_one]
  | inf _ _ h₁ h₂ =>
    rw [(t.motion g).toOrderIso.map_inf]
    exact .inf h₁ h₂
  | sup _ _ h₁ h₂ =>
    rw [(t.motion g).toOrderIso.map_sup]
    exact .sup h₁ h₂

end Tape
end OAI.NumberTheory.ShaFiniteness
