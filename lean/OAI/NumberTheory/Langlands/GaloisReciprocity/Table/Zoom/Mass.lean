module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Zoom
public import OAI.NumberTheory.Langlands.RankedLimit
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Finite mass in an unbounded zoom
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter Topology
namespace Zoom
variable {z : Zoom} {L : ℕ → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)]

lemma see_eq_bot (x : ∀ i, L i) : z.see x = ⊥ ↔ z.Null (fun i => rk (x i)) := by
  rw [← le_bot_iff, ← z.see_bot, z.see_le]
  simp [gap]

lemma large {x : ∀ i, L i} (h : z.see x ≠ ⊥) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ i in late, c ≤ z.m i * rk (x i) := by
  rw [Ne,see_eq_bot, Null, tendsto_order] at h
  by_contra! he
  refine h ⟨fun a ha => z.mn.mono fun _ hi => ha.trans_le (mul_nonneg hi (rk_nonneg _)),
    fun b hb => Ultrafilter.frequently_iff_eventually.mp ?_⟩
  simpa using he b hb

omit [∀ i, CutOK (L i)] in
def Weighs (v : z.View L) (c : ℝ) : Prop :=
  ∀ x, z.see x = v → Tendsto (fun i => z.m i * rk (x i)) late (𝓝 c)

omit [∀ i, CutOK (L i)] in
lemma weighs_iff (x : ∀ i, L i) {c} :
    Weighs (z.see x) c ↔ Tendsto (fun i => z.m i * rk (x i)) late (𝓝 c) := by
  refine ⟨fun h => h x rfl, fun h y hy => ?_⟩
  have a := z.see_le.mp hy.le
  have b := z.see_le.mp hy.ge
  have e i : rk (y i) = rk (x i) + gap (y i) (x i) - gap (x i) (y i) := by
    unfold gap
    rw [inf_comm]
    ring
  simpa only [e,mul_sub,mul_add,add_zero,sub_zero] using (h.add a).sub b

variable {a b c : ℝ} {u v : z.View L}

class Modest (u : z.View L) : Prop where
  finite : ∃ c, Weighs u c

omit [∀ i, CutOK (L i)] in
lemma Weighs.modest (h : Weighs u c) : Modest u := ⟨c,h⟩

lemma weighs_bot : Weighs (⊥ : z.View L) 0 :=
  (weighs_iff (fun _ => ⊥)).mpr (by simp)

lemma modest_of_bdd (x : ∀ i, L i) (h : ∀ᶠ i in late, z.m i * rk (x i) ≤ c) :
    Modest (z.see x) := by
  let f := UFrame.omega.ultra.map fun i => z.m i * rk (x i)
  have : (f : Filter ℝ) ≤ 𝓟 (Set.Icc 0 c) :=
    le_principal_iff.mpr ((z.mn.and h).mono fun _ hi => ⟨mul_nonneg hi.1 (rk_nonneg _),hi.2⟩)
  obtain ⟨d,-,hd⟩ := isCompact_Icc.ultrafilter_le_nhds f this
  exact ⟨d,(weighs_iff _).mpr hd⟩

lemma Modest.mono (h : Modest v) (le : u ≤ v) : Modest u := by
  obtain ⟨c,hc⟩ := h.finite
  obtain ⟨x,rfl⟩ := z.exists_rep v
  obtain ⟨y,rfl,he⟩ := z.rep_le le
  apply modest_of_bdd (c:=c+1)
  filter_upwards [(hc x rfl).eventually (ge_mem_nhds (lt_add_one c)),z.mn] with i hi hm
  exact (mul_le_mul_of_nonneg_left (rk_mono (he i)) hm).trans hi

open Classical in
def mass (u : z.View L) : ℝ := if h : Modest u then h.finite.choose else 0

omit [∀ i, CutOK (L i)] in
lemma Modest.mass (h : Modest u) : Weighs u (Zoom.mass u) := by
  rw [Zoom.mass,dite_eq_left h]
  exact h.finite.choose_spec

omit [∀ i, CutOK (L i)] in
lemma Weighs.mass_eq (h : Weighs u c) : mass u = c := by
  obtain ⟨x,rfl⟩ := z.exists_rep u
  exact tendsto_nhds_unique (h.modest.mass x rfl) (h x rfl)

@[simp] lemma mass_bot : mass (⊥ : z.View L) = 0 := weighs_bot.mass_eq

lemma mass_lt (h : Modest v) (lt : u < v) : mass u < mass v := by
  obtain ⟨x,rfl⟩ := z.exists_rep v
  obtain ⟨y,rfl,he⟩ := z.rep_le lt.le
  have a := h.mass x rfl
  have b := (h.mono lt.le).mass y rfl
  refine lt_of_le_of_ne (le_of_tendsto_of_tendsto b a (z.mn.mono fun i hi =>
    mul_le_mul_of_nonneg_left (rk_mono (he i)) hi)) (fun e => ?_)
  refine lt.not_ge (z.see_le.mpr ?_)
  unfold Null
  simpa only [gap, fun i => inf_eq_right.mpr (he i), mul_sub, e, sub_self] using a.sub b

omit [∀ i, CutOK (L i)] in
lemma Weighs.sup (h : Weighs u a) (k : Weighs v b) (g : Weighs (u ⊓ v) c) :
    Weighs (u ⊔ v) (a+b-c) := by
  obtain ⟨x,rfl⟩ := z.exists_rep u
  obtain ⟨y,rfl⟩ := z.exists_rep v
  rw [← z.see_sup, weighs_iff]
  simpa only [← mul_add, ← mul_sub, ← fun i => rk_sup_add_rk_inf (x i) (y i), add_sub_cancel_right]
    using ((h x rfl).add (k y rfl)).sub (g (fun i => x i ⊓ y i) rfl)

lemma sup_weighs_mass (h : Modest u) (k : Modest v) :
    Weighs (u ⊔ v) (mass u + mass v - mass (u ⊓ v)) :=
  h.mass.sup k.mass (h.mono inf_le_left).mass

lemma Modest.sup (h : Modest u) (k : Modest v) : Modest (u ⊔ v) :=
  (sup_weighs_mass h k).modest

lemma mass_sup_add (h : Modest u) (k : Modest v) :
    mass (u ⊔ v) + mass (u ⊓ v) = mass u + mass v :=
  eq_sub_iff_add_eq.mp (sup_weighs_mass h k).mass_eq

end Zoom

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
