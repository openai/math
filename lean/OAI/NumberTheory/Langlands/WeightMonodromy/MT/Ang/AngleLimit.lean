module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Dom
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang.Seed.AngleMeet
import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps
import OAI.NumberTheory.Langlands.BTMetric

/-!
# The measurable apartment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang

open Analysis.Langlands.Square MeasureTheory Topology Set Filter

lemma poly_approx {p : Profile} (hp : Reg p) {a b} (h : ∀ᵐ x ∂ω, p x ∈ Icc a b) :
    ∃ f : ℕ → Profile, (∀ n, ShadePoly (f n)) ∧ (∀ n x, f n x ∈ Icc a b) ∧ Dom ω atTop f p := by
  obtain ⟨f,hf,hb,ha⟩ := reg_approx hp h
  refine ⟨_,hf,hb,fun n => (hf n).continuous.aemeasurable,
    ⟨fun _ => max (-a) b, memLp_const _,fun n => .of_forall fun x => ?_⟩,ha⟩
  exact abs_le.mpr ⟨(neg_le.mp (le_max_left ..)).trans (hb n x).1,
    (hb n x).2.trans (le_max_right ..)⟩

namespace Seed

variable {X : Type*} [Lattice X] [MetricSpace X] (s : Seed X)

def Lim (p : Profile) (x : X) : Prop :=
  ∃ (f : ℕ → Profile) (u : ℕ → X), Dom ω atTop f p ∧ Tendsto u atTop (𝓝 x) ∧
    ∀ n, s.Rep (f n) (u n)

variable {s} {p q : Profile} {x y : X}

lemma Lim.single (s : Seed X) (hp : IsTap p) : s.Lim p (s.F p) :=
  ⟨_,_, Dom.const (hp.reg.mono_exponent le_top), tendsto_const_nhds, fun _ => Rep.single s hp⟩

variable [Ranked X] [BT X] [BTMetric X]

lemma Lim.inf (h : s.Lim p x) (k : s.Lim q y) :
    s.Lim (p ⊓ q) (x ⊓ y) := by
  let := BTMetric.topologicalLattice X
  obtain ⟨_,_,hd,ht,h⟩ := h
  obtain ⟨_,_,kd,kt,k⟩ := k
  exact ⟨_, _, hd.inf kd, ((continuous_inf.tendsto _).comp (ht.prodMk_nhds kt)), fun n => (h n).inf (k n)⟩

variable [CAT0 X]

lemma Lim.dist_sq (h : s.Lim p x) (k : s.Lim q y) :
    dist x y ^ 2 = D s.w p q := by
  obtain ⟨_,_,hd,ht,h⟩ := h
  obtain ⟨_,_,kd,kt,k⟩ := k
  exact tendsto_nhds_unique ((ht.dist kt).pow 2) ((hd.cost kd s.w).congr
    (fun n => ((h n).dist_sq (k n)).symm))

lemma Lim.unique (h : s.Lim p x) (k : s.Lim p y) : x = y := by
  rw [← dist_eq_zero, ← sq_eq_zero_iff, h.dist_sq k, D_self]

lemma Lim.mono (h : s.Lim p x) (k : s.Lim q y) (e : p ≤ᵐ[ω] q) :
    x ≤ y := by
  rw [← inf_eq_left, ← dist_eq_zero, ← sq_eq_zero_iff, (h.inf k).dist_sq h]
  exact D_of_eq _ (e.mono fun _ i => inf_eq_left.mpr i)

lemma exists_lim (s : Seed X) (hc : ∀ a b : X, IsComplete (Icc a b)) (hp : Reg p) :
    ∃ x, s.Lim p x := by
  obtain ⟨b, _, hb⟩ := ae_le_of_memLp_top hp
  obtain ⟨f,hf,hb,hd⟩ := poly_approx hp (hb.mono fun _ i => abs_le.mp i)
  choose x hx using fun n => s.rep_poly (hf n)
  obtain ⟨_, _, ht⟩ := hd.exists_limit (fun i j => (hx i).dist_sq (hx j))
    (hc _ _) fun n => ⟨(Rep.single s (.const (-b))).mono (hx n) (.of_forall fun _ => (hb n _).1),
      (hx n).mono (Rep.single s (.const b)) (.of_forall fun _ => (hb n _).2)⟩
  exact ⟨_,_,_,hd,ht,hx⟩

end Seed
end OAI.NumberTheory.Langlands.WeightMonodromy.MT.Ang

