module

import Mathlib.Topology.Semicontinuity.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.GraphRat
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Metric
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Supermodular
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Price logic for quotient costs
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac
variable {R : Arith}

/-- Budget coupon for a flag read by a generic idempotent.
Splitting inverse included since we have it. -/
def Coupon (X : R.Bundle) (p : Mor X.gen X.gen) (c : ℝ) : Prop :=
  ∃ Y : R.Bundle, ∃ f : Mor X.obj Y.obj, ∃ g : Mor Y.gen X.gen,
    g ≫ₐ X.map Y f = aid _ ∧
    X.map Y f ≫ₐ g = p ∧
    Y.deg ≤ c

private lemma split {C : Ac} [Abel C] {x y : C} {f : Mor x y} {g : Mor y x}
    (e : g ≫ₐ f = aid _) : g.Monic ∧ f.Epic :=
  have h : (g ≫ₐ f).IsIso := by rw [e]; exact (IsoA.refl _).hom_isIso
  ⟨h.monic.of_seq,h.epic.of_seq⟩

private lemma size {X Y : R.Bundle} {f : Mor X.gen Y.gen} {g}
    (e : g ≫ₐ f = aid _) :
    (len _).rk (f ≫ₐ g) = R.rk Y.obj := by
  rw [(len _).rk_seq_monic _ (split e).1,(len _).rk_epic (split e).2]
  exact Y.rank_eq_rk

variable {X Y : R.Bundle} {p q : Mor X.gen X.gen} {c d : ℝ}

lemma Coupon.tensor {r : Mor Y.gen Y.gen} (l : Coupon X p c) (m : Coupon Y r d) :
    Coupon (X.tensor Y) (p ⊗ₐ r) ((len _).rk p * d + c * (len _).rk r) := by
  obtain ⟨A,f,g,s,rfl,a⟩ := l
  obtain ⟨B,h,i,t,rfl,b⟩ := m
  refine ⟨A.tensor B,f ⊗ₐ h,g ⊗ₐ i,?_,?_,?_⟩
  · rw [X.map_tensor,tMap_seq_tMap,s,t,tMap_aid]
    rfl
  · rw [X.map_tensor,tMap_seq_tMap]
  · change R.deg (_ ⊗ₒ _) ≤ _
    rw [R.deg_tensor,size s,size t]
    exact add_le_add (mul_le_mul_of_nonneg_left b (R.rk_nonneg _))
      (mul_le_mul_of_nonneg_right a (R.rk_nonneg _))
lemma Coupon.aid (X : R.Bundle) : Coupon X (aid _) X.deg :=
  ⟨X,Langlands.aid _,Langlands.aid _,by simp,by simp,le_rfl⟩

lemma Coupon.mono (l : Coupon X p c) (h : c ≤ d) : Coupon X p d :=
  let ⟨A,f,g,u,v,a⟩ := l; ⟨A,f,g,u,v,a.trans h⟩

/-- Price on a cut: measured in the quotient. -/
def Price (X : R.Bundle) (U : X.Cut) (c : ℝ) :=
  ((X.deg - c : ℝ) : EReal) ≤ X.d U

lemma Coupon.price (l : Coupon X p c) : Price X p.ker c := by
  obtain ⟨Y,f,g,s,rfl,a⟩ := l
  rw [(split s).1.ker_seq, ← X.fiber_ker]
  refine le_trans ?_ (X.deg_le_d_fiber _)
  rw [EReal.coe_le_coe_iff,sub_le_iff_le_add]
  have h := Y.deg_le_d_fiber f.range
  rw [X.fiber_range,(split s).2.range,Y.d_top,EReal.coe_le_coe_iff] at h
  change R.deg X.obj ≤ _
  have e := R.deg_pull f ⊤
  rw [top_inf_eq,Mor.pull_top,R.deg_top] at e
  exact e.le.trans (add_le_add le_rfl (h.trans a))
namespace Price

variable {U V : X.Cut}

lemma mono (l : Price X U c) (e : c ≤ d) : Price X U d :=
  le_trans (EReal.coe_le_coe_iff.mpr (sub_le_sub le_rfl e)) l

lemma inf (l : Price X U c) (m : Price X V d) (h : U ⊔ V = ⊤) :
    Price X (U ⊓ V) (c + d) := by
  unfold Price at *
  have a := (add_le_add l m).trans (X.d_add_d_le U V)
  rw [h,X.d_top] at a
  rw [← EReal.coe_add,
      show X.deg-c + (X.deg-d) = X.deg + (X.deg-(c+d)) by abel,
      EReal.coe_add] at a
  exact EReal.addLECancellable_coe _ a

lemma top (X : R.Bundle) : Price X ⊤ 0 := by rw [Price,sub_zero,X.d_top]

open Filter

lemma lim [R.Coherent] {ι : Type*} {f : Filter ι} [f.NeBot] (u : ι → X.Cut)
    (t : Tendsto u f (nhds U)) (l : ∀ᶠ i in f, Price X (u i) c) : Price X U c :=
  ((Coherent.usc X).isClosed_preimage _).mem_of_tendsto t l

lemma rational (l : Price X U c) : X.Rational U := by
  rw [← X.d_ne_bot]
  exact ((EReal.bot_lt_coe _).trans_le l).ne'
end Price
lemma projector_rat (e : p ≫ₐ p = p) (h : X.Rational p.ker)
    (k : X.Rational (aid _ - p).ker) : X.Rat X p := by
  have t := (k.pull (X.bip X) bip.snd).inf (h.pull (X.bip X) (bip.fst - bip.snd))
  rw [Bundle.map_sub,X.map_fst,X.map_snd] at t
  unfold Bundle.Rat
  suffices p.graph = bip.snd.pull (aid _ - p).ker ⊓ (bip.fst - bip.snd).pull p.ker from
    this.symm ▸ t
  refine Sb.ext fun x => ?_
  rw [Mor.mem_graph,Sb.mem_inf,Mor.mem_pull,Mor.mem_pull,Mor.mem_ker,Mor.mem_ker]
  simp only [Mor.sub_apply, Mor.aid_apply, Mor.map_sub, sub_eq_zero]
  constructor
  · intro h
    rw [← h, ← Mor.seq_apply p p,e]; exact ⟨rfl,rfl⟩
  · rintro ⟨a,b⟩
    exact b.trans a.symm

end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
