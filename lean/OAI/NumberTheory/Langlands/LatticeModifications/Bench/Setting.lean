module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Thread
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Rise
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Setting for stamped actions

At the bottom of a rank or window picture is a sequence of
observations in hearts, at scale tending to one. A thread is
observed at the step as an object of length precisely its weight.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Bench

open Filter Thread
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {B : I → Bench}

structure Setting (U : UFrame I) (B : I → Bench) where
  H : I → Heart
  eye (i) : (B i).Eye (H i)
  one : Tendsto (fun i => (eye i).scale) U.f (𝓝 1)

namespace Setting
variable (s : Setting U B)

abbrev plan := Heart.plan U s.H

abbrev look (x : thread U B) (i) := (s.eye i).eval (x.1 i)

lemma lim (x : thread U B) :
    Tendsto (fun i => len _ (s.look x i)) U.f (𝓝 (wt x)) := by
  unfold look
  simp only [Eye.len_eval]
  simpa using s.one.mul (Thread.tendsto x)

lemma ok (x) : s.plan.ok (s.look x) :=
  ⟨_, (s.lim x).eventually_le_const (lt_add_one _)⟩

variable [Serre.Available.{0}]

abbrev E := (Heart.step U s.H).C

@[instance_reducible]
def see : AF (thread U B) s.E :=
  s.plan.into (fun i => (fiber U B i).toAF.seq (s.eye i).eval) s.ok

lemma length (x) : len _ (s.see x) = wt x :=
  tendsto_nhds_unique (U.ranked_transfers _ (s.see x)) (s.lim x)

variable {x y z : thread U B}

def arr (f : Thread.Arr x y) : Mor (s.see x) (s.see y) :=
  s.plan.map _ _ fun i => (s.eye i).map (f i)

lemma same {f g : Thread.Arr x y} (h : ∀ᶠ i in U.f, f i = g i) : s.arr f = s.arr g :=
  s.plan.map_congr_ae _ _ (h.mono fun i e => congrArg (s.eye i).map e)

lemma seq (f : Thread.Arr x y) (g : Thread.Arr y z) :
    s.arr (x := x) (y := z) (fun i => f i ≫ₐ g i) = s.arr f ≫ₐ s.arr g := by
  unfold arr
  simp only [Eye.map_seq]
  rw [s.plan.map_seq _ (s.see y)]

lemma passive (f : Mor x y) : s.arr (wire f) = s.see.map f := rfl

abbrev Watts := (i : I) → (s.eye i).Power

variable {s} (w : s.Watts) (a : thread U B)

namespace Watts

omit [Serre.Available] in
lemma rise : Heart.Rise U (fun i => (w i).T.right (a.1 i)) (wt a) :=
  ⟨_, Thread.tendsto a, .of_forall fun _ => Eye.Power.scales _ _⟩

@[instance_reducible]
def right : AF s.E s.E := (rise w a).functor

lemma scales : (right w a).Scales (wt a) := (rise w a).scales

def zip (x : thread U B) : IsoA ((right w a) (s.see x)) (s.see (x ⊗ₒ a)) :=
  s.plan.iso _ _ fun i => (w i).move _ _

def wr (f : Thread.Arr x y) (a : thread U B) : Thread.Arr (x ⊗ₒ a) (y ⊗ₒ a) :=
  fun i => (B i).A.wr (f i) (a.1 i)

lemma zip_arr (f : Thread.Arr x y) :
    (right w a).map (s.arr f) ≫ₐ (zip w a y).hom =
      (zip w a x).hom ≫ₐ s.arr (wr f a) := by
  unfold arr zip right
  rw [(rise w a).map]
  simp only [ULPlan.iso]
  rw [← s.plan.map_seq,← s.plan.map_seq]
  apply s.plan.map_congr
  intro i
  rw [(w i).wr_eq (X := (fiber U B i) x) (Y := (fiber U B i) y)]
  rw [← Eye.map_wr]
  rfl

end Watts
end Setting
end OAI.NumberTheory.Langlands.LatticeModifications.Bench
