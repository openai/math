module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.ULPlan.Fun
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# A scaled functor to the step
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Heart
open Filter
open scoped Ac Topology

variable {I : Type} {U : UFrame I} {A B : I → Heart}

structure Rise (U : UFrame I) (f : ∀ i, AF (A i).C (B i).C) (r : ℝ) : Prop where
  via : ∃ c : I → ℝ, Tendsto c U.f (𝓝 r) ∧ ∀ᶠ i in U.f, (f i).Scales (c i)

namespace Rise

variable [Serre.Available.{0}] {f : ∀ i, AF (A i).C (B i).C} {r : ℝ}
  (h : Rise U f r)

local notation "P" => plan U A
local notation "Q" => plan U B

include h

private lemma goal (x : (P).Seq) :
    Tendsto (fun i => len _ (f i ((P).eval i x))) U.f (𝓝 (r * len _ ((P).q x))) := by
  obtain ⟨c,w,z⟩ := h.via
  exact (w.mul (U.ranked_transfers _ ((P).q x))).congr'
    (z.mono fun _ hz => (hz.len_mul _).symm)

lemma ok (x : (P).Seq) : (Q).ok (fun i => f i ((P).eval i x)) :=
  ⟨_, (h.goal x).eventually_le_const (lt_add_one _)⟩

@[instance_reducible]
def pre : AF (P).Seq (Q).cat :=
  (Q).into (fun i => ((P).eval i).seq (f i)) h.ok

private lemma ex : h.pre.Exact := by
  obtain ⟨_,_,z⟩ := h.via
  exact (Q).into_exact _ _ (z.mono fun i hi => ((P).eval_exact i).seq hi.exact)

private lemma len_pre (x) : len _ (h.pre x) = r * len _ ((P).q x) :=
  tendsto_nhds_unique (U.ranked_transfers _ (h.pre x)) (h.goal x)

lemma inverts : h.pre.Inverts (P).negligible.Weak := by
  apply Serre.inverts h.ex
  intro x z
  apply len_faithful
  rw [h.len_pre,(P).len_eq,(show elen _ ((P).q x) = 0 from z),
    ENNReal.toReal_zero,mul_zero]

@[instance_reducible]
def functor : AF (step U A).C (step U B).C := (P).desc _ h.inverts

lemma scales : h.functor.Scales r where
  exact := (P).desc_exact _ h.inverts h.ex
  len_mul x := h.len_pre ((P).repr x)
  nonneg := by
    obtain ⟨_,w,z⟩ := h.via
    exact ge_of_tendsto w (z.mono fun _ hi => hi.nonneg)

lemma map (x y : (P).cat) (u : ∀ i, Mor (x.rep i) (y.rep i)) :
    h.functor.map ((P).map x y u) =
      (Q).map (h.functor x) (h.functor y) (fun i => (f i).map (u i)) :=
  (P).desc_map _ h.inverts x y u

end Rise
end OAI.NumberTheory.Langlands.LatticeModifications.Heart
