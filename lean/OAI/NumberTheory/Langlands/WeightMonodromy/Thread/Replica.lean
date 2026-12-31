module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Scale
public import OAI.NumberTheory.Langlands.KitFun.Powers
public import OAI.NumberTheory.Langlands.KitFun.FromFinite

/-!
# The finite-alphabet repetition functor for Wave
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Lab Filter Topology

abbrev rp (n : ℕ) : KitFun finiteKit finiteKit :=
  KitFun.power (Fin (reps n))

variable (A B : Lab finiteKit)

lemma logCard_rp (n : ℕ) : logCard (rp n A) = reps n * logCard A := by
  change logCard (Fin (reps n) → A) = _
  rw [logCard, logCard, Nat.card_fun, Nat.card_fin, Nat.cast_pow, Real.log_pow]

lemma rp_tendsto :
    Tendsto (fun n => logCard (rp n A) / scale.R n) u.f (𝓝 (logCard A)) := by
  refine tendsto_const_nhds.congr (fun n => ?_)
  rw [logCard_rp]
  exact (mul_div_cancel_left₀ (logCard A) (scale.pos n).ne').symm

def replica : KitFun finiteKit kit :=
  KitFun.fromFinite scale.family rp
    (fun A => LabScale.regular_of_tendsto (rp_tendsto A))

lemma replica_seq (n : ℕ) : (replica A).seq n = rp n A := rfl

lemma rate_replica : scale.rate (replica A) = logCard A :=
  tendsto_nhds_unique (scale.tendsto_rate (replica A)) (rp_tendsto A)

lemma replica_map {A B} (f : Map A B) :
    (replica A).Reps (replica B) (replica.map f) (fun n => (rp n).map f) :=
  KitFun.fromFinite_map scale.family rp _ f

lemma replica_gate {A B} (f : Gate A B) :
    (replica A).Reps (replica B) (replica.gate f) (fun n => (rp n).gate f) :=
  replica_map f.toMap

lemma replica_mul :
    ((replica A).prod (replica B)).Reps (replica (A.prod B))
      (replica.mul A B) (fun n => (rp n).mul A B) :=
  KitFun.fromFinite_mul scale.family rp _ A B

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
