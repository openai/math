module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Lay

/-!
# Sweep and fee through reduction
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Gr

open scoped Ac

open ArithmeticIntersections Arith
open Filter
open scoped Topology

variable {I : Type} {U : UFrame I} {A : I → Base} {B : Base}
  {r : Base.Relay U A B} {n : I → ℕ}

def Rail.Ceiling (R : Rail A n) (U : UFrame I) (x : ∀ i, (R.X i).Cut) (u : ℝ) : Prop :=
  ∀ t : ℝ, u < t → ∀ᶠ i in U.f, ↑(-t : ℝ) ≤ (R.X i).d (x i)

/-- Compatibility of canonical specialization at tight cuts. -/
def ClearRain (r : Base.Relay U A B) : Prop :=
  ∀ p {X Y} (q : Bridge r.p X Y) {x y}, q.Cut x y → Tight U X x → ∀ a b,
    (r.prime p).win q a b (fun i => sp _ p a b (x i)) = sp _ p a b y

namespace Rack

variable {R : Rail A n} {w : ℝ} [∀ i p, ((A i).prime p).canSpec.Good]

set_option backward.isDefEq.respectTransparency.types false in
private theorem dry_bill (h : R.Ready U w) {x u} (hx : R.Ceiling U x u)
    (t : ℝ) (ht : u < t) :
    ∀ᶠ i in U.f, ↑(-t : ℝ) ≤ (R.Y i).d (R.dry x i) := by
  filter_upwards [h.stack, hx t ht] with i hi hw
  let σ := ((A i).prime ⟨2, Nat.prime_two⟩).canSpec
  exact le_trans (EReal.coe_le_coe (le_add_of_nonneg_right ((R.s i).drift_nonneg σ 0 0 _)))
    (hi.fee_drift σ 0 0 hw)

variable [∀ i, (A i).R.Coherent]
  (m : Rack r R) (h : R.Ready U w)

include h

theorem visible {x u} (hx : R.Ceiling U x u) : m.span.Visible (m.dry x) := by
  obtain ⟨t, ht⟩ := exists_gt u
  obtain ⟨z, hz⟩ := (m.q h.active).exists_Cut_of_tight
    (tight_of_bdd _ _ (dry_bill h hx t ht))
  exact ((m.read_iff h.active _ _).mpr hz).1

variable {m}

theorem Read.fee {x z u} (hz : m.Read x z) (hx : R.Ceiling U x u) : -m.Z.d z ≤ ↑u := by
  apply below_real
  intro t ht
  rw [EReal.neg_le, ← EReal.coe_neg]
  exact ((m.read_iff h.active _ _).mp hz).le_d (dry_bill h hx t ht)

variable [∀ i, (A i).R.Complete] [GoodModelAPI] (rain : ClearRain r)

include rain

theorem Read.drift {x z} (hz : m.Read x z) (hc : ∃ u, R.Ceiling U x u) (p a b) :
    Tendsto (fun i => 2 * (R.s i).drift ((A i).prime p).canSpec a b (x i))
      U.f (𝓝 (rdist (sp _ p a b z) (m.wet p a b (fun i => sp _ p a b (x i))))) := by
  let v i := sp (R.Y i) p a b (R.dry x i)
  obtain ⟨u, hx⟩ := hc
  obtain ⟨t, ht⟩ := exists_gt u
  have e : m.rain h.active p a b v = sp _ p a b z :=
    rain p (m.q h.active) ((m.read_iff h.active _ _).mp hz)
      (tight_of_bdd _ _ (dry_bill h hx t ht)) a b
  rw [← e, m.wet_eq h.active]
  refine ((m.rain h.active p a b).tendsto_rdist v (R.wet p a b _)).congr' ?_
  filter_upwards [h.stack] with i hi
  let σ := ((A i).prime p).canSpec
  let y := σ.sp a b (R.X i) (x i)
  let c := (R.s i).wet _ a b y
  have rank : rk (v i) = rk c := by
    change rk (σ.sp _ _ _ ((R.s i).dry _)) = rk ((R.s i).wet _ _ _ (σ.sp _ _ _ _))
    rw [σ.rk_sp, (hi.stages_wet σ a b).rank, σ.rk_sp, hi.stages_dry.rank, one_mul, one_mul]

  change 1 * rdist (v i) c = 2 * gap (v i) c
  rw [one_mul, rdist, gap, gap, rank, inf_comm, two_mul]

theorem Read.sweep {x z u} (hz : m.Read x z) (hx : R.Ceiling U x u) (p a b) :
    rdist (sp _ p a b z) (m.wet p a b (fun i => sp _ p a b (x i))) ≤ 2 * u := by
  apply le_of_forall_pos_le_add
  intro ε hε
  apply le_of_tendsto (hz.drift h rain ⟨u,hx⟩ p a b)
  filter_upwards [h.stack, h.plus (ε / 4) (by positivity), hx (u + ε / 4) (by linarith)]
    with i hi hp hw
  let σ := ((A i).prime p).canSpec
  have hv := (EReal.coe_le_coe_iff.mp ((hi.fee_drift σ a b hw).trans (fee_dPlus _))).trans hp
  linarith

end Rack

end OAI.NumberTheory.Langlands.GaloisReciprocity.Gr
