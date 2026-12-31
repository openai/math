module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Table.Tune.Players

/-!
# Witnessing full row zero
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Table

open Filter _root_.Topology

namespace Tune

variable {t : Terrain} {R : Type} [CommRing R] {Q : Quest t R}
  (a : Tune Q)

abbrev All := a.Main ⊕ Fin a.n

variable [Finite R]

lemma card_All : Nat.card a.All = a.N := by
  rw [All,Nat.card_sum,a.card_Main,Nat.card_fin,a.total]

variable (i : ℕ)

/-- Raw uncompacted leaves. -/
def raw : a.All → (a.c.d i).Push (a.d i) :=
  forks (a.twig i) (a.rig i).tank.leg (a.rig i).stem (a.rig i).hose

lemma raw_stack : Stack (a.raw i) :=
  (a.core_stack i).fork (a.rig i).tank.stack (a.rig i).fusion (a.rich i)

def allBox (x) := box (a.raw i) (fun _ => x)

lemma rk_allBox (x) : rk (a.allBox i x) = rk x ^ a.N := by
  rw [allBox,(a.raw_stack i).rk_box,a.card_All]

lemma tank_test : box (a.rig i).tank.leg (fun _ => a.c.target i) ≤
    (a.rig i).reserve.trial (a.n * a.c.q i) a.e a.c.u 0 := by
  apply le_inf
  · have h := (a.rig i).chorus.constant .offset (a.c.u * a.c.q i)
    rw [Nat.card_fin,mul_left_comm] at h
    exact (box_mono _ (fun _ => inf_le_left)).trans h
  · have h := (a.rig i).chorus.test (a.c.q i) (a.e * a.c.q i)
    rw [Nat.card_fin,mul_left_comm _ a.e] at h
    exact (box_mono _ (fun _ => inf_le_right)).trans h

lemma box_test : a.allBox i (a.c.target i) ≤ a.pass i 0 := by
  apply le_iInf
  rintro (_|p)
  · rw [allBox, raw, box_forks, trial_gate, map_zero]
    exact inf_le_right.trans ((a.rig i).hose.f.mono (a.tank_test i))
  · rw [trial_leaf,map_zero]
    exact box_le (a.raw i) _ (.inl p)

def start := a.allBox i (a.c.w i)

lemma start_flat : (a.d i).Horiz (a.start i) :=
  box_flat _ fun _ => a.c.flat _

lemma start_rk : rk (a.start i) = rk (a.c.w i) ^ a.N := a.rk_allBox ..

lemma start_pass :
    rk (a.c.w i ⊓ a.c.target i) ^ a.N ≤ rk (a.start i ⊓ a.pass i 0) := by
  rw [← a.rk_allBox i,allBox]
  have e := box_inf (a.raw i) (fun _ => a.c.w i) (fun _ => a.c.target i)
  rw [← e]
  exact rk_mono (inf_le_inf_left _ (a.box_test i))

lemma start_mass : ∀ᶠ i in late, price (a.N * a.c.cost) (a.c.q i) ≤ rk (a.start i) := by
  filter_upwards [a.c.mass] with i h
  rw [start_rk]
  refine le_trans ?_ (pow_le_pow_left₀ (price_pos ..).le h _)
  rw [price,price,← Real.exp_nat_mul, Cert.cost]
  exact le_of_eq (by congr 1; ring)

lemma start_leak : Tendsto (fun i => gap (a.start i) (a.pass i 0) / rk (a.start i)) late (𝓝 0) := by
  have t : Tendsto (fun i => 1 - (1 - a.c.err i)^a.N) late (𝓝 0) := by
    simpa using ((a.c.err_tend.const_sub 1).pow a.N).const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t
    (Eventually.of_forall fun _ => div_nonneg (gap_nonneg ..) (rk_nonneg _)) ?_
  filter_upwards [a.c.mass] with i h
  have p := (price_pos ..).trans_le h
  rw [gap,start_rk, sub_div, div_self (pow_pos p _).ne', Cert.err, gap, sub_div,
    div_self p.ne', sub_sub_cancel, div_pow]
  gcongr
  exact a.start_pass i

end Tune

end OAI.NumberTheory.Langlands.GaloisReciprocity.Table
