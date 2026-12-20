module

public import OAI.NumberTheory.ShaFiniteness.Initial.Fuse.Read

public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Square
open Filter Topology OAI.NumberTheory.HeckeWeil.AR OAI.NumberTheory.RankCircuits
open Stage Stage.Obj Tower WC WC.Bundle

variable {D : Script} {S : Square D} [TapeTheory]
variable {s : S.menu} {X Y : S.tape.Cut} {f : D.R}
variable {d w w' r : ℝ} {u : FinPlace D.K}

variable (S)

omit [TapeTheory] in
theorem eventually_lo (s : S.menu) (p : Nat.Primes) (r : ℝ) :
    ∀ᶠ d in atTop, r ≤ s.val.lo p d := by
  filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop ((r+s.val.err p)*s.val.b)]
    with d hd h
  rw [s.val.lo_pos p hd, le_sub_iff_add_le, le_div_iff₀ s.val.pos']
  exact h

theorem exists_gap_small (hx : S.tape.Small X) (hy : S.tape.Small Y) (hf : f.Good D.n)
    {ε : ℝ} (hε : 0 < ε) :
    let I := (S.tape.act f).map X ⊔ Y
    ∃ p, ∀ d, gap (S.tape.read p d I)
      ((S.tape.digAct p d f).map (S.tape.read p d X) ⊔ S.tape.read p d Y) ≤ ε := by
  intro I
  by_contra! h
  choose d hd using h
  have k : Summable (fun p =>
      gap (S.tape.read p (d p) I)
        ((S.tape.digAct p (d p) f).map (S.tape.read p (d p) X) ⊔ S.tape.read p (d p) Y)) :=
    summable_of_sum_le (fun p => gap_nonneg ..) (fun s => S.tape.read_rebate s hf hx hy d)
  obtain ⟨p, hp⟩ := (k.tendsto_cofinite_zero.eventually (gt_mem_nhds hε)).exists
  exact (hd p).not_ge hp.le

theorem pic_image (s) (hx : S.tape.Small X) (hy : S.tape.Small Y) (hf : f.Good D.n) :
    S.pic s ((S.tape.act f).map X ⊔ Y) =
      ((S.slot s).vert f).map (S.pic s X) ⊔ S.pic s Y := by
  refine le_antisymm ?_ (sup_le (S.vert_pic s hf le_sup_left) (S.pic_mono s le_sup_right))
  have sub : (S.still s).Substantial
      (((S.slot s).vert f).map (S.pic s X) ⊔ S.pic s Y) :=
    (((S.full s).fee_vert hf 0 0).rational.map_substantial
      (S.substantial_pic s 0 X)).sup (S.substantial_pic s 0 Y)
  refine iSup_le fun w =>
    gap_eq_zero.mp (le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (gap_nonneg ..))
  obtain ⟨p, hp⟩ := S.exists_gap_small hx hy hf hε
  let u : FinPlace D.K := ⟨p, Classical.ofNonempty⟩
  rw [zero_add]
  refine detect (S.still_rational s w) (S.still_spec s w u)
    (S.tape.neutral_sat _ w).good.substantial sub ?_
  intro r hr
  obtain ⟨d, hd, hlo⟩ := ((eventually_ge_atTop 0).and (S.eventually_lo s p r)).exists
  exact (S.gap_shoot_image (u := u) hd hr.le hlo hx hy hf w).trans
    (mul_le_mul_of_nonneg_right (hp d) hr.le)

end OAI.NumberTheory.ShaFiniteness.Square
