module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll.Fiber
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Chart
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermAPI

/-!
# Rolling a phase fiber
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll

open Combinatorics.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {G : Type} [Group G] [TopologicalSpace G]
    [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {B : Base} [B.R.NeutralTensor]
variable {D : B.R.wires.SubRightAct (TimeGroup G)}

variable {C : B.R.N} (s : Stage B D C)
variable {γ : ReturnGerm B.P}
variable (t : ℝ) (q : Chart D γ) (b : ℝ) (A : B.R.N)

def mask (E : Set G) :=
  γ.right (B.R.ofN A) (B.R.ofN C) b (q.atWin b C (s.film (tauBack t) E))

def row (E : Set G) (X : γ.Cut (B.R.ofN A) b) :=
  γ.left _ _ _ X ⊓ mask s t q b A E

variable [GermAPI]

theorem scales {E : Set G} (he : MeasurableSet E) :
    ScalesGap (vol E) (row s t q b A E) := by
  let Z := s.film (tauBack t) E
  let Y (i : PIndex B.P) := turn D C (q.path i.1) Z
  have m : Member D C Z := s.film_mem ..
  have e : (γ.lim fun i => rk (Y i)) = vol E := by
    simp only [Y, m.rk_turn, ReturnGerm.lim_const]; exact s.film_size _ he
  rw [← e]
  exact q.good.inf_right _ _ _ Y

theorem fiber : Fiber (mask s t q b A) (row s t q b A) where
  scales := scales s t q b A
  inside _ _ := inf_le_right
  rank {E} h X := by
    have sc := (scales s t q b A h).map_gap X ⊥
    have bot : row s t q b A E ⊥ = ⊥ := by
      rw [row, (GermCylinderAPI.cyl_left ..).bot, bot_inf_eq]
    rw [bot, (γ.depthValid _ _).gap_bot, (γ.depthValid _ _).gap_bot] at sc
    exact sc.trans (mul_comm ..)
  zero := (γ.depthValid _ _).rk_bot
  dis {E F} e f d := by
    unfold mask
    have r := GermCylinderAPI.cyl_right γ (B.R.ofN A) (B.R.ofN C)
    constructor
    · rw [← r.inf, ← q.inf _ (s.film_mem _ _) (s.film_mem _ _),
        ← s.film_inter _ e f, d.inter_eq, s.film_empty, q.bot, r.bot]
    · rw [← r.sup, ← q.sup _ (s.film_mem _ _) (s.film_mem _ _),
        ← s.film_union _ e f]

include s in
theorem flat_rank (X : γ.Cut (B.R.ofN A) b) :
    rk X = rk (γ.left _ (B.R.ofN C) _ X) := by
  rw [(GermCylinderAPI.cyl_left ..).rank, s.unit, mul_one]

omit [GermAPI] in
theorem flat (X : γ.Cut (B.R.ofN A) b) :
    Micro (row s t q b A) (fun _ => X) (γ.left _ _ _ X) :=
  ⟨continuous_const, fun _ _ he => ⟨_,univ_mem,fun _ _ _ =>
    (gap_nonpos.mpr inf_le_left).trans (mul_nonneg (vol_nonneg _) he.le)⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Scroll
