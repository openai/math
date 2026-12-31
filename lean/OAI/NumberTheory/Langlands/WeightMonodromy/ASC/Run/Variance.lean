module

import OAI.NumberTheory.Langlands.ScoreAlgebra
import OAI.NumberTheory.Langlands.Score.ScoreAffine

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Game
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Glue
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Estimates
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.FlagOps

/-!
# Ignition potential
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open GaloisReciprocity

open _root_.MeasureTheory

section

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] (X Y : Score2 L)

theorem shift_pair (d : ℝ) :
    (X.addConst d).pair Y = X.pair Y + d * Y.mean := by
  rw [Score2.toScore_addConst, Score.addConst_eq_add, ← Score.constant_pair]
  exact (X.realizes_fst Y).add_pair (Grid.realizes_constant _ d) (X.realizes_snd Y)
    X.l2 (Score.bounded_constant d).l2 Y.l2

theorem shift_mean (d : ℝ) :
    (X.addConst d).mean = X.mean + rk (⊤ : L) * d := by
  rw [Score2.toScore_addConst, Score.addConst_eq_add,
    Score.mean_add X.l2.l1 (Score.bounded_constant d).l2.l1, Score.mean_constant]

theorem affine_pair {c} (hc : 0 ≤ c) (d : ℝ) :
    ((X.scale c).addConst d).pair Y = c * X.pair Y + d * Y.mean := by
  rw [shift_pair, Score2.toScore_scale, Score.scale_pair _ _ hc]

private theorem affine_size (h : X.mean = 0) (hr : rk (⊤ : L) = 1)
    {c} (hc : 0 ≤ c) (d : ℝ) :
    dist ((X.scale c).addConst d) 0 ^ 2 = (c * dist X 0)^2 + d^2 := by
  rw [size_sq, affine_pair _ _ hc, Score.pair_comm, affine_pair _ _ hc,
    shift_mean, Score2.toScore_scale, Score.mean_scale _ hc, h, hr, ← size_sq]
  ring

end

variable {K : Sky} {S : Static} {I : Type}
  {F : Surface K S} {P : Palette S K.G I}
  {X Y Z : Shape K}

def cold (k : Knobs) (P : Palette S K.G I) : S.Flag P.core :=
  trim k.M P.cold

/-- Variance potential with a linear adjustment from cold. -/
def phi (k : Knobs) (E : Engine F P) (D : (F.slot X).Cut P.core) : ℝ :=
  E.pot D - (X.mass * rk D)^2 / 2 -
    k.α * (X.mass * ((F.slot X).play (cold k P)).pair (.ind D))

/-- Term governing the change in potential. -/
def slope (k : Knobs) (E : Engine F P) (D : (F.slot X).Cut P.core)
    (W : (F.slot Y).Cut P.core) : ℝ :=
  covCut (E.react D Y) W - k.α * ((F.slot Y).play (cold k P)).pair (.ind W)
    + Y.mass

variable [Fintype I] {E : Engine F P} {k : Knobs} {q : I → Nat.Primes}
  {D : (F.slot X).Cut P.core} {W : (F.slot Y).Cut P.core}
  {D' : (F.slot Z).Cut P.core}

namespace Ready

variable (h : Ready k E q)
include h

theorem cold_mean : (cold k P).mean = 0 :=
  h.trial.sound.env_cold.mean_trim k.M h.m.le

theorem cold_size : dist (cold k P) 0 ≤ k.B :=
  (trim_size P.cold h.m.le).trans h.trial.sound.env_cold.bound

theorem phi_zero (drive : Drive D) (zero : X.mass = 0) :
    phi k E D = 0 := by
  simp [phi, h.law.pot_zero drive zero, zero]

theorem phi_step
    (drive : Drive D) (driveW : Drive W) (drive' : Drive D')
    (g : Glue D W D') (off : Off X Y) (pos : 0 < Y.mass) :
    phi k E D' - phi k E D ≤ Y.mass * slope k E D W := by
  unfold phi slope covCut
  rw [g.len h.slot, g.pair h.slot, (h.law.flame drive off).mean pos]
  linarith only [h.law.pot_step drive driveW drive' g.extend, sq_nonneg (Y.mass * rk W)]

/-- Lower bound testing with clipped cold. We test at the natural
interval given by shifting and scaling the clip interval, with
shift exactly the drive length. -/
theorem phi_lower (drive : Drive D) (mass : X.mass ≤ k.s) :
    -((k.α*k.B)^2) ≤ phi k E D := by
  let m := X.mass
  let d := m * rk D
  have d0 : 0 ≤ d := mul_nonneg X.mass_nonneg (rk_nonneg _)
  have d1 : d ≤ k.α * k.M :=
    (mul_le_of_le_one_right X.mass_nonneg ((F.slot X).rk_le_one D)).trans
      (mass.trans h.clip)
  let a := k.α * -k.M + d
  let b := k.α * k.M + d
  have ha : a ≤ 0 := by simpa [a] using sub_nonpos.mpr d1
  have hb : 0 ≤ b := add_nonneg (d0.trans d1) d0
  let T := ((cold k P).scale k.α).addConst d
  have range : T.InRange a b :=
    ((trim_range _ h.m.le).scale h.alpha.le).addConst d
  have cuts (t) (ht : t ∈ Set.Ioc a b) :
      T.ge t = ((P.cold.scale k.α).addConst d).ge t := by
    dsimp only [T]
    simp only [Score2.toScore_addConst, Score.ge_addConst,
      Score2.toScore_scale, Score.ge_scale _ h.alpha]
    apply trim_ge
    rcases ht with ⟨l,u⟩
    dsimp [a,b] at l u
    exact ⟨(lt_div_iff₀ h.alpha).mpr (by linarith only [l]),
      (div_le_iff₀ h.alpha).mpr (by linarith only [u])⟩
  have int := ((pair_ind_integral _ ((F.slot X).play_inRange range) ha hb D).const_mul m).sub
    (second_integral T range)
  have p := h.law.pot_lower drive k.α d a b h.alpha ha hb
  dsimp only at p
  have p' :
      m * (((F.slot X).play T).pair (.ind D) - a*rk D) -
        (dist T 0^2 - a^2 * rk (⊤ : S.Cut P.core)) / 2 +
          a*d - a^2/2 ≤ E.pot D := by
    rw [← int.eq]
    apply le_of_eq_of_le _ p
    refine congrArg (fun z => z + a*d - a^2/2) ?_
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Screen.ge_play, cuts t ht]
  have hr : rk (⊤ : S.Cut P.core) = 1 := by simp
  have pairing : ((F.slot X).play T).pair (.ind D) =
      k.α * ((F.slot X).play (cold k P)).pair (.ind D) + d * rk D := by
    dsimp only [T]
    rw [Screen.play_addConst, Screen.play_scale]
    simpa only [Score2.toScore_ind, Score.mean_ind] using
      affine_pair ((F.slot X).play (cold k P)) (.ind D) h.alpha.le d
  rw [pairing, affine_size _ h.cold_mean hr h.alpha.le, hr] at p'
  have tail : (k.α * dist (cold k P) 0)^2 ≤ (k.α * k.B)^2 := by
    have := h.alpha
    gcongr
    exact h.cold_size
  unfold phi
  unfold d m at p'
  linarith only [p', tail, sq_nonneg (k.α * k.B)]

end Ready

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
