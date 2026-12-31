module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Haze
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Valid.Gate
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Mill.Valid.Send

public import OAI.NumberTheory.Langlands.RankHomGrid

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Height

/-!
Cloud transported to an envelope flag.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch

open ArithmeticIntersections

variable {R : Arith} {E : Base} {g : Geo} {κ : Skyview g} {j : ℕ}
    {A : Alphabet} {w : ℝ} {X : Pitch.Box} {W : Window}

namespace Mill


def high (j) (w) := 1 < octave j * w

lemma high.ge (hw : high j w) : 0 ≤ octave j * w := le_trans zero_le_one hw.le

lemma high.pos (hw : high j w) : 0 < w :=
  pos_of_mul_pos_right (lt_trans zero_lt_one hw) (octave_pos j).le

lemma high.mono {u} (hu : high j u) (hle : u ≤ w) : high j w :=
  lt_of_lt_of_le hu (mul_le_mul_of_nonneg_left hle (octave_pos j).le)

namespace Valid

variable [R.Coherent] {C : ℝ} {o : Mill R E g κ j} (s : o.Valid C)
include s

variable {B : Alphabet} {σ : Scale} {M : ℝ}
  {y : g.F.board.Flag A} {D : g.S.Flag B} (h : o.Haze σ M y D)

def spinDry (A) {v} (hv : 0 ≤ v) :
    RankHom (o.k.Ecut (o.M.r.tile A) v) (o.Q.T A v).Cut where
  toFun := o.Q.dry A v
  map_sup' := map_sup (s.dIso A hv)
  map_inf' := map_inf (s.dIso A hv)
  map_top' := map_top (s.dIso A hv)
  map_bot' := map_bot (s.dIso A hv)
  scale := 1
  scale_nonneg := zero_le_one
  rk_apply' x := (s.spools.dry_rk A hv x).trans (one_mul _).symm

variable [E.R.Coherent]

open Classical in
def puff (w) : Score ((o.view (A.prod B)).Cut w) :=
  if hw : high j w then (s.spinDry _ hw.ge).mapScore (h.cloud.v _).toScore else Score.constant 0

lemma puff_ge (hw : high j w) (t) :
    (s.puff h w).ge t = o.Q.dry (A.prod B) (octave j * w) ((h.cloud.v _).ge t) := by
  rw [puff, dite_eq_left hw]; rfl

lemma puff_bounded (hw : high j w) : (s.puff h w).Bounded := by
  rw [puff, dite_eq_left hw]
  exact ⟨_, _, (h.cloud.range _).mapScore _⟩

lemma puff_invariant (hw : high j w) (t) {f : B.Gate B} (hf : g.S.run f.port D = D) :
    (s.turnG w (tw A f)).push ((s.puff h w).ge t) = (s.puff h w).ge t := by
  rw [s.puff_ge h hw, s.turn_Qdry, h.invariant hf]

omit s [E.R.Coherent] in
lemma tall (hw : high j w) : h.L.otherMass < octave j * w :=
  lt_of_le_of_lt h.adm.other_bound hw

lemma puff_hop (p) {u} (hu : high j u) (hle : u ≤ w) (t) :
    ((o.view (A.prod B)).radG p u w).push ((s.puff h w).ge t) ≤ (s.puff h u).ge t := by
  rw [s.puff_ge h hu, s.puff_ge h (hu.mono hle)]
  have e := mul_le_mul_of_nonneg_left hle (octave_pos j).le
  refine (s.spools.dry_rad _ hu.ge e p _).symm.trans_le ?_
  exact (s.spools.dry_le _ hu.ge _ _).mpr (h.cloud.rad p (tall h hu) e t)

lemma puff_lower (hw : high j w) (t) :
    rk ((g.F.board.adjoin y D).ge t) * w ≤ (o.view (A.prod B)).c * rk ((s.puff h w).ge t) := by
  rw [s.puff_ge h hw]
  change _ ≤ (octave j)⁻¹ * rk (o.Q.dry _ _ _)
  rw [s.spools.dry_rk _ hw.ge]
  rw [le_inv_mul_iff₀ (octave_pos _), mul_comm _ w, ← mul_assoc]
  exact h.cloud.lower (tall h hw) t

lemma puff_mean (hw : high j w) :
    (o.view (A.prod B)).c * (s.puff h w).mean ≤
      w * (g.F.board.adjoin y D).mean + (octave j)⁻¹ * (2*M*M) := by
  have e : (s.puff h w).mean = (h.cloud.v (octave j * w)).mean := by
    rw [puff, dite_eq_left hw]
    exact ((s.spinDry _ hw.ge).mean_mapScore _).trans (one_mul _)
  rw [e]
  change (octave j)⁻¹ * _ ≤ _
  rw [inv_mul_le_iff₀ (octave_pos _), mul_add, mul_inv_cancel_left₀ (octave_pos _).ne', ← mul_assoc]
  have r : 2*M*(M*h.L.mass)/h.L.mass = 2*M*M := by
    rw [← mul_assoc, mul_div_cancel_right₀ _ ((half_pos σ.c_pos).trans_le h.adm.2.2.1).ne']
  exact r ▸ h.cloud.mean (tall h hw)

lemma puff_cost (hw : high j w) :
    ENNReal.ofReal (o.view (A.prod B)).c *
      (∫⁻ t, ((o.view (A.prod B)).T w).height ((s.puff h w).ge t)) ≤
      ENNReal.ofReal ((octave j)⁻¹ * (2*M*M) + (2*M*σ.d)*w) := by
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal
    (h.adm.cost_bound h.large (octave_pos j) hw.pos h.pos))
  rw [ENNReal.ofReal_mul (inv_nonneg.mpr (octave_pos j).le)]
  refine mul_le_mul' le_rfl (le_trans ?_ (h.cloud.cost (tall h hw)))
  apply lintegral_mono
  intro t
  dsimp
  rw [s.puff_ge h hw]
  exact le_of_eq (congrArg EReal.toENNReal (s.spools.dry_ht _ hw.ge _))

end Valid
end Mill
end OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch
