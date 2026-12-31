module

public import OAI.NumberTheory.Langlands.Separation.FlagSky.Piece.SkyPiece
public import OAI.NumberTheory.Langlands.SliceLaw
import OAI.NumberTheory.Langlands.Separation.SplitCov
import OAI.NumberTheory.Langlands.PairInd
import OAI.NumberTheory.Langlands.RankHomGrid

/-!
# Conditioning a family on an auxiliary cut
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.FlagSky

open scoped _root_.Topology NNReal ENNReal

open Score MeasureTheory

variable {A : ℕ → Stage} {X Y : Obj A}

namespace Piece

variable {a b : X.Lat} (R : Piece Y a b) {n m : ℕ}

def weight (F : Flag X n) : Flag Y n :=
  (R.slot n).hom.mapScore (F.slice (R.slot n).le)

variable (F : Flag X n)

theorem factor (n : ℕ) : (R.slot n).hom.scale = (rk b - rk a)⁻¹ := by
  change (_ - _)⁻¹ = _
  simp

theorem ge_weight (t) : (R.weight F).ge t = (R.slot n).push (F.ge t) := rfl

theorem up_weight (e : Fin n ↪ Fin m) :
    up e (R.weight F) = R.weight (up e F) := by
  ext t; exact R.place_push e (F.ge t)

theorem act_weight (g : ∀ i, Gate (A i).L n) :
    act g (R.weight F) = R.weight (act g F) := by
  ext t; exact R.act_push g (F.ge t)

/-- The weighted slice contributes exactly the mass between the endpoint cuts. -/
theorem law (p : ℝ≥0) (hp : (p:ℝ) = rk b - rk a) :
    F.cutLaw (diagCut b n) = F.cutLaw (diagCut a n) + p • (R.weight F).law := by
  change _ = _ + (p : ℝ≥0∞) • (R.weight F).law
  rw [weight, RankHom.law_mapScore, factor, smul_smul, F.cutLaw_slice (R.slot n).le,
    ← ENNReal.ofReal_coe_nnreal, hp, ← ENNReal.ofReal_mul (sub_pos.mpr R.lt).le,
    mul_inv_cancel₀ (sub_pos.mpr R.lt).ne', ENNReal.ofReal_one, one_smul]

theorem zero_iff : (R.weight F).mean = 0 ↔ (F.slice (R.slot n).le).mean = 0 := by
  simp [weight, factor, (sub_pos.mpr R.lt).ne']

variable {F}

theorem zero_up (e : Fin n ↪ Fin m) (h : (R.weight F).mean = 0) :
    (R.weight (up e F)).mean = 0 := by
  rw [← up_weight]
  simp [up, h]

theorem lp (h : F.L2) : (R.weight F).L2 :=
  (h.slice (R.slot n).le).mapScore _

theorem pair_le (h : F.L2) :
    (R.weight F).pair (R.weight F) ≤ (rk b - rk a)⁻¹ * F.pair F := by
  rw [weight, RankHom.pair_mapScore, factor, pair_self_eq_integral, pair_self_eq_integral]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (sub_pos.mpr R.lt).le)
  exact integral_mono_measure (F.law_slice_le _) (.of_forall fun _ => sq_nonneg _) h

theorem add (hr : a = ⊥ ∨ b = ⊤) {G : Flag X n}
    (hf : F.L2) (hg : G.L2) (hf0 : (R.weight F).mean = 0) (hg0 : (R.weight G).mean = 0)
    (h0 : (R.weight (F+G)).mean = 0) :
    R.weight F + R.weight G = R.weight (F+G) := by
  rw [zero_iff] at hf0 hg0 h0
  unfold weight
  rw [slice_split_add hf.l1 hg.l1 (R.slot n).le _ hf0 hg0 h0, RankHom.mapScore_add]
  rcases hr with rfl|rfl <;> simp [diagCut]

end Piece

namespace Family

variable (P : Family X)

/-- Vanishing mean on a cut of the auxiliary object. -/
def Clean (z : X.Lat) : Prop :=
  ∀ n, (P.flag n).pair (.ind (diagCut z n)) = 0

theorem clean_bot : P.Clean ⊥ := by intro n; simp [diagCut]
theorem clean_top : P.Clean ⊤ := by intro n; simp [diagCut, P.mean_zero]

theorem branch {a b : X.Lat} (hle : a ≤ b) (hlt : rk a < rk b)
    (hr : a = ⊥ ∨ b = ⊤) (ha : P.Clean a) (hb : P.Clean b)
    (p : ℝ≥0) (hp : (p:ℝ) = rk b - rk a) :
    ∃ Y : Obj A, ∃ Q : Family Y, ∀ n,
      (P.flag n).cutLaw (diagCut b n) =
        (P.flag n).cutLaw (diagCut a n) + p • (Q.flag n).law := by
  obtain ⟨Y,⟨R⟩⟩ := Piece.exists_piece hle hlt
  have hz (n) : (R.weight (P.flag n)).mean = 0 := by
    rw [R.zero_iff, mean_slice (P.lp n).l1, ha n, hb n, sub_self]
  refine ⟨Y, {
    flag n := R.weight (P.flag n)
    lp n := R.lp (P.lp n)
    growth := ?_
    fixed n g hg := by rw [R.act_weight, P.fixed n g hg]
    add n m := ?_
  }, fun _ => R.law _ p hp⟩
  · obtain ⟨t,ht⟩ := P.growth
    refine ⟨(rk b-rk a)⁻¹*t, fun n => ?_⟩
    rw [mul_left_comm]
    exact (R.pair_le (P.lp n)).trans
      (mul_le_mul_of_nonneg_left (ht n) (inv_nonneg.mpr (sub_pos.mpr hlt).le))
  · rw [R.up_weight, R.up_weight, ← P.add n m]
    refine R.add hr (P.lp_left n m) (P.lp_right n m)
      (R.zero_up _ (hz n)) (R.zero_up _ (hz m)) ?_
    rw [P.add]
    exact hz _

end Family

end OAI.NumberTheory.Langlands.Separation.FlagSky
