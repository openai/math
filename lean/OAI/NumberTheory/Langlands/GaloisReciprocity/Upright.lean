module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SlotLaw
public import OAI.NumberTheory.Langlands.ScoreSpace
import OAI.NumberTheory.Langlands.GaloisReciprocity.Transmission
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.ScoreCAT

/-!
# Upright beams

Single-beam transmission when ranks are preserved. In particular reduction to
a full slot preserves norms, may increase pairing.
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {S : Static} {X Y Z : Screen S} {A : Alphabet}

namespace Beam

/-- Rank-preserving beam. -/
structure Upright (b : Beam X Y) : Prop where
  rk_cut {A : Alphabet} (x : X.Cut A) : rk (b.cut x) = rk x

namespace Upright

variable {b : Beam X Y} (h : b.Upright)
include h

lemma comp {X' : Screen S} {c : Beam X' X} (hc : c.Upright) : (b.comp c).Upright :=
  ⟨fun _ => (h.rk_cut _).trans (hc.rk_cut _)⟩

lemma rank : Y.rank = X.rank := by
  simpa using h.rk_cut (⊤ : X.Cut finiteKit.unit)

lemma law (F : X.Flag A) : (b.flag F).law = F.law :=
  Score.law_unique _ ⟨by infer_instance, fun t => by simp [h.rk_cut]⟩

lemma dist_zero (F : X.Flag A) : dist (b.flag F) 0 = dist F 0 := by
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [← pairing_self, ← pairing_self, Score2.pairing_eq, Score2.pairing_eq,
    Score.pair_self_eq_integral, Score.pair_self_eq_integral, h.law]

lemma dist_le (F G : X.Flag A) : dist (b.flag F) (b.flag G) ≤ dist F G := by
  have thin : Thin (fun _ : Unit => b) (fun _ => 1) 1 :=
    ⟨fun _ => zero_le_one, zero_le_one, fun _ => by simp [h.rk_cut]⟩
  apply (sq_le_sq₀ dist_nonneg dist_nonneg).mp
  simpa using thin.dist_sq_le F G

lemma le_pair (F G : X.Flag A) : F.pair G ≤ (b.flag F).pair (b.flag G) := by
  have g := (sq_le_sq₀ dist_nonneg dist_nonneg).mpr (h.dist_le F G)
  rw [dist_sq_eq, dist_sq_eq F G, Score2.pairing_eq, Score2.pairing_eq,
    h.dist_zero, h.dist_zero] at g
  linarith only [g]

lemma le_pair_play (F : X.Flag A) (d : S.Flag A) :
    F.pair (X.play d) ≤ (b.flag F).pair (Y.play d) := by
  simpa using h.le_pair F (X.play d)

end Upright
end Beam

variable {K : Sky} {F : Surface K S}

theorem Surface.SlotLaw.upright_reduce (h : F.SlotLaw) {x : Shape K} (hx : 0 < x.mass) :
    (F.reduce x).Upright :=
  ⟨fun _ => by rw [h.rk_reduce, (h.slot_rank _).mpr hx, one_mul]⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity
