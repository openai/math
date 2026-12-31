module

public import OAI.NumberTheory.Langlands.EN.PredictionAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag
import OAI.NumberTheory.Langlands.FlagOps
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Pairing bounds for hot tags
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles

open Real

variable {A X Y : Alphabet} {S : Static} {C : Climate S}
  (h : C.Valid) {u v : ℝ}

include h

lemma pair_tags (p : Port X A) (q : Port Y A) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    pairing (C.tag p u) (C.tag q v) =
      (u*v) * pairing (EN.tag C.G p.piece) (EN.tag C.G q.piece) := by
  have l : C.tag p u = dilate u (C.tag p 1) := by
    rw [Score2.dilate_eq,h.scale_tag _ _ hu,mul_one]
  have r : C.tag q v = dilate v (C.tag q 1) := by
    rw [Score2.dilate_eq,h.scale_tag _ _ hv,mul_one]
  rw [l,r,pairing_dilate _ _ hu,pairing_comm,pairing_dilate _ _ hv,pairing_comm,
    ←mul_assoc,h.tag_eq,h.tag_eq,h.pairing_embed]
  rfl

variable [EN.PredictionResults]

lemma positive_hot (p : Port X A) (q : Port Y A) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    0 ≤ pairing (C.tag p u) (C.tag q v) := by
  let := h.cone
  rw [pair_tags h _ _ hu hv]
  exact mul_nonneg (mul_nonneg hu hv) (EN.pairing_tag_nonneg h.hasRate _ _)

lemma predict_hot [AddCommGroup Y]
    (p : Port X A) (q : Port Y A) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (f : X → Y) {e : ℝ}
    (he : (FinLaw.unif A).entropy (fun a => q.get a - f (p.get a)) ≤ e) :
    (u*v) * (log (Nat.card Y) - 2*e) ≤ pairing (C.tag p u) (C.tag q v) := by
  let := h.cone
  rw [pair_tags h _ _ hu hv]
  have hp := EN.predict_tag h.hasRate p.piece q.piece f
  simp only [one_mul, Port.piece_apply] at hp
  exact mul_le_mul_of_nonneg_left
    ((sub_le_sub le_rfl (by gcongr)).trans hp) (mul_nonneg hu hv)

lemma hot_mono {B : Alphabet}
    (p : Port X A) (q : Port Y A) (r : Port B X)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    pairing (C.tag (r.trans p) u) (C.tag q v) ≤ pairing (C.tag p u) (C.tag q v) := by
  obtain ⟨D,g,rfl⟩ := r.exists_gate
  have e : C.tag p u = S.run p (C.thermal X u) := rfl
  rw [e, ← h.run_thermal_gate g, h.thermal_prod, Rack.run_add, Rack.run_add]
  simp only [← Climate.tag_trans]
  rw [← Score2.coneAdd_eq]
  exact (le_add_of_nonneg_right (positive_hot h _ _ hu hv)).trans (pairing_coneAdd_ge ..)

lemma predict_near [AddCommGroup Y] (p : Port X A) (q : Port Y A) (hu : 0 ≤ u)
    (f : X → Y) {e : ℝ} (hs : Nat.card X = Nat.card Y)
    (he : (FinLaw.unif A).entropy (fun a => q.get a - f (p.get a)) ≤ e) :
    dist (C.tag q u) (C.tag p u) ^ 2 ≤ 4*(u^2*e) := by
  rw [dist_comm, dist_sq_eq, ← pairing_self, ← pairing_self,
    h.pairing_tag, h.pairing_tag,hs]
  linear_combination 2* predict_hot h p q hu hu f he

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles
