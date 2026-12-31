module

public import OAI.NumberTheory.Langlands.AF.Scales.BiproScore
public import OAI.NumberTheory.Langlands.BiproductWidth
import OAI.NumberTheory.Langlands.IsoA.MapNorm

/-!
# Head, support and width along coefficient transport
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands

variable {C : Ac} [Abel C] [Measured C] [LengthComplete C]
  {S : Type*} [Finite S] {X Y : S → C}

namespace AF.Scales

open bipro

variable {D : Ac} [Abel D] [Measured D] [LengthComplete D]
  {f : AF C D} {r : ℝ} (h : f.Scales r)

theorem biproScore_direct (F : ∀ s, Score (Sb (X s))) :
    h.biproScore (Score.direct F) = Score.direct (fun s => h.score (F s)) :=
  Score.ext (funext fun _ => h.biproRankHom_prodPi _)

theorem biproScore_charge (x : S → ℝ) :
    h.biproScore (Score.charge X x) = Score.charge (fun s => f (X s)) x := by
  unfold Score.charge
  rw [h.biproScore_direct]
  simp [score]

variable (F : Score (Sb (bipro X)))

theorem width_biproScore (hp : 0 < r) (x : S → ℝ) :
    (h.biproScore F).width x = F.width x := by
  rw [Score.width, ← h.biproScore_charge, ← h.biproScore_charge]
  unfold biproScore
  rw [RankHom.npair_mapScore, RankHom.npair_mapScore]
  · rfl
  · simpa using hp
  · simpa using hp

omit [LengthComplete C] [LengthComplete D] in
theorem biproRankHom_face (t : Set S) :
    h.biproRankHom X (Sb.face X t) = Sb.face (fun s => f (X s)) t := by
  unfold Sb.face
  rw [h.biproRankHom_prodPi]
  congr 1
  funext s
  split <;> simp


theorem head_biproScore (o : LinearOrder S) (s : S) :
    (h.biproScore F).head o s = h.score (F.head o s) := by
  apply Score.ext
  funext t
  simp only [Score.ge_head, ge_biproScore, ge_score, Sb.head]
  rw [← h.biproRankHom_face, ← map_inf, h.exact.sub_push]
  rw [← f.biproIso_hom_proj, Mor.seq_push]
  rfl

theorem support_biproScore (hp : 0 < r) (o : LinearOrder S) (s : S) :
    (h.biproScore F).support o s = F.support o s := by
  have d := (h.biproRankHom X).rk_top_scale
  rw [Sb.rk_top, Sb.rk_top, scale_biproRankHom] at d
  rw [Score.support, Score.support, d, h.head_biproScore, score, RankHom.mean_mapScore,
    scale_rankHom, mul_div_mul_left _ _ hp.ne']

end AF.Scales

namespace bipro

variable (e : ∀ s, IsoA (X s) (Y s))

theorem iso_score_direct (F : ∀ s, Score (Sb (X s))) :
    (iso e).score (Score.direct F) = Score.direct (fun s => (e s).score (F s)) :=
  Score.ext (funext fun _ => push_prodPi _ _)

theorem iso_score_charge (x : S → ℝ) :
    (iso e).score (Score.charge X x) = Score.charge Y x := by
  simp [Score.charge, iso_score_direct]
  simp [IsoA.score]

variable (F : Score (Sb (bipro X)))

theorem width_iso_score (x : S → ℝ) :
    ((iso e).score F).width x = F.width x := by
  rw [Score.width, ← iso_score_charge e, ← iso_score_charge e,
    IsoA.npair_score, IsoA.npair_score, Score.width]

omit [Measured C] [LengthComplete C] in
theorem iso_sub_face (t : Set S) :
    (iso e).sub (Sb.face X t) = Sb.face Y t := by
  change (bipro.map (fun s => (e s).hom)).push _ = _
  unfold Sb.face
  rw [push_prodPi]
  congr 1
  funext s
  change (e s).sub _ = _
  split <;> simp

theorem head_iso_score (o : LinearOrder S) (s : S) :
    ((iso e).score F).head o s = (e s).score (F.head o s) := by
  apply Score.ext
  funext t
  simp only [Score.ge_head, IsoA.ge_score, Sb.head]
  rw [← iso_sub_face e, ← map_inf]
  change (proj Y s).push ((iso e).hom.push _) = (e s).hom.push _
  rw [← Mor.seq_push, ← Mor.seq_push, iso_hom, map_proj]

theorem support_iso_score (o : LinearOrder S) (s : S) :
    ((iso e).score F).support o s = F.support o s := by
  rw [Score.support, Score.support, (len C).iso (iso e), head_iso_score]
  simp [IsoA.score]

end OAI.NumberTheory.Langlands.bipro
