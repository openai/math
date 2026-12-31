module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tandem
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Balanced.Balance
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CostGap
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Neutral tapes and meal isomorphisms
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape

open Cuisine Filter
open scoped Ac Topology

variable {I : Type} {M : Machine I}
variable {s : Station I} {p : Lamps M} {a b : Batch M.N}

variable (bal : ∀ i, (p i).Balanced)
include bal

private lemma neutral_aux (f : Tape M a b) :
    f.Neutral s p ↔
      Tendsto (fun i => len _ (glow p a i) - (len _).rk (f.map p i)) s.U.f (𝓝 0) ∧
      Tendsto (fun i => len _ (glow p b i) - (len _).rk (f.map p i)) s.U.f (𝓝 0) := by
  unfold Neutral Thin
  have ker (i) : (p i).ν (f.map p i).ker.obj =
      len _ (glow p a i) - (len _).rk (f.map p i) := by
    rw [(bal i).value]
    exact eq_sub_of_add_eq ((len _).ker_add_rk _)
  have quot (i) : (p i).ν (f.map p i).range.quot =
      len _ (glow p b i) - (len _).rk (f.map p i) := by
    rw [(bal i).value]
    exact eq_sub_of_add_eq' ((len _).sb_add_quot _)
  simp only [ker, quot]

theorem Neutral.room {f : Tape M a b} (h : f.Neutral s p) :
    HasRoom s.U p a ↔ HasRoom s.U p b := by
  obtain ⟨u,v⟩ := (neutral_aux bal f).mp h
  constructor
  · rintro ⟨c,w⟩
    refine ⟨c + 1, ?_⟩
    filter_upwards [w, v.eventually (gt_mem_nhds zero_lt_one)] with i hi j
    have : (len _).rk (f.map p i) ≤ c := ((len _).rk_le_src _).trans hi
    exact (sub_lt_iff_lt_add'.mp j).le.trans (add_le_add_left this _)

  · rintro ⟨c,w⟩
    refine ⟨c + 1, ?_⟩
    filter_upwards [w, u.eventually (gt_mem_nhds zero_lt_one)] with i hi j
    have : (len _).rk (f.map p i) ≤ c := ((len _).rk_le_tgt _).trans hi
    exact (sub_lt_iff_lt_add'.mp j).le.trans (add_le_add_left this _)

omit bal in
private lemma same {u v : I → ℝ} {x y : ℝ} (U : UFrame I)
    (hx : Tendsto u U.f (𝓝 x)) (hy : Tendsto v U.f (𝓝 y)) :
    Tendsto (fun i => u i - v i) U.f (𝓝 0) ↔ y = x := by
  refine ⟨fun h => (sub_eq_zero.mp (tendsto_nhds_unique (hx.sub hy) h)).symm, ?_⟩
  rintro rfl
  simpa only [sub_self] using hx.sub hy

theorem neutral_iff_meal [Serre.Available.{0}]
    (ha : HasRoom s.U p a) (hb : HasRoom s.U p b) (f : Tape M a b) :
    f.Neutral s p ↔ (mealMap s.U p f).IsIso := by
  let P := plank s.U p
  let A := P.obj _ ha
  let B := P.obj _ hb
  let i := P.totalIso _ ha
  let j := P.totalIso _ hb
  have tr : P.Transfers _ _ := UFrame.ranked_transfers _ _
  have ra : Tendsto (fun t => len _ (glow p a t)) s.U.f (𝓝 (len _ A)) := tr A
  have rb : Tendsto (fun t => len _ (glow p b t)) s.U.f (𝓝 (len _ B)) := tr B

  have rk : Tendsto (fun t => (len _).rk (f.map p t)) s.U.f
      (𝓝 ((len _).rk (P.map A B (f.map p)))) := tr.rk A B _
  change _ ↔ (P.totalMap _ _ (f.map p)).IsIso
  have eq : (len _).rk (P.totalMap _ _ (f.map p)) =
      (len _).rk (P.map A B (f.map p)) := by
    rw [← (len _).rk_seq_monic _ j.hom_isIso.monic, P.totalMap_hom _ _ ha hb,
      (len _).rk_epic_seq i.hom_isIso.epic]
  rw [neutral_aux bal, same _ ra rk, same _ rb rk, (len_faithful _).isIso_iff,
      eq, (len _).iso i, (len _).iso j]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Tape
