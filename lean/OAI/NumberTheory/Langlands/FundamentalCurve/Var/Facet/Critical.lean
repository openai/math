module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet.Run

/-!
# Tiled critical exit
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet

open MatrixVolume.Process Filter
open scoped Ac

variable {M : ModeAlg} {N : Ac.{0}} {P : Palette N}
variable [Tensor N] [Abel N] [Measured N]
variable {L : Meter M P} {S : Scene P} (l : L.Sound S)
variable {A : Shape} {m : Machine P}

omit [Tensor N] [Abel N] [Measured N] in
lemma static_take {c : Loom P m.A} (hm : L.static m)
    (hc : ∀ i, L.Static (c.lab i).stamp) : L.static (m.take c)
  | .inl i => hm i
  | .inr i => hc i

include l in
lemma static_spread {c : Loom P A} (hc : L.AllSpread c) (i) :
    L.Static (c.lab i).stamp := (l.isSpread (hc i)).2.2

include l in
lemma static_green (hm : L.Green m) : L.static m :=
  static_spread l hm.spread

lemma len_eval [TensorMeasured N] (A : Shape) (X : A.pos → N) :
    len N (A.eval X) = ∏ i, len N (X i) := by
  induction A with
  | one => simp
  | leaf => rw [Fintype.prod_unique]
  | pair _ _ h g =>
    rw [Fintype.prod_sum_type, ← h (fun i => X (Sum.inl i)), ← g (fun i => X (Sum.inr i))]
    exact len_tObj _ _

lemma len_batch [TensorMeasured N] (L : Meter M P) (c : Loom P A) (u) :
    len N (L.batch c u).code = ∏ i, len N (L.check (c.lab i).stamp (u i)).code :=
  len_eval ..

variable {ι : Type} [Fintype ι]
abbrev order (ι : Type) [Fintype ι] := (Fintype.equivFin ι).symm

def fastPaid (ι : Type) [Fintype ι] (B) :
    PaidSlots (Fintype.card ι) false B ≃ ι :=
  (Equiv.prodUnique _ (Fin 1)).trans (order ι)

include l in
lemma ready_tile [MatrixVolume.MixedTheorem] (b : ι → Bool)
    {r : M.Sq Unit} (hr : M.PD r) {η} (hη : 0 < η) :
    ∀ᶠ B in atTop,
      Ready L (M.tile ι r) b (order ι).toEmbedding r η B :=
  ready l (hr.tile _) b _ hr
    (by rw [hr.inv_tile ι, M.tile_submatrix _ (order ι).toEmbedding.injective]) hη

def fast (ι : Type) (B) : Slots (fun _ : ι => false) B ≃ ι where
  toFun x := x.1
  invFun i := ⟨i,(0 : Fin 1)⟩
  left_inv _ := copies_ext rfl (congrArg Fin.val (Subsingleton.elim (α := Fin 1) _ _))
  right_inv _ := rfl

set_option backward.isDefEq.respectTransparency.types false in
omit [Fintype ι] in
lemma buds_fast {d : ℕ} (D : MatrixVolume.Sq d ι) (B) :
    D.submatrix (fast ι B) (fast ι B) =
      MatrixVolume.buds (MatrixVolume.counts (fun _ => false) B) D := by
  classical
  ext i j : 1
  have he : i.1 = j.1 ↔ i = j := (fast ι B).injective.eq_iff
  simp [he, fast, MatrixVolume.buds, Matrix.one_apply, MatrixVolume.counts]

open Topology
include l
variable [TensorMeasured N] [MatrixVolume.MixedTheorem]

lemma critical {c : Loom P m.A} {r : M.Sq Unit}
    (hm : L.Green m) (hc : L.AllSpread c) (hr : Ripe M r)
    (hti : M.resp (L.cov m) (L.queries c) = M.tile _ r) :
    L.defect S m c (fun _ => .inl r) = 0 ∧
    len N (L.batch c (fun _ => .inl r)).code = L.fare c (L.cov m) := by
  refine ⟨le_antisymm ?_ ((len N).sb_nonneg _), ?_⟩
  · suffices hh : ∀ η : ℝ, 0 < η →
        L.defect S m c (fun _ => .inl r) ≤ η * S.total m * L.bonuses c by
      have ht : Tendsto (fun x : ℝ => x) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa only [zero_mul] using ge_of_tendsto
        ((ht.mul_const (S.total m)).mul_const (L.bonuses c))
        (eventually_nhdsWithin_of_forall hh)
    intro η hη
    obtain ⟨B,h⟩ := (ready_tile l (fun _ : c.pos => false) hr.1 hη).exists
    have hs := static_take (static_green l hm) (static_spread l hc)
    exact (run l h hm c (fast _ B) (fun _ => hc _)
      (by rw [over_spread l hc, hti, buds_fast])
      (.refl (m.take c)) hs false (fun _ => rfl) (fastPaid _ B)
      (fun _ _ _ _ => rfl) (fun _ => .inl r) (fun _ _ => rfl)
      (fun i => ⟨hc i,hr⟩)).2
  · rw [fare_spread l hc (hti.symm ▸ hr.1.tile _), hti, hr.1.det_tile _, len_batch]
    have he (i) : len N (L.check (c.lab i).stamp (.inl r)).code =
        M.det r * L.bonus (c.lab i).stamp :=
      l.split (hc i) hr
    simp only [he, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    exact mul_comm ..

end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Facet
