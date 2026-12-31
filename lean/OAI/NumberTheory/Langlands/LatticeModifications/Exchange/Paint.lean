module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Watermark

/-!
# Paint existence

-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange
section
variable {A : Type} [CommRing A] {a b c d : A}

lemma assoc_unit (a : A) (h : IsUnit b) : Associated a (a * b) :=
  ⟨h.unit, rfl⟩

lemma assoc_one (h : IsUnit b) : Associated 1 b :=
  (one_mul b) ▸ assoc_unit 1 h

lemma assoc_regular (r : IsRegular a) (h : a ∣ b) (h' : b ∣ a) : Associated a b := by
  obtain ⟨s, rfl⟩ := h
  obtain ⟨t, ht⟩ := h'
  exact assoc_unit _ (isUnit_iff_exists_inv.mpr ⟨t, r.left (by
    beta_reduce; rw [mul_one, ← mul_assoc]; exact ht.symm)⟩)

lemma assoc_complement (h : Associated (a * b) (c * d)) (r : IsRegular a)
    (e : Associated a c) : Associated b d := by
  obtain ⟨u, hu⟩ := h.trans (e.symm.mul_right d)
  exact ⟨u, r.left (by rwa [mul_assoc] at hu)⟩

end

open AG
open _root_.WittVector (constantCoeff teichmuller)
open Gauge (matrix)
open Step

variable {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] [ZeroCast R p] [PerfectRing R p]
variable {n : ℕ} {E : Type} {x y : Step n E} {T : Tile p R} {d : Square n E (WittVector p R)}

local notation "W" => WittVector p R
local notation "c₀" => constantCoeff
local notation "τ" => teichmuller p
variable {u v : R}

omit [ZeroCast R p] [PerfectRing R p] in
lemma gamma_assoc (good : T.Good) : Associated (T.stain T.t) (T.rinse T.γ) := by
  rw [T.rinse_γ]
  exact assoc_unit _ (good.unit.map _)

lemma wet_pair (good : T.Good) (e : T.t = u * v) {D F}
    (h : T.rinse D * T.rinse F = T.rinse T.γ)
    (c : Ideal.span {T.t, c₀ D} = Ideal.span {u}) :
    Associated (T.stain u) (T.rinse D) ∧ Associated (T.stain v) (T.rinse F) := by
  have w := congrArg T.stain e
  rw [map_mul] at w
  have ru : IsRegular (T.stain u) := left_reg (w ▸ good.stain_t)
  have total := gamma_assoc good
  rw [← h] at total
  suffices j : Associated (T.stain u) (T.rinse D) from
    ⟨j, assoc_complement (w ▸ total) ru j⟩
  apply assoc_regular ru
  · rw [T.stain_def]
    apply Tile.lift_dvd
    · exact ⟨_, w⟩
    rw [c_teich, Ideal.span_pair_eq_span_right_iff_dvd.mpr ⟨_, e⟩, ← c]
    exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
  · rw [T.stain_def]
    apply Tile.lift_dvd ((dvd_mul_right ..).trans total.dvd')
    rw [c_teich, c]
    exact Ideal.subset_span rfl

lemma wet_single (hy : y.rank = 1) (good : T.Good) (hd : d.Valid x y T.γ T.α)
    (chart : Chart x y T d.g u v) (e : E) :
    Associated (T.stain (dye x y T.t u v e y.down))
      (T.rinse (y.block e y.down (d.K x T.γ)).det) := by
  by_cases he : e = y.factor
  · subst e
    obtain ⟨D, F, h, c, b⟩ := watermark hy good hd
    obtain ⟨ha, hb⟩ := wet_pair good chart.mul h (c.symm.trans chart.span)
    rw [b, dye]
    simp only [↓reduceIte]
    split
    · exact hb
    · exact ha
  · have : IsEmpty (y.BlockIdx e y.down) :=
      ⟨fun i => he ((blockPred_down_iff ..).mp i.2).1⟩
    simp [Matrix.det_isEmpty, dye, he]

omit [ZeroCast R p] [PerfectRing R p] in
lemma wet_det (good : T.Good) (e : E) :
    Associated (T.stain (T.t ^ Fintype.card (x.BlockIdx e true)))
      (T.rinse (d.K x T.γ e).det) := by
  have g (a : Gauge n E W) : IsUnit (T.rinse (matrix a e).det) :=
    ((Matrix.isUnit_iff_isUnit_det _).mp (a e).isUnit).map _
  rw [Square.K, Pi.mul_apply, Pi.mul_apply, Matrix.det_mul, Matrix.det_mul, x.det_shrink,
    map_mul, map_mul, map_pow, map_pow]
  apply (gamma_assoc good).pow_pow.trans
  apply Associated.trans _ (assoc_unit _ (g _))
  rw [mul_comm]; exact assoc_unit _ (g _)

omit [ZeroCast R p] [PerfectRing R p] in
lemma dye_total {t : R} (h : t = u * v) (e : E) (hi : Bool) (he : hi ≠ y.down)
    (hr : Fintype.card (x.BlockIdx e true) ≠ 0) :
    dye x y t u v e y.down * dye x y t u v e hi = t ^ Fintype.card (x.BlockIdx e true) := by
  by_cases f : e = y.factor
  · simp only [dye, ite_eq_left f, ↓reduceIte, ite_eq_right he, ite_eq_right hr]
    set r := Fintype.card (x.BlockIdx e true)
    conv_rhs =>
      rw [← Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hr), pow_succ]
    rw [h]
    split <;> ring
  · simp [dye, f, he]

theorem existsPaint : ExistsPaint := by
  intro p n E R _ _ _ _ x y hy T good d hd u v chart e hi
  have s := wet_single hy good hd chart e
  apply paint_of_assoc
  by_cases he : hi = y.down
  · subst hi; exact s
  have a := wet_det (d := d) (x := x) good e
  have det : T.rinse (d.K x T.γ e).det =
      T.rinse (y.block e y.down (d.K x T.γ)).det * T.rinse (y.block e hi (d.K x T.γ)).det := by
    rw [(hd.across good.reg_α).map_det e T.rinse_α]
    generalize y.down = b at he ⊢
    cases hi <;> cases b <;> first | rfl | exact mul_comm _ _ | contradiction

  rw [det] at a
  by_cases hr : Fintype.card (x.BlockIdx e true) = 0
  · rw [hr, pow_zero, map_one] at a
    have hz : dye x y T.t u v e hi = 1 := by simp [dye, hr, he]
    rw [hz, map_one]
    exact assoc_one (isUnit_of_mul_isUnit_right (a.isUnit_iff.mp isUnit_one))
  · rw [← dye_total chart.mul e hi he hr, map_mul] at a
    exact assoc_complement a (good.stain_dye chart.mul _ _) s

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
