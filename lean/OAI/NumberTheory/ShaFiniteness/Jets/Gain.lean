module
public import OAI.NumberTheory.ShaFiniteness.Jets.TransferBound

/-!
## Bounds on multiplication matrices from the disk norm
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits.EC Jet FF Classical

lemma flat_mem {ι R : Type*} [CommRing R] [Fintype ι] [DecidableEq ι] {k : ℕ}
    {S : Type*} [SetLike S R] [SubringClass S R] {s : S} {M : Matrix ι ι (Jet k R)}
    (h : ∀ x y, (M x y).Based s) (x y) :
    flat M x y ∈ s := by
  rw [flat_apply,toe_coeff]
  split
  · exact h _ _ _
  · exact zero_mem _

abbrev Leaf (d j k : ℕ) := Coord d j × Fin k

lemma card_leaf {d j k : ℕ} [NeZero d] : Fintype.card (Leaf d j k) = j*d^2*k := by
  rw [Fintype.card_prod, card_coord, Fintype.card_fin]

namespace Disk

variable {E : Geo} {w : World} {d j k : ℕ} [NeZero d] {P : Pt} {D : Disk E w}
  {A : Read E P (Jet k ℂ)} {B C M : ℝ} {f : FF E}

/-- A read at a point has gain `C` if it sends the unit ball of
disk-bounded functions into `C` in coefficient max norm.
Used even when the disk reductions have high residue degree. -/
structure Gain (D : Disk E w) (A : Read E P (Jet k ℂ)) (C : ℝ) : Prop where
  mem : P ∈ D
  one : 1 ≤ C
  le {B : ℝ} {f : FF E} : D.Holds f B → ∀ i, w.v (cf i (A.get f)) ≤ B * C

lemma Gain.mono (h : D.Gain A B) (hle : B ≤ C) : D.Gain A C :=
  ⟨h.mem, h.one.trans hle, fun hf i =>
    (h.le hf i).trans (mul_le_mul_of_nonneg_left hle hf.nonneg)⟩

lemma gain_constant (hp : P ∈ D) : D.Gain (Read.constantAt E P (Jet k ℂ)) 1 := by
  refine ⟨hp, le_rfl, ?_⟩
  intro B f hf i
  rw [Read.constantAt_get, Jet.algebraMap_eq, cf_con, mul_one]
  split
  · exact hf.le hp
  · rw [map_zero]; exact hf.nonneg

lemma Price.gain {L : Chart E P} (h : D.Price L C) (hc : 1 ≤ C) :
    D.Gain (L.jet k) (C ^ k) :=
  ⟨h.mem, one_le_pow₀ hc, fun hf i =>
    (hf.cauchy h i).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hc i.isLt.le) hf.nonneg)⟩

omit [NeZero d] in
lemma Gain.obs (h : D.half.Gain A C) (ht : D.Tiny) (hm : E.slack w ^ 14 / D.r ≤ M)
    (x : Coord d j) (hf : D.Holds (shift x.1.val f) B) (i) :
    w.v (cf i (A.obs d j f x)) ≤ B * M ^ j * C := by
  rw [Read.obs, A.cf_move (hf.reg (D.half_sub _ h.mem))]
  have ha : 1 ≤ E.slack w ^ 14 / D.r := by mist only [D.pos,D.le_one]
  apply h.le
  exact (hf.moving ht _).mono (mul_le_mul_of_nonneg_left
    (pow_raise (one_pos.trans_le ha).le hm (ha.trans hm) x.2.isLt.le) hf.nonneg)

lemma Gain.mult (h : D.half.Gain A C) (ht : D.Tiny) (hm : E.slack w ^ 14 / D.r ≤ M)
    (x y : Leaf d j k)
    (hf : D.Holds (shift x.1.1.val f) B ∨ D.Holds (shift y.1.1.val f) B) :
    w.v (flat (A.mult d j f) x y) ≤ B * M ^ j * C := by
  have hB := hf.elim Holds.nonneg Holds.nonneg
  have h0 : w.v 0 ≤ B * M ^ j * C := by
    rw [map_zero]
    exact mul_nonneg (mul_nonneg hB (pow_nonneg (by mist only [hm,D.pos]) _))
      (zero_le_one.trans h.one)
  rw [flat_coeff, Read.mult_apply]
  split
  · split
    · next he =>
        apply h.obs ht hm
        rw [← he.1] at hf
        exact or_self_iff.mp hf
    · rw [map_zero]; exact h0
  · exact h0

end Disk
end OAI.NumberTheory.ShaFiniteness.Jets
