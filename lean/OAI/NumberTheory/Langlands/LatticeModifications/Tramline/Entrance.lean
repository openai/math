module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tramline.Service
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Avenue

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Quiet

/-!
# Width permissions at bays

Use for the grid issuance at a Walk vertex:
`permit` at either Bare system with the soundness hypothesis there.
Also `through` for scaling along interior directions.
See G.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tramline
open DG Emission Supply PIT Pair Pair.Illum Exchange.Borealis
open Cuisine Tide Lab Filter

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {F : Face} {p : Bay F}

theorem dimension (h : p.Sound) (k : ℕ) :
    F.light (fun _ => k) = k := by simp [Face.light, h.slots]

/-- In the one-slot case. -/
lemma white_of_nonneg (h : p.Sound) {v : F → ℚ}
    (vn : 0 ≤ v) (vp : ∃ i, 0 < v i) :
    F.White (F.extend v) := by
  refine ⟨F.supports_extend _, Face.extend_nonneg vn, ?_⟩
  obtain ⟨i, hi⟩ := vp
  have si : i.val.1 ∈ F.slots := Finset.mem_image_of_mem _ i.property
  intro j sj
  have : j = i.val.1 := by
    rw [h.slots, Finset.mem_singleton] at sj si
    exact sj.trans si.symm
  rw [this]
  exact ⟨i.val.2, by simpa using hi⟩

variable {r : Ray F}

/-- Validity from nominality. -/
lemma valid_of_nominal {C : TriCat} {P : (orthant F).Chart C}
    {ν : Type} {f : (F → ℝ) →ₗ[ℝ] ν → ℝ} (nom : P.Nominal f)
    (v : F.White (F.extend r.v)) (w : ∀ i, 0 < r.w i)
    (eq : f r.w = f (qr r.v)) :
    r.Valid P :=
  ⟨v, w, nom (by rw [map_sub, eq, sub_self])⟩

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {m : f.records I} {c : Seal.Mode}
variable (x : Bare e F m c p.Wide)

theorem permit (h : p.Sound) {A q : ℚ} (v : r.Valid x.O.venue.P) (pos : 0 < A)
    (left : 0 ≤ r.width A q) (hub : p.bound < r.width A q ⟨_, h.mem⟩) :
    Permit x r A q := by
  have b := bay_wide h (F.supports_extend _) (Face.extend_nonneg left)
    (by rwa [Face.extend_apply, dite_eq_left h.mem])
  exact ⟨v, pos, b.1, b⟩

/-- At all sufficiently large rational scales. -/
theorem permit_eventually (h : p.Sound) (v : r.Valid x.O.venue.P)
    (toll : 0 ≤ r.toll) (hub : 0 < r.v ⟨_, h.mem⟩)
    {q : ℚ} (hq : 0 < q) :
    ∀ᶠ A in atTop, Permit x r A q := by
  let i : F := ⟨_, h.mem⟩
  have qp : 0 < (q : ℝ) := by positivity
  have vp : (0 : ℝ) < r.v i := Rat.cast_pos.mpr hub
  obtain ⟨k, hk⟩ := exists_rat_gt (p.bound / q / r.v i)
  filter_upwards [eventually_gt_atTop (0 : ℚ), eventually_ge_atTop k] with A pos hi
  refine permit x h v pos (fun j => ?_) ?_
  · have n : 0 ≤ r.v j := by simpa using v.white.nonneg j
    exact add_nonneg (toll j) (mul_nonneg hq.le (mul_nonneg pos.le n))
  change p.bound < (↑(r.toll i + q * (A * r.v i)) : ℝ)
  push_cast
  exact lt_add_of_nonneg_of_lt (Rat.cast_nonneg.mpr (toll i)) <|
    (div_lt_iff₀' qp).mp <| (div_lt_iff₀ vp).mp <| hk.trans_le <| Rat.cast_le.mpr hi

/-- In particular on any interior direction. -/
theorem through (h : p.Sound) {v : F → ℚ} (pos : ∀ i, 0 < v i)
    {q : ℚ} (hq : 0 < q) :
    ∀ᶠ A in atTop, Permit x ⟨0, v, qr v⟩ A q := by
  refine permit_eventually x h ?_ le_rfl (pos _) hq
  exact ⟨white_of_nonneg h (fun i => (pos i).le) ⟨⟨_, h.mem⟩, pos _⟩,
    fun i => Rat.cast_pos.mpr (pos i), by
      simpa [Chart.Silent] using Chart.quiet_zero (L := orthant F) x.O.venue.P⟩

section
-- Live records on the grid (here even without the bay).
variable {wide : Qty → Prop} {y : Bare e F m c wide} {A q : ℚ}
variable {d k : ℕ}

theorem Ready.live (b : Ready y d) (h : Permit y r A q) (t : Line y r A q k)
    (u : Mesh k) (j : u.p.Point) (i : F) (toll : 0 ≤ r.toll i)
    {a z : ℚ} (ap : 0 ≤ a) (zp : 0 ≤ z) (fee : z ≤ (a * q * r.v i) * A) :
    XP.Live F a ((b.board h t u).tile j).w z := by
  let e := (b.board h t u).tile j
  have w : F.White e.w := e.ok.live
  have v : 0 ≤ r.v i := by simpa using h.valid.white.nonneg i
  refine ⟨w, zp, fee.trans ?_⟩
  calc
    _ = a * (q * (A * r.v i)) := by ring
    _ ≤ a * e.w i := by
      unfold e
      rw [b.width, F.extend_val]
      exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_of_le toll <|
        mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_right (u.p.grade_nonneg j)) (mul_nonneg h.pos.le v)) ap
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => w.nonneg i) i.property) ap

end
end OAI.NumberTheory.Langlands.LatticeModifications.Tramline
