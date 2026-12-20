module

public import OAI.NumberTheory.ShaFiniteness.Arch.Offset
public import OAI.NumberTheory.ShaFiniteness.Direct.Metric
public import OAI.NumberTheory.ShaFiniteness.Direct.WarpAPI

/-!
# High-order floor for the long (Fekete) jets

For path comparison we need a floor on the score, supported at
high Fekete jet orders. We may clip the floor from below: this is
convenient geometrically, and harmless for the total-degree
property since we also have triangularity on probe jets.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets

open OAI.NumberTheory.RankCircuits NSA EC Param Stage OAI.NumberTheory.HeckeWeil.AR

section
variable (N : ℕ)

def ledge : Option (Fin N) → ℝ
  | none => -C0
  | some i => max (-C0) (C0 + tilt N i)

lemma ledge_bounds (a) : -C0 ≤ ledge N a ∧ ledge N a ≤ C0 := by
  cases a with
  | none => exact ⟨le_rfl, by rw [ledge]; money⟩
  | some i => exact ⟨le_max_left .., max_le (by money) (by linarith [tilt_nonpos i])⟩

@[money_unfold] def skid := 2 * (r0 / N)

variable [NeZero N] {j k : ℕ}

omit [NeZero N] in
lemma skid_nonneg : 0 ≤ skid N := by
  unfold skid r0 C0; positivity

def ledgeBin (k : ℕ) (i : Fin j) : Option (Fin N) :=
  if h : j - i.val < k then some (bucketStd N k ⟨_, h⟩) else none

private lemma grade_approx (i : Fin j) (p : Fin k) :
    let a := C0 - r0 * (↑(j - i.val + p.val : ℕ) / k)
    let b := tilt N (bucketStd N k p)
    a ≤ ledge N (ledgeBin N k i) + b ∧
      ledge N (ledgeBin N k i) + b ≤ max (-C0 + b) (a + skid N) := by
  have hb := bucketStd_tilt_bounds N p
  rw [mul_div_assoc] at hb
  dsimp only
  rw [Nat.cast_add, ledgeBin, add_div]
  split
  · rename_i h
    rw [ledge, ← max_add_add_right]
    have hi := bucketStd_tilt_bounds N (⟨_, h⟩ : Fin k)
    dsimp at hi
    rw [mul_div_assoc] at hi
    refine ⟨le_max_of_le_right ?_, max_le_max_left _ ?_⟩
    · linarith
    · unfold skid; linarith
  · rename_i h
    have hi : r0 ≤ r0 * (↑(j - i.val : ℕ) / k) :=
      le_mul_of_one_le_right (by money)
        ((one_le_div (by exact_mod_cast Fin.pos p : 0 < (k : ℝ))).mpr (by
          exact_mod_cast le_of_not_gt h))
    rw [ledge]
    exact ⟨by linarith only [hb.1, hi, show 2*C0 ≤ r0 from by money], le_max_left ..⟩


private lemma total_bound (i i' : Fin j) (p p' : Fin k) (hp : p'.val ≤ p.val)
    (h : i.val + p'.val ≤ i'.val + p.val) :
    ledge N (ledgeBin N k i) + tilt N (bucketStd N k p) ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  refine (grade_approx N i p).2.trans (max_le ?_ (add_le_add_left ?_ _))
  · exact (add_le_add (ledge_bounds N _).1
      (tilt_strictAnti.antitone (bucketStd_mono hp))).trans (le_add_of_nonneg_right (skid_nonneg N))
  · refine le_trans ?_ (grade_approx N i' p').1
    have : 0 ≤ r0 := by money
    gcongr C0 - r0 * (?_ / _)
    exact_mod_cast show j - i'.val + p'.val ≤ j - i.val + p.val by omega

private lemma overflow_bound (i' : Fin j) (p p' : Fin k)
    (h : j + p'.val ≤ i'.val + p.val) :
    tilt N (bucketStd N k p) + C0 ≤
      ledge N (ledgeBin N k i') + tilt N (bucketStd N k p') + skid N := by
  have e := (bucketStd_tilt_bounds N p).2
  rw [mul_div_assoc] at e
  refine le_trans ?_ (add_le_add_left (grade_approx N i' p').1 _)
  have : 0 ≤ r0 := by money
  have : r0 * (↑(j - i'.val + p'.val : ℕ) / k) ≤ r0 * (p.val / k) := by gcongr; omega
  unfold skid; linarith [show 0 ≤ r0 / (N : ℝ) by positivity]

section

variable [FlagTheory.{1}] {D : Script} {S : Square D}
    (t : Tape S) [t.Register] {α β : Type} [Fintype α] [Fintype β]

private lemma offset_eq {b : D.S ⟶ᵢ fixed α} {c : D.S ⟶ᵢ fixed β}
    {s : α → ℝ} {r : β → ℝ} (h : ∀ x : D.S, ★(s (b x) = r (c x))) :
    t.offset b s = t.offset c r := by
  refine dist_le_zero.mp (t.dist_offset_le le_rfl ?_)
  standardize with h
  intro x
  rw [h, sub_self, abs_zero]

private lemma offset_add (b : D.S ⟶ᵢ fixed α) (s r : α → ℝ) :
    cadd (t.offset b s) (t.offset b r) = t.offset b (fun i => s i + r i) := by
  let B := t.blocks b
  refine ((B.fits_flag s).cadd (B.fits_flag r)).ext_restr (B.fits_flag _) (fun i => ?_)
  erw [(B.fits_flag s).restr_cadd (B.fits_flag r), B.restr_flag, B.restr_flag, B.restr_flag]
  rw [cadd_anchor, anchor, shift_shift]; rfl

end

end

open Pas

@[internal] def ledgeBins (N : ℕ) [NeZero N] (j k : ℕˢ) :
    HFin j ⟶ᵢ fixed (Option (Fin N)) :=
  ★(ledgeBin N k)

@[internal] def pairBins {S : NSA.Obj.{0}} {α β : Type}
    (b : S ⟶ᵢ fixed α) (c : S ⟶ᵢ fixed β) : S ⟶ᵢ fixed (α × β) :=
  ★(fun x => (b x, c x))

variable {E : Geo} {u : Param} {D : ActData E u} {s : ℝ}

namespace Workshop

variable [FlagTheory.{1}] (W : Workshop D s)
    {S : Square D.script} (t : Tape S) [t.Register] (N : ℕ) [NeZero N]

def bins : D.S ⟶ᵢ fixed (Option (Fin N)) :=
  icomp (ledgeBins N _ (u.k D.n s)) (hpGet W.fl)

def shelf : F t.Cut := t.offset (W.bins N) (ledge N)

lemma shelf_cap : InCap (-C0) C0 (W.shelf t N) :=
  (t.blocks (W.bins N)).mix_cap fun i =>
    ⟨anchor_mono (ledge_bounds N i).1, anchor_mono (ledge_bounds N i).2⟩

def rail := cadd (W.shelf t N) (W.offset t N)

lemma rail_eq : W.rail t N =
    t.offset (pairBins (W.bins N) (W.label N)) (fun i => ledge N i.1 + tilt N i.2) := by
  rw [rail, shelf, offset, ← offset_add t (pairBins (W.bins N) (W.label N))
     (fun i => ledge N i.1) (fun i => tilt N i.2)]
  congr 1 <;> apply offset_eq
  all_goals
    generalize W.bins N = b
    generalize W.label N = c
    standardize
    intro; rfl

variable {W} {f : D.script.R}

lemma send_rail (hf : f.Rat D.n) (ht : Tri W f) (hh : Total W f) (a : ℝ) :
    (t.act f).map (cut (W.rail t N) a) ≤ cut (W.rail t N) (a - skid N) := by
  rw [rail_eq]
  unfold Tape.offset
  rw [Blocks.cut_flag, Blocks.cut_flag]
  refine t.specAction.map_blocks_mask hf fun x y g he => ?_
  have h := hh x y g he
  have k := ht x y g he
  unfold bins label
  generalize W.fl = p at h ⊢
  generalize W.probe = q at h k ⊢
  revert h k
  standardize
  intro h k hy
  exact sub_le_iff_le_add.mpr (le_trans hy (total_bound N _ _ _ _ k h))

lemma send_overflow (hf : f.Rat D.n) (hh : Overflow W f) (a : ℝ) :
    (t.act f).map (cut (shift (W.offset t N) C0) a) ≤ cut (W.rail t N) (a - skid N) := by
  rw [rail_eq, cut_shift]
  unfold offset Tape.offset
  rw [Blocks.cut_flag, Blocks.cut_flag]
  refine t.specAction.map_blocks_mask hf fun x y g he => ?_
  have h := hh x y g he
  unfold bins label
  generalize W.fl = p at h ⊢
  generalize W.probe = q at h ⊢
  revert h
  standardize
  intro h hy
  exact sub_le_iff_le_add.mpr ((sub_le_iff_le_add.mp hy).trans (overflow_bound N _ _ _ h))

lemma stable_shelf (hf : f.Rat D.n)
    (hd : ∀ x y g, f.coeff x y g ≠ 0 → W.fl x = W.fl y) (a : ℝ) :
    t.Stable f (cut (W.shelf t N) a) := by
  refine t.specAction.stable_flag hf (fun x y g he => ?_) a
  have h := hd x y g he
  unfold bins
  generalize W.fl = p at h ⊢
  standardize with h
  simp [h]

lemma warp_rail (hf : f.Rat D.n) (ht : Tri W f)
    (hd : ∀ x y g, f.coeff x y g ≠ 0 → W.fl x = W.fl y) :
    warp (t.act f) (W.rail t N) = W.rail t N := by
  rw [rail, warp_cadd, ht.offset hf, warp_eq (stable_shelf t N hf hd)]

end Workshop
end OAI.NumberTheory.ShaFiniteness.Jets
