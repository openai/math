module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Glaze
public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Wagers

/-!
# Combination in the rank wager

Every coefficient from the common integers has the same image in the
two horizontal evaluations. Thus we can combine chords (tags) so as to
get the polynomial combination on both sides. It lands in image panes,
and on the chosen side is a mixer on mask profiles, hitting that pane.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Period

open OpMat PageMatrix

variable {R : Type} [Ring R] {r : Run} {M : ℕ → Type}

namespace RankWager

variable (w : RankWager r)

/-- Stamps for coefficients. -/
def tags (M : ℕ → Type) : r.Mime M :=
  fun k => r.kit.coef false fun _ _ => r.P.first.codec.int (w.c k)

/-- Cokernel rows to recover. -/
def J := (r.P.sheet (!w.b)).co \ w.I (!w.b)

theorem J_sub : w.J ⊆ (r.P.sheet (!w.b)).co := Finset.sdiff_subset

def bands (b : Bool) := if b = w.b then w.I b else w.J

/-- Keep image on one side and cokernel on the other. -/
def crop := r.rowsCrop w.bands

/-- Then keep only cokernel on the other side. -/
def tailCrop := r.bankCrop (!w.b) w.J

variable (p : Postal r.kit M R)

theorem panel_image : p.panel w.crop w.b = pane (w.I w.b) 1 := by
  simp [crop, p.panel_rows, bands]

theorem panel_cokernel : p.panel w.crop (!w.b) = pane w.J 1 := by
  have h : (!w.b) ≠ w.b := by cases w.b <;> decide
  simp [crop, p.panel_rows, bands, h]

theorem tail_crop :
    p.crop w.tailCrop * p.crop w.crop =
      box (r.C.out (!w.b)) (pane w.J p.fringe) := by
  rw [tailCrop, p.crop_bank, Postal.crop, Canvas.box_sides, w.panel_cokernel,
    (pane_idem _ .one).eq, Postal.fringe, p.hi_rank w.rank]

variable {p} (z : Glaze p)

local notation "ι" => inc (R := R)
local notation "π" => prj (R := R)

def F (b) : BoxMat r.C.d (z.l b).A :=
  (z.l b).dry.mapMatrix ((r.P.sheet b).combine w.c)

def L (b : Bool) : Matrix r.C.Ax r.C.Ax R := (z.l b).mixer (w.F z b * z.U b)

theorem plain (b) : Plain p.proj (w.L z b) := by
  apply (z.l b).mixer_plain
  rw [map_mul]
  exact ((z.l b).dry_plain _).mul (z.good b).plain

theorem hits (b) : Hits (w.L z b) (pane (w.I b) 1) :=
  (z.l b).mixer_hits _ (w.fills b) (z.good b).unit

private def coeff (b) (k : r.C.Tags) : (z.l b).A :=
  (z.l b).dry ((r.P.sheet b).codec.int (w.c k))

private theorem coeff_ev (b k) :
    (z.l b).ev (w.coeff z b k) = p.ev (w.tags M k) := by
  change (z.l b).ev ((z.l b).base _) = _
  rw [Liquid.compat]
  exact p.match_coef b false _

private theorem F_eq (b) :
    w.F z b = ∑ k, w.coeff z b k • (z.l b).jump k := by
  rw [F, Sheet.combine, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Liquid.jump_rank _ w.rank k]
  ext1
  exact map_mul (z.l b).dry _ _

theorem combine (g b) :
    π (r.C.out b) * (z.song g * p.noteCol (w.tags M)) =
      w.L z b * p.motif (r.pose b g) := by
  rw [L, ← Liquid.stroke_mix, F_eq, Matrix.sum_mul, Matrix.sum_mul,
    Liquid.stroke_sum, ← Matrix.mul_assoc, ← sum_through]
  refine Finset.sum_congr rfl fun k _ => ?_
  have coef : π (cell k) * p.noteCol (w.tags M) = knob (p.ev (w.tags M k)) := by
    ext
    rw [prj_cell_mul, knob_apply]
    rfl
  rw [Matrix.mul_assoc (π _) (z.song _) (ι _), z.song_cell,
    Glaze.chord, p.cap_rank w.rank, map_one, Matrix.mul_one,
    coef, Matrix.smul_mul, Matrix.smul_mul, Liquid.stroke_smul, coeff_ev]

theorem combine_crop (g) :
    p.crop w.crop * z.song g * p.noteCol (w.tags M) =
      ι (r.C.out w.b) * (w.L z w.b * p.motif (r.pose w.b g)) := by
  rw [Matrix.mul_assoc]
  apply r.C.out_lr w.b
  · rw [p.crop_mul, w.combine, w.panel_image, ← Matrix.mul_assoc, (w.hits z _).left,
      prj_inc_assoc]
  · have hd : Disjoint w.J (w.I (!w.b)) := disjoint_sdiff_self_left
    have ho := pane_disjoint (u := (1 : R)) hd .one .one
    have ha := r.C.apart_out (show (!w.b) ≠ w.b by cases w.b <;> decide)
    rw [p.crop_mul, w.combine, w.panel_cokernel, ha.prj_inc_assoc,
      ← Matrix.mul_assoc, ← (w.hits z (!w.b)).left,
      ← Matrix.mul_assoc, ho.mul, Matrix.zero_mul, Matrix.zero_mul]

end RankWager

end OAI.NumberTheory.Langlands.WeightMonodromy.Period
