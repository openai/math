/- Changed for OAI.NumberTheory.EllipticRank: geometric layer Station→Params -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Planes
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Cross

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

/-- Rectangle denominator, horizontal and vertical principal generators. -/
@[internal] def wall (j r : ℕˢ) : z.soil p :=
  z.ballast j ◃ z.earth ⊔ z.stroke r ◃ z.earth

lemma wall_8 (j) : z.wall j 8 = z.crates (p := p) j :=
  (z.crates_formula j).symm

lemma wall_sea : z.wall (p := p) (z.countMaster p) 8 = z.sea := by
  rw [wall_8,crates_master]

lemma wall_anti {i j r s} (l : i ≤ j) (u : r ≤ s) :
    z.wall (p := p) j s ≤ z.wall i r :=
  sup_le_sup (z.ballast_anti (by standardize with l; exact_mod_cast l) _) (z.stroke_anti u _)

lemma sea_wall {j r} (l : j ≤ z.countMaster p) (u : r ≤ 8) :
    z.sea ≤ z.wall (p := p) j r := by
  rw [← z.wall_sea]; exact z.wall_anti l u

lemma wall_earth (j r) : z.wall (p := p) j r ≤ z.earth :=
  sup_le (z.ballast_le_nat ..) (z.gust_le ..)

lemma wall_cross (j r s) :
    z.wall j (r+s) ⊓ (z.stroke r ◃ z.earth) =
      z.stroke r ◃ z.wall (p := p) j s := by
  astd; funext c
  simp only [lane_reduce,zpow_natCast,add_mul]
  exact c.P.crate_cross ..

lemma wall_2 (j) :
    z.wall j 8 ⊔ (z.stroke 2 ◃ z.earth) = z.wall (p := p) j 2 := by
  rw [wall,sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]; rfl

lemma wall_6 (j) :
    z.wall j 8 ⊔ (z.stroke 4 ◃ z.wall j 2) = z.wall (p := p) j 6 := by
  rw [wall,wall, Wind.sup, ← Wind.mul _ (z.stroke 2), ← z.stroke_add,
    ← sup_assoc, sup_of_le_left ((z.gust_le ..).trans le_sup_left),
    sup_assoc,sup_of_le_right (z.stroke_anti (by norm_num) _)]
  norm_num; rfl

/-- Move from the zero line to the start of the film strip. -/
@[internal] def raise (K : z.soil p) : z.soil p := z.sea ⊔ (z.stroke 2 ◃ K)

lemma raise_mono : Monotone (z.raise (p := p)) :=
  fun _ _ l => sup_le_sup le_rfl ((z.stroke 2).mono l)

lemma raise_earth : z.raise (p := p) z.earth = z.wall (z.countMaster p) 2 := by
  rw [raise,← z.wall_sea,z.wall_2]

lemma cross_6 {j} (l : j ≤ z.countMaster p) :
    z.wall j 6 ⊓ z.raise z.earth = z.raise (p := p) (z.wall j 4) := by
  rw [raise,inf_comm,sup_inf_assoc_of_le _ (z.sea_wall l (by norm_num)),inf_comm,
    show (6:ℕˢ) = 2+4 by norm_num, z.wall_cross]
  rfl

end Params
end OAI.NumberTheory.RankCircuits.Square
