/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Mass

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A}
def Link {I} (X Y : A.Land I) := ∀ c, Linked (X c) (Y c)

end Atlas
end

namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}
variable {I : NSA.Obj.{0}}
variable {X Y Z : z.Land p I}

@[internal] def Link (X Y : z.Land p I) := ★(Atlas.Link X Y)

lemma vol_nonneg (X Y : z.Land p I) : 0 ≤ z.vol X Y := by
  unfold vol
  rw [← heval_zero (z.cloud p)]
  exact eval_monoNative (f := fun _ => 0) (g := z.density X Y) _ (by standardize; exact ⟨_,fun _ => rfl⟩) (by standardize; exact ⟨_,fun _ => rfl⟩)
    (z.density_nonneg X Y)

lemma vol_add (link : z.Link X Z) (h : X ≤ Y) (k : Y ≤ Z) :
    z.vol X Y + z.vol Y Z = z.vol X Z := by
  unfold vol
  rw [← eval_addNative _ (f := z.density X Y) (g := z.density Y Z) (by standardize; exact ⟨_,fun _ => rfl⟩) (by standardize; exact ⟨_,fun _ => rfl⟩)]
  congr 1
  funext c
  unfold density
  rw [← add_div, ← add_div]
  congr 2
  standardize with link h k
  exact c.P.len_add (link c).1 (h c) (k c)

lemma vol_inf (X Y : z.Land p I) : z.vol (X ⊓ Y) Y = z.vol X Y := by
  unfold vol
  congr 1; funext c
  unfold density
  congr 2
  standardize
  exact congrArg (fun n : ℕ => Real.log n * c.P.factor) (rix_inf (X c) (Y c))

lemma vol_sup (X Y : z.Land p I) : z.vol X (X ⊔ Y) = z.vol X Y := by
  unfold vol
  congr 1; funext c
  unfold density
  congr 2
  standardize
  exact congrArg (fun n : ℕ => Real.log n * c.P.factor) (rix_sup (X c) (Y c))


lemma vol_zero (h : Y ≤ X) : z.vol X Y = 0 := by
  unfold vol
  rw [← heval_zero (z.cloud p)]
  congr 1; funext c
  standardize with h
  rw [Atlas.len,c.P.len_zero (h c),zero_div,zero_div]

variable {z}

lemma Link.mono {W : z.Land p I} (h : z.Link W Z) (l : W ≤ X) (u : Y ≤ Z) :
    z.vol X Y ≤ z.vol W Z := by
  unfold vol
  refine eval_monoNative (f := z.density X Y) (g := z.density W Z)
    _ (by standardize; exact ⟨_,fun _ => rfl⟩) (by standardize; exact ⟨_,fun _ => rfl⟩) (fun c => ?_)
  unfold density
  rw [div_le_div_iff_of_pos_right (by trop),div_le_div_iff_of_pos_right (by trop)]
  standardize with h l u
  exact c.P.len_le (h c).1 (l c) (u c)

variable [fin : HFinite I]

lemma link_ground (h : z.sea ≤ X) (l : X ≤ Y) (k : Y ≤ X ⊔ z.earth) : z.Link X Y := by
  standardize with fin h l k; let := fin
  intro c
  refine linked_of_le (l c) (rix_ne_zero ?_ le_rfl (k c))
  change rix (X c) (X c ⊔ _) ≠ 0
  rw [rix_sup]
  exact rix_ne_zero ((c.P.crate_link ..).lanes I).1 (h c) le_rfl


lemma link_rect : z.Link (p := p) (I := I) z.sea z.earth :=
  link_ground le_rfl Land.sea_earth le_sup_right

lemma vol_le (h : z.sea ≤ X) (k : Y ≤ X ⊔ z.earth) :
    z.vol X Y ≤ z.vol (I := I) (p := p) z.sea z.earth :=
  ((link_ground h le_sup_left le_rfl).mono le_rfl k).trans <|
    (z.vol_sup ..).le.trans (link_rect.mono h le_rfl)

lemma mod_vol (hp : z.Has p) (mi : z.G.Mod (z.multiple I))
    (h : z.sea ≤ X) (k : Y ≤ X ⊔ z.earth) : z.G.Mod (z.vol X Y) := by
  trop [vol_le h k, z.vol_all hp mi, z.vol_nonneg X Y]

omit [HFinite I] in
lemma vol_trim (l : X ≤ Y) (k : Y ≤ X ⊔ z.earth) :
    z.vol (X ⊓ z.earth) (Y ⊓ z.earth) = z.vol X Y := by
  rw [← inf_of_le_left l, inf_assoc, z.vol_inf, ← z.vol_sup X, inf_of_le_left l,
    inf_comm Y _, ← sup_inf_assoc_of_le _ l, inf_of_le_right k]

end Params
end OAI.NumberTheory.RankCircuits.Square
