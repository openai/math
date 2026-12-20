/- Changed for OAI.NumberTheory.EllipticRank: fair boat, sparse, mass scaling -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Engine.Dye

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth

open NumberField WPrism
set_option synthInstance.maxSize 4096

open HX DeskTheory
section

variable {k₀ : StationField} {p : Nat.Primes} {n : ℕ} {b : ℝ}

namespace Atlas
variable (A : Atlas k₀ p n b)

variable {A} {I : Type}

def left : A.Rod (I ⊕ I) I := fun _ => {
  toFun := fun x => x ∘ Sum.inl
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
}

def right : A.Rod (I ⊕ I) I := fun _ => {
  toFun := fun x => x ∘ Sum.inr
  map_add' := fun _ _ => rfl
  map_smul' := fun _ _ => rfl
}

end Atlas
end

namespace Boat
open Params
set_option linter.unusedSectionVars false
variable [PrismAPI] (z : Boat) [Fair z] {p : HPrime}
variable {c : z.Cell p}

@[internal] def left : z.Rod p z.twin z.L := ★(Atlas.left)

@[simp] lemma left_zip (x y : z.yarn c) : z.left.hit (z.zip x y) = x := by standardize; rfl

lemma left_sea : (z.left (p := p)).Sends z.sea z.sea := by
  standardize; exact fun _ _ h => mem_lanes.mpr (fun i => mem_lanes.mp h (.inl i))
lemma left_earth : (z.left (p := p)).Sends z.earth z.earth := by
  standardize; exact fun _ _ h => mem_lanes.mpr (fun i => mem_lanes.mp h (.inl i))

@[internal] def right : z.Rod p z.twin z.L := ★(Atlas.right)

@[simp] lemma right_zip (x y : z.yarn c) : z.right.hit (z.zip x y) = y := by standardize; rfl

lemma right_sea : (z.right (p := p)).Sends z.sea z.sea := by
  standardize; exact fun _ _ h => mem_lanes.mpr (fun i => mem_lanes.mp h (.inr i))
lemma right_earth : (z.right (p := p)).Sends z.earth z.earth := by
  standardize; exact fun _ _ h => mem_lanes.mpr (fun i => mem_lanes.mp h (.inr i))

lemma zip_earth {x y : z.yarn c} (h : x ∈ₗ z.earth) (k : y ∈ₗ z.earth) :
    z.zip x y ∈ₗ z.earth := by
  standardize with h k
  rw [Atlas.landHas,Atlas.earth,mem_lanes]
  rintro (i|j)
  · exact mem_lanes.mp h i
  · exact mem_lanes.mp k j

variable {X : z.ground p}

open Filter

lemma proj_ker (hp : z.Has p) (low : z.sea ≤ X) :
    (z.hotPair X).ker (Knobs.fst ..) ≤ z.hotPair (z.left.pull z.sea ⊓ X) := by
  intro o u hu
  obtain ⟨h,e⟩ := Zone.mem_ker.mp hu
  obtain ⟨m,n⟩ := Zone.mem_prod.mp (z.hotPair_le _ h)
  rw [← Pin.eta (z := u)] at h ⊢
  rw [z.pair_color_iff hp low m n] at h
  rw [z.pair_color_iff hp (le_inf z.left_sea.pull low) m n]
  filter_upwards [h,z.color_zero (o := o) hp] with ω hx zero
  simp [hx]
  rwa [show u.fst = 0 from e]

lemma project (hp : z.Has p) (low : z.sea ≤ X)
    {L : z.soil p} (l : z.sea ≤ L)
    (full : z.left.send (X ⊓ z.earth) = L ⊓ z.earth) :
    (z.hotPair X).image (Knobs.fst ..) = z.hot L := by
  apply Zone.eq_of_le_of_dim_ge
  · intro o x hx
    obtain ⟨u,h,rfl⟩ := Zone.mem_image.mp hx
    obtain ⟨m,n⟩ := Zone.mem_prod.mp (z.hotPair_le _ h)
    rw [act_fst,z.color_iff hp l m]
    rw [← Pin.eta (z := u),z.pair_color_iff hp low m n] at h
    filter_upwards [h] with ω h
    have t := z.left.into _ (Land.holds_inf.mpr
      ⟨h,z.zip_earth (z.color_earth ..) (z.color_earth ..)⟩)
    rw [full,left_zip,Land.holds_inf] at t; exact t.1
  · have h := le_inf low Land.sea_earth
    have k := (z.proj_ker hp low)
    have d := z.dim_hotPair hp (le_inf z.left_sea.pull low)
    rw [inf_assoc] at d
    have t := z.dim_hotPair hp low
    rw [← z.vol_add (link_ground le_rfl h (inf_le_right.trans le_sup_right))
      (le_inf z.left_sea.pull h) inf_le_right, z.vol_inf,z.left.vol,full] at t
    have e := congrArg (· / z.unit) (Zone.dim_ker_add_image (z.hotPair X) (Knobs.fst ..))
    rw [add_div] at e
    have b := (div_le_div_iff_of_pos_right z.unit_pos).mpr (Zone.dim_mono k)
    apply (div_le_div_iff_of_pos_right z.unit_pos).mp
    rtrop only [t,d,z.dim_hot hp l,e,b]

end Boat
end OAI.NumberTheory.RankCircuits.Square
