/- Changed for OAI.NumberTheory.EllipticRank: geometric layer. -/
module
public import OAI.NumberTheory.RankCircuits.Rectangle.Deck.Gust
public import OAI.NumberTheory.RankCircuits.Rectangle.Local.Rack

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

variable {A} {I : Type}

@[reducible] def pointLe (c : A.Chip) (X Y : A.Land I) := X c ≤ Y c

variable (c : A.Chip)

@[lane_reduce] lemma inf_apply (X Y : A.Land I) :
    landInf X Y c = X c ⊓ Y c := rfl
@[lane_reduce] lemma sup_apply (X Y : A.Land I) :
    landSup X Y c = X c ⊔ Y c := rfl

@[lane_reduce] lemma send_apply (r : A.Rod I I) (X) :
    Rod.send r X c = (X c).map (r c) := rfl
@[lane_reduce] lemma pull_apply (r : A.Rod I I) (X) :
    Rod.pull r X c = (X c).comap (r c) := rfl
@[lane_reduce] lemma wind_apply (a : A.Wind) :
    a.pen (I := I) c = (a c : c.P.F) • LinearMap.id := rfl
@[lane_reduce] lemma mul_apply (a b : A.Wind) :
    Wind.mul a b c = a c * b c := rfl
@[lane_reduce] lemma inv_apply (a : A.Wind) :
    Wind.inv a c = (a c)⁻¹ := rfl

-- Use dsimp? unfold gust strips pen.blow even function head.
attribute [lane_reduce] pointLe earth sea crates gust ballast
  lanes_le lanes_inj lanes_sup lanes_inf lanes_shift lanes_unshift len_lanes penNib_le

end Atlas
end


namespace Params
variable [PrismAPI] (z : Params) {p : HPrime}

variable {z} {K L M N : z.soil p}

@[internal] def pointLe (c : z.Cell p) (K L : z.soil p) :=
  ★(Atlas.pointLe c K L)

scoped notation:50 K:51 " ≤ₗ[" c "] " L:51 => pointLe c K L

lemma pointwise : K ≤ L ↔ ∀ c, K ≤ₗ[c] L := by standardize; rfl

lemma point_mem (c : z.Cell p) : K ≤ₗ[c] L ↔ ∀ x : z.yarn c, x ∈ₗ K → x ∈ₗ L := by
  standardize; rfl

variable (z)

lemma crates_formula (j : ℕˢ) :
    (z.crates j : z.soil p) = z.ballast j ◃ z.earth ⊔ z.stroke 8 ◃ z.earth := by
  astd; funext c
  simp only [lane_reduce,zpow_natCast]
  rfl


lemma sea_formula :
    (z.sea : z.soil p) =
      z.ballast (z.countMaster p) ◃ z.earth ⊔ z.stroke 8 ◃ z.earth := by
  rw [← z.crates_master,z.crates_formula]


end Params
end OAI.NumberTheory.RankCircuits.Square
