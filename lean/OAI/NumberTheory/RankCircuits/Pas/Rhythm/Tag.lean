module
public import OAI.NumberTheory.RankCircuits.Place.API

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Pas

variable {K : Type} [Field K] {p : Nat.Primes}

def SamePrime (v w : FinEmb K p) : Prop := ∀ x, ‖v x‖ = ‖w x‖

variable [NumberField K]

def verticalAt (v : FinEmb K p) (σ : Gal(K/ℚ)) : FinEmb K p :=
  v.comp (σ : K →+* K)

lemma verticalAt_apply (v : FinEmb K p) (σ : Gal(K/ℚ)) (x : K) :
    verticalAt v σ x = v (σ x) := rfl

/-- Tag transition from the reference slot to the slot
`j` Frobenius steps lower in frequency. -/
def tag (v : FinEmb K p) (j : ℤ) (σ : Gal(K/ℚ)) : Gal(K/ℚ) :=
  frobeniusAt v ^ (-j) * σ

lemma tag_zero (v : FinEmb K p) (σ : Gal(K/ℚ)) : tag v 0 σ = σ := by simp [tag]

lemma tag_add (v : FinEmb K p) (i j : ℤ) (σ : Gal(K/ℚ)) :
    tag v (i+j) σ = tag v i (tag v j σ) := by
  rw [tag,neg_add,zpow_add,mul_assoc]
  rfl


lemma tag_raise (v : FinEmb K p) (k : ℕ) (σ : Gal(K/ℚ)) :
    tag v (-(k:ℤ)) σ = frobeniusAt v ^ k * σ := by simp [tag]

variable [IsGalois ℚ K] [PlaceAPI]

lemma frob_pow_norm (v : FinEmb K p) (k : ℤ) (x : K) :
    ‖v ((frobeniusAt v ^ k) x)‖ = ‖v x‖ := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_comm, zpow_add, zpow_one, AlgEquiv.mul_apply, PlaceAPI.frobeniusAt_norm, ih]
  | pred k ih =>
    rw [← PlaceAPI.frobeniusAt_norm v ((frobeniusAt v ^ _) x),
      ← AlgEquiv.mul_apply, sub_eq_neg_add, zpow_add, ← mul_assoc, zpow_neg, zpow_one,
      mul_inv_cancel, one_mul, ih]

lemma same_tag (v : FinEmb K p) (j : ℤ) (σ : Gal(K/ℚ)) :
    SamePrime (verticalAt v (tag v j σ)) (verticalAt v σ) :=
  fun x => frob_pow_norm _ (-j) (σ x)

lemma SamePrime.frob {v w : FinEmb K p} (h : SamePrime v w) (hp : Unram K p) :
    frobeniusAt v = frobeniusAt w := by
  refine PlaceAPI.eq_frobeniusAt hp (fun x hx => ?_)
  rw [← map_pow, ← map_sub, ← h, map_sub, map_pow]
  exact PlaceAPI.frobeniusAt_spec v x (by rwa [h])

lemma frob_vertical (v : FinEmb K p) (σ : Gal(K/ℚ)) (hp : Unram K p) :
    frobeniusAt (verticalAt v σ) = σ⁻¹ * frobeniusAt v * σ := by
  refine (PlaceAPI.eq_frobeniusAt hp (fun x hx => ?_)).symm
  simpa [verticalAt_apply] using PlaceAPI.frobeniusAt_spec v (σ x) hx


lemma inv_tag_step (v : FinEmb K p) (j : ℤ) (σ : Gal(K/ℚ)) (hp : Unram K p) :
    (tag v (j+1) σ)⁻¹ = frobeniusAt (verticalAt v σ) * (tag v j σ)⁻¹ := by
  rw [frob_vertical _ _ hp, tag, neg_add,zpow_add,zpow_neg,zpow_neg,zpow_one,
    mul_inv_rev, mul_inv_rev, inv_inv,inv_inv,tag,zpow_neg,mul_inv_rev,inv_inv]
  group

end OAI.NumberTheory.RankCircuits.Pas
