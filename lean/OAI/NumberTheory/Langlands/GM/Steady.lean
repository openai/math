module

public import OAI.NumberTheory.Langlands.GM.Keys
public import OAI.NumberTheory.Langlands.GM.Hook
public import OAI.NumberTheory.Langlands.GM.Twirl

/-!
# Centralizer action
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GM
open _root_.Matrix

variable {ι J : Type} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "A" => Matrix ι ι ℂ
variable (G : Subgroup (Matrix ι ι ℂ)ˣ)

variable {G}
variable {α β : Weight G} {X Y : Matrix ι ι ℂ}

variable {a b : (Matrix ι ι ℂ)ˣ} {θ φ : Whirl G}


def peak (G : Subgroup Aˣ) := dHt (htOf (summit G))

lemma peak_diag : (peak G).IsDiag := isDiag_diagonal _
lemma HasCut.tangent_peak (hc : HasCut G) : Tangent G (peak G) := hc.tangent_ht _
lemma peak_adj : (peak G)ᴴ = peak G := by simp [peak, dHt_of]

structure Steady (a : Aˣ) (θ : Whirl G) : Prop extends Twirl a θ where
  height : ∀ w, high (θ w) = high w

namespace Steady

lemma inv (h : Steady a θ) : Steady a⁻¹ θ.symm :=
  ⟨h.toTwirl.inv, fun w => by rw [← h.height, AddEquiv.apply_symm_apply]⟩

lemma mul (h : Steady a θ) (h' : Steady b φ) : Steady (a*b) (φ.trans θ) :=
  ⟨h.toTwirl.mul h'.toTwirl, fun w => (h.height (φ w)).trans (h'.height w)⟩

lemma pos (h : Steady a θ) (ha : Pos α) : Pos (θ α) :=
  ⟨h.root ha.toRoot, by rw [h.height]; exact ha.up⟩

lemma simple (h : Steady a θ) (ha : Simple α) : Simple (θ α) :=
  ⟨h.pos ha.toPos, fun β γ hb hg he => ha.atom _ _ (h.inv.pos hb) (h.inv.pos hg)
    (by rw [← map_add, ← he, AddEquiv.symm_apply_apply])⟩

end Steady

lemma Twirl.hook_map (h : Twirl a θ) (hd : Diadem G) (ha : Root α) (w) :
    hook (θ α) (θ w) = hook α w := by
  apply Int.cast_injective (α := ℚ)
  rw [(h.root ha).hook_eq hd, ha.hook_eq hd, h.wdot_map hd.cut, h.wdot_map hd.cut]

lemma twirl_of_peak_diag (hd : Diadem G) (ha : a ∈ G) (hp : (adG a (peak G)).IsDiag) :
    ∃ θ : Whirl G, Twirl a θ := by
  apply exists_twirl hd.cut ha
  intro z
  apply central_summit hd ((hd.cut.tangent_ht z).conj (G.inv_mem ha))
  have commute : Commute (adG a (peak G)) (dHt z) := by
    rw [← hp.diagonal_diag, dHt_eq, Commute, SemiconjBy, diagonal_mul_diagonal,
      diagonal_mul_diagonal]
    simp only [mul_comm]
  have := commute.map (adG a).symm
  rw [AlgEquiv.symm_apply_apply] at this
  exact this

lemma steady_of_peak (hd : Diadem G) (ha : a ∈ G) (hp : adG a (peak G) = peak G) :
    ∃ θ : Whirl G, Steady a θ := by
  obtain ⟨θ, hθ⟩ := twirl_of_peak_diag hd ha (hp.symm ▸ peak_diag)
  have he : hPre θ (htOf (summit G)) = htOf (summit G) :=
    dHt_injective <| (adG a).injective <| (hθ.ad _).trans hp.symm
  refine ⟨θ, hθ, fun w => ?_⟩
  exact Rat.cast_injective (α := ℂ) (DFunLike.congr_fun he w)

lemma Twirl.peak_of_dominant (h : Twirl a θ) (hd : Diadem G)
    (hw : Dominant (θ (summit G))) : adG a (peak G) = peak G := by
  have hp (α) (ha : Pos α) : Pos (θ α) := by
    rcases (h.root ha.toRoot).sign hd with hp|hp
    · exact hp
    have := hw.pos hp
    rw [wdot_comm, map_neg, h.wdot_map hd.cut, neg_nonneg] at this
    exact (ha.up.not_ge this).elim
  have he : θ (summit G) = summit G := by
    have im : (halfRoots G).image θ = halfRoots G := by
      apply Finset.eq_of_subset_of_card_le _ (Finset.card_image_of_injective _ θ.injective).ge
      intro β hb
      obtain ⟨α, ha, rfl⟩ := Finset.mem_image.mp hb
      exact mem_halfRoots.mpr (hp α (mem_halfRoots.mp ha))
    rw [summit, map_sum, ← Finset.sum_image (f := fun x => x) θ.injective.injOn, im]
  rw [peak, h.ad_height hd.cut, he]
