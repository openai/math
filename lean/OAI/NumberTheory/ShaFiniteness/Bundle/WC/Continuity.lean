module

public import OAI.NumberTheory.ShaFiniteness.Bundle.WC.Laws
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Idx
public import OAI.NumberTheory.ShaFiniteness.Bundle.Stage.More
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile

/-!
# Continuity of reduction cuts and modification index
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.WC

open Tower OAI.NumberTheory.HeckeWeil.AR


open Filter

variable {V : Type}

namespace Skin

variable {C : Stage} [C.Full] {H : V → Stage} {motion : ∀ v, (H v).Motion}
  (A : Skin C motion)
  (v : V) [(H v).Full]
  (hr : ∀ X, (A.red v X).rank = len X)
include hr

theorem dist_cut_red_down (L : (A.loc v).Lat) {d} (hd : 0 ≤ d) (X Y) :
    dist ((A.red v X).cut L (L.down d)) ((A.red v Y).cut L (L.down d)) ≤
      (motion v).unit * d * dist X Y := by
  let f := fun X => (A.red v X).cut L (L.down d)
  have mono : Monotone f := fun _ _ h => Sub.cut_mono (A.red_mono v h) ..
  have aux X Y : gap (f X) (f Y) ≤ (motion v).unit * d * gap X Y := by
    have h : len (f (X ⊓ Y)) ≤ len (f X ⊓ f Y) :=
      len_mono (le_inf (mono inf_le_left) (mono inf_le_right))
    rw [gap, gap]
    apply (sub_le_sub_left h _).trans_eq
    simp only [f, Sub.len_cut_down _ _ hd, hr]
    ring
  rw [dist_eq_d1, dist_eq_d1, d1_eq, d1_eq, mul_add]
  exact add_le_add (aux X Y) (aux Y X)


theorem continuous_cut_red (L K : (A.loc v).Lat) :
    Continuous (fun X => (A.red v X).cut L K) := by
  obtain ⟨d,hd,h⟩ := ((eventually_ge_atTop 0).and (L.ev_down_le K)).exists
  apply Continuous.congr (f := fun X =>
    (Lat.trim (le_refl L) h).map ((A.red v X).cut L (L.down d)))
  · apply (Lat.trim _ h).continuous_map.comp
    apply LipschitzWith.continuous (K := ⟨_,mul_nonneg (motion v).pos.le hd⟩)
    exact LipschitzWith.of_dist_le_mul (A.dist_cut_red_down v hr L hd)
  · exact fun X => (A.red v X).rigid.cut_right h

theorem continuous_idx_red (L K : (A.loc v).Lat) :
    Continuous (fun X => (A.red v X).idx L K) :=
  ((continuous_len.comp (A.continuous_cut_red v hr L K)).sub
    (continuous_len.comp (A.continuous_cut_red v hr K L))).div_const _

end Skin

namespace Bundle

variable {wt : V → ℝ} {W : WC wt} [W.Sound] (A : W.Bundle) (v : V)

theorem continuous_cut_red (L K : (A.loc v).Lat) :
    Continuous (fun X => (A.red v X).cut L K) :=
  A.skin.continuous_cut_red v (A.rank_red v) L K

theorem continuous_idx_red (L K : (A.loc v).Lat) :
    Continuous (fun X => (A.red v X).idx L K) :=
  A.skin.continuous_idx_red v (A.rank_red v) L K

end Bundle
end OAI.NumberTheory.ShaFiniteness.WC
