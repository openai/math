module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Measure

/-!
# Uniform unary price alignment
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

open Filter
open scoped Topology

variable {vol : (Col → ℝ) → ℝ}

lemma adjust (V : Album)
    (k : ∀ x, 0 ≤ x → S.face.supports x → V.total S.face x = vol x)
    {x : ℝ} (p : 0 ≤ x) :
    V.vol V.center S.col.1 (ray S.face x) = vol (ray S.face x) := by
  have r : Vacuum.restrict (ray S.face x) S.col.1 = ray S.face x := by
    funext t; by_cases e : t = S.col
    · simp [Vacuum.restrict,e]
    simp [Vacuum.restrict,ray,face,e]
  rw [← k (ray S.face x), Album.total,face_slots,prod_singleton,r]
  · intro t; simp [ray]; split <;> simp [p]
  · intro t n; simp [ray,n]

lemma alignment (j : Job) (V : Album)
    (k : ∀ x, 0 ≤ x → S.face.supports x → V.total S.face x = vol x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ θ in 𝓝 V.center, ∀ d T, S.Legible d T →
      T.kit.tokens.card * ((dials d).drift : ℝ) < δ →
      S.Aligned d T (V.vol θ) vol j := by
  have r : Continuous (ray S.face) := by
    refine continuous_pi ?_
    intro t
    by_cases e : t ∈ S.face
    · simpa [ray,e] using (continuous_id' (X := ℝ))
    simp [ray,e]; exact continuous_const
  have q : Continuous (fun z : (V.Θ × ℝ) × ℝ =>
      |V.vol z.1.1 S.col.1 (ray S.face (z.2 + z.1.2)) -
       V.vol V.center S.col.1 (ray S.face z.2)|) :=
    (((V.continuous _).comp (continuous_fst.fst.prodMk
      (r.comp (continuous_snd.add continuous_fst.snd)))).sub
      ((V.continuous _).comp (continuous_const.prodMk (r.comp continuous_snd)))).abs
  have b : IsCompact (Set.Icc 0 j.R') := isCompact_Icc
  obtain ⟨U,W,u,-,c,b,h⟩ := generalized_tube_lemma
    (isCompact_singleton (x := (V.center,(0:ℝ)))) b
    ((isOpen_Iio (a := g j / 2)).preimage q)
    (by rintro ⟨_,x⟩ ⟨rfl,_⟩; simpa using half_pos (g_pos j))
  have m := u.mem_nhds (c (Set.mem_singleton _))
  rw [nhds_prod_eq] at m
  obtain ⟨P,p,Q,q,k'⟩ := mem_prod_iff.mp m
  obtain ⟨δ,pos,ball⟩ := Metric.mem_nhds_iff.mp q
  refine ⟨_,pos,?_⟩
  filter_upwards [p] with θ p d T l e A a
  let x := A.widthR S.col
  let y := (S.net d A : ℝ) - x
  have yp : 0 ≤ y := by unfold y x Tokens.widthR; exact_mod_cast l.net_nonneg a.valid
  have ys : y < δ := by
    refine lt_of_le_of_lt ?_ e
    unfold y x Tokens.widthR; exact_mod_cast (l.net_drift a.valid).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (card_le_card a.valid)) (dials d).drift_pos.le)
  have xp : 0 ≤ x := Rat.cast_nonneg.mpr (a.nonneg _)
  have mem : y ∈ Q := ball (by simpa [Metric.mem_ball,Real.dist_eq,abs_of_nonneg yp])
  have z : |V.vol θ S.col.1 (ray S.face (x+y)) - V.vol V.center S.col.1 (ray S.face x)| <
      g j / 2 := h (show ((θ,y),x) ∈ _ from ⟨k' ⟨p,mem⟩,b ⟨xp,a.bound _⟩⟩)
  have w : ray S.face x = A.widthR := by
    funext t; by_cases f : t = S.col
    · simp [ray,f,face,x]
    simp [ray,face,f,Tokens.widthR,l.width_support a.valid f]
  rw [adjust V k xp,w,show x+y = (S.net d A : ℝ) by dsimp [y]; ring] at z
  exact z.le

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
