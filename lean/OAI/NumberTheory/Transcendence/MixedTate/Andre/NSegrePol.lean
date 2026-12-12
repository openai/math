module

public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NCross
public import OAI.NumberTheory.Transcendence.MixedTate.Andre.NSegre

/-! # Products of polarities -/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back

open Betti Function

variable [Kit] {X Y Z T : SP}

lemma split_two (hs : Subsingleton (X.H ℚ 1)) (h : (X.prod Y).H ℚ 2) :
    ∃ x y, h = pb (X.fst Y) x + pb (X.snd Y) y := by
  have zero : (0 : (X.prod Y).H ℚ 2) = pb (X.fst Y) 0 + pb (X.snd Y) 0 := by
    rw [map_zero, map_zero, add_zero]
  induction h using box_ind with
  | zero => exact ⟨_,_,zero⟩
  | add _ _ ih ih' =>
    obtain ⟨x,y,rfl⟩ := ih
    obtain ⟨u,v,rfl⟩ := ih'
    exact ⟨x+u, y+v, by rw [map_add, map_add, add_add_add_comm]⟩
  | box i j h x y =>
    by_cases hi : i = 0
    · subst i
      obtain rfl : j = 2 := by omega
      obtain ⟨a,rfl⟩ := h0 x
      exact ⟨0, a • y, by rw [map_zero, zero_add, map_smul, LinearMap.smul_apply,
        one_box, map_smul]⟩
    by_cases hj : j = 0
    · subst j
      obtain rfl : i = 2 := by omega
      obtain ⟨a,rfl⟩ := h0 y
      exact ⟨a • x, 0, by rw [map_zero, add_zero, map_smul, box_one, map_smul]⟩
    by_cases hy : j < 0
    · have := low Y ℚ j hy
      rw [Subsingleton.elim y 0, map_zero]
      exact ⟨_,_,zero⟩
    have : Subsingleton (X.H ℚ i) := by
      rcases lt_or_ge i 0 with h | h
      · exact low X ℚ i h
      · rwa [show i = 1 by omega]
    rw [Subsingleton.elim x 0, map_zero, LinearMap.zero_apply]
    exact ⟨_,_,zero⟩

omit [Kit] in
lemma pb_pw (f : X.alg ⟶ Y.alg) {i j : ℤ} (L : Y.H ℚ 2) (r : ℕ)
    (h : r * 2 + i = j) (x : Y.H ℚ i) :
    pb f (pw L r h x) = pw (pb f L) r h (pb f x) :=
  (cupOp_pull _).powMul L r h x

lemma dim_le_of_pb_hl (f : X.alg ⟶ Y.alg) (L : Y.H ℚ 2) (h : HL (pb f L)) :
    X.dim ≤ Y.dim := by
  by_contra! he
  have := highQ Y (i := 2 * X.dim) (by omega)
  refine one_ne X (h.top_bijective.injective ?_)
  rw [map_zero, ← pb_one f, ← pb_pw, Subsingleton.elim (pw _ _ _ _) 0, map_zero]

private lemma coeff_ne (f : Z.alg ⟶ X.alg) (g : Z.alg ⟶ Y.alg)
    (h : Z.dim = X.dim + Y.dim) (L : X.H ℚ 2) (M : Y.H ℚ 2) (a : ℚ)
    (p : HL (pb f (a • L) + pb g M)) : ∃ c : ℚ, c ≠ 0 ∧ a • L = c • L := by
  by_cases ha : a = 0
  · subst a
    rw [zero_smul, map_zero, zero_add] at p
    have := dim_le_of_pb_hl _ _ p
    have := highQ X (i := 2) (by omega)
    exact ⟨1, one_ne_zero, Subsingleton.elim ..⟩
  · exact ⟨a, ha, rfl⟩

set_option backward.isDefEq.respectTransparency false in
lemma segre_split {e : X.Emb} {f : Y.Emb} {L : X.H ℚ 2} {M : Y.H ℚ 2}
    {P : (X.prod Y).H ℚ 2}
    (pL : e.Polarity L) (pM : f.Polarity M) (pP : (e.segre f).Polarity P) :
    ∃ a b : ℚ, a ≠ 0 ∧ b ≠ 0 ∧ P = pb (X.fst Y) (a • L) + pb (X.snd Y) (b • M) := by
  suffices ∃ a b : ℚ, P = pb (X.fst Y) (a • L) + pb (X.snd Y) (b • M) by
    obtain ⟨a,b,rfl⟩ := this
    have hp := pol_hl pP
    obtain ⟨c,hc,h⟩ := coeff_ne _ _ (dim_prod X Y) _ _ _ hp
    rw [add_comm] at hp
    obtain ⟨d,hd,h'⟩ := coeff_ne _ _ ((dim_prod X Y).trans (add_comm ..)) _ _ _ hp
    exact ⟨c, d, hc, hd, by rw [h,h']⟩
  obtain ⟨u,hu,rfl⟩ := pL
  obtain ⟨v,hv,rfl⟩ := pM
  obtain ⟨w,_,rfl⟩ := pP
  let S := projectiveSpace e.ι
  let T := projectiveSpace f.ι
  let g : (X.prod Y).alg ⟶ (S.prod T).alg := SFT.prodMap e.map f.map
  have h : Subsingleton (S.H ℚ 1) := Kit.ranks.subsingleton 1 (by simp)
  obtain ⟨x,y,he⟩ := split_two h (pb (spaceSegre e.ι f.ι) w)
  obtain ⟨a,rfl⟩ := hu x
  obtain ⟨b,rfl⟩ := hv y
  refine ⟨a, b, ?_⟩
  change pb (g ≫ spaceSegre e.ι f.ι) w =
    pb (X.fst Y) (a • pb e.map u) + pb (X.snd Y) (b • pb f.map v)
  have h1 : g ≫ S.fst T = X.fst Y ≫ e.map := SFT.prodMap_fst ..
  have h2 : g ≫ S.snd T = X.snd Y ≫ f.map := SFT.prodMap_snd ..
  rw [pb_comp, he, map_add, ← pb_comp, ← pb_comp, h1,h2, pb_comp, pb_comp,
    map_smul (pb e.map), map_smul (pb f.map)]

end OAI.NumberTheory.Transcendence.MixedTate.Andre.SP.Back
