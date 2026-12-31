module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Rise

/-!
# Pushing out the auxiliary factors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Profile
open AG Space _root_.CategoryTheory Rialto

variable [CourtAPI] {n : ℕ} {E : Type} (P : Profile n E) (a : Mosaic P.word)
    (k : Type) [Field k] [ChowBM k] [Biv (Space k)] [Orientation k]
    [MassAPI k] [FlatBasic k] [ChernAPI k]

omit [CourtAPI] [FlatBasic k] [ChernAPI k] in
lemma dress_panorama :
    Panorama (P.trimDress k) (∑ i, P.dim i) (P.sashLine k) :=
  MassAPI.panorama (dress_palace P)

include a in
lemma sash_integral (e : P.Aux → ℕ) :
    (flatOp (toPt (P.trimDress k))).integral
        (∏ i, c1 (P.sashLine k i) ^ e i) =
      if e = P.dim then 1 else 0 := by
  have b := P.dress_panorama k
  have v := a.velvet_panorama k
  obtain ⟨x,-,hx⟩ := v.top_one
  have h := MassAPI.cast_integral P a x e
  simp only [castLine, c1_pull, ← map_pow, ← map_prod] at h
  rw [hx] at h
  have w := weigh_product ⟨v.bproper, _, v.bsmooth⟩ ⟨b.bproper, _, b.bsmooth⟩ x
    (∏ i, c1 (P.sashLine k i) ^ e i)
  unfold weigh at w
  rw [hx, one_mul] at w
  exact w.symm.trans h

omit [CourtAPI] [ChernAPI k] in
lemma castVelvet_bsmooth :
    BSmooth (P.castVelvet a k) (∑ i, P.dim i) :=
  (P.dress_panorama k).bsmooth.base (prod.isPullback _ _).flip

omit [CourtAPI] [FlatBasic k] [ChernAPI k] in
lemma castVelvet_bproper :
    BProper (P.castVelvet a k) :=
  (P.dress_panorama k).bproper.base (prod.isPullback _ _).flip

lemma castVelvet_integral (e : P.Aux → ℕ) :
    (flatOp (P.castVelvet a k)).integral
        (∏ i, c1 (P.castLine a k (.inr i)) ^ e i) =
      if e = P.dim then 1 else 0 := by
  have v := P.dress_panorama k
  have eq := (flatOp _).pull_integral v.bproper (prod.isPullback (a.velvet k) _).flip
    (∏ i, c1 (P.sashLine k i) ^ e i)
  rw [P.sash_integral a, flatOp_base v.bsmooth.flat] at eq
  simp only [castLine, c1_pull, ← map_pow, ← map_prod]
  refine eq.symm.trans ?_
  split <;> simp

lemma cast_post (e : P.Aux → ℕ) :
    ((flatOp (toPt (P.castSpace a k))).thenAs
      (∏ i, c1 (P.castLine a k (.inr i)) ^ e i)
      (Category.id_comp _)).post (P.castVelvet a k) (f := toPt _) (Subsingleton.elim _ _) =
    if e = P.dim then flatOp (toPt (a.velvet k)) else 0 := by
  have s := (a.velvet_panorama k).bsmooth
  have f := P.castVelvet_bsmooth a k
  have w : P.castVelvet a k ≫ toPt _ = toPt _ := rfl
  rw [← flatOp_thenAs s.flat f.flat w,
    Op.assoc _ _ _ s.rep f.rep (.id _) _ _ (Category.id_comp _) w,
    ← Op.thenAs_post _ _ s.rep (P.castVelvet_bproper a k) (.id _)
      (Category.comp_id _) (Category.id_comp _),
    ← Op.integral_def, castVelvet_integral]
  split
  · exact Op.thenAs_unit _ s.rep
  · exact map_zero (Op.thenAsₗ (Category.id_comp _) _)

end OAI.NumberTheory.Langlands.LatticeModifications.Profile
