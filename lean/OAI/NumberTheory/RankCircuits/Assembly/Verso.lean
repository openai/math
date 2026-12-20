/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Duo
public import OAI.NumberTheory.RankCircuits.Collision.Dark

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Collision

open NSA Growth HX HX.Obj Pas Collision

variable {G g : Scale} {κC : HX.Sig G} {C : HX G κC} {V W U : C.Obj}

set_option synthInstance.maxSize 4096

namespace Hears
variable {X : V.Flag} {Y : W.Flag} {Z : U.Flag}

lemma blockPair {a : V ⟶ₕ W} {b : V ⟶ₕ U}
    (h : Hears g X a Y) (k : Hears g X b Z) :
    Hears g X (a.pair b) (Y.prod Z) := by
  rw [show a.pair b = (Hom.inl W U).comp a + (Hom.inr W U).comp b by ext <;> simp]
  apply plus
  · apply h.trans
    exact via (fun _ => Hom.image_le_iff.mpr fun x hx => by simp [hx])
  · apply k.trans
    exact via (fun _ => Hom.image_le_iff.mpr fun x hx => by simp [hx])

lemma blockCopair {a : V ⟶ₕ U} {b : W ⟶ₕ U}
    (h : Hears g X a Z) (k : Hears g Y b Z) :
    Hears g (X.prod Y) (a.copair b) Z := by
  rw [show a.copair b = a.comp (Hom.fst V W) + b.comp (Hom.snd V W) by ext; simp]
  apply plus
  · exact trans (via (fun _ => Hom.image_le_iff.mpr fun _ hp => by simpa using (Sub.mem_prod.mp hp).1)) h
  · exact trans (via (fun _ => Hom.image_le_iff.mpr fun _ hp => by simpa using (Sub.mem_prod.mp hp).2)) k

lemma dark_through (u : V.Aut) {T : V.Flag}
    (h : Hears g X u.hom T) (k : Hears g T (u⁻¹).hom X) :
    Dark g (u • X) T := by
  constructor
  · unfold Hears
    rwa [Flag.leak_id, Flag.smul_eq, ← Iso.leak_eq_over]
  · unfold Hears
    rwa [Flag.smul_eq, Iso.leak_move_right, Hom.comp_id]

end Hears

namespace Book
variable {S : NSA.Obj.{0}} [HIdx S] {b : Board S V} {ok}
variable {X : (S ⟶ᵢ S) → V.Flag} (h : Book g b X) (s : b.Covers ok)
include h s

lemma dark_rotate (σ : HPerm S) (d) :
    Dark g (b.rot σ • X d) (X (hrotate σ d)) := by
  apply Hears.dark_through
  · rw [s.rot_hom]
    exact h.hears (zHt_rot _) (fits_hrotate _ _)
  · rw [← s.rot_inv, s.rot_hom]
    simpa only [hrotate_symm] using
      h.hears (zHt_rot _) (fits_hrotate σ⁻¹ (hrotate σ d))

lemma dark_switch (c : Swatch S) (d e) :
    Dark g (s.switchIso c • (X d).prod (X e))
      ((X (hsplice c d e)).prod (X (hsplice c e d))) := by
  have t (d e) : Hears g ((X d).prod (X e)) (b.switch c)
      ((X (hsplice c d e)).prod (X (hsplice c e d))) :=
    .blockPair
      (.blockCopair (h.hears (zHt_mask _) (fits_toggle _ _ _))
        (h.hears (zHt_mask _) (fits_splice _ _ _)))
      (.blockCopair (h.hears (zHt_mask _) (fits_splice _ _ _))
        (h.hears (zHt_mask _) (fits_toggle _ _ _)))
  refine Hears.dark_through _ (t d e) ?_
  have inv : (s.switchIso c)⁻¹ = s.switchIso c := by
    rw [inv_eq_iff_mul_eq_one]
    apply Iso.hom_injective
    exact s.switch_comp c
  rw [inv]
  simpa only [hsplice_twice] using! t (hsplice c d e) (hsplice c e d)
