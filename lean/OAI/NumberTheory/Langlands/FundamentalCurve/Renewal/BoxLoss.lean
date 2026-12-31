module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Renewal.SplitLoss
public import OAI.NumberTheory.Langlands.ED.BoxBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Torsion
import OAI.NumberTheory.Langlands.ConcreteBasic
import OAI.NumberTheory.Langlands.AFExact

/-!
# Product maps, product losses

Apply propagation of losses to a split into two pieces, crossed with
a horizontal pencil of rank one.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open CategoryTheory.Langlands

open ArithmeticIntersections ED
open scoped Ac

variable [Division] [Division.Laws]
variable {d e : Type} [Fintype d] [Fintype e]
variable {D : Set (Width d)} {E : Set (Width e)}

section

universe u
variable [PencilExtension.{u}]
variable {C C' : Ac} {F : Ac.{u}} {P : BiAF C C' F} {t : Target F}
variable {A A' : Diagram d C} {B B' : Diagram e C'}
variable {X X' : Diagram (d ⊕ e) F}

/-- Existence of the external product of natural transformations. -/
theorem boxNatural
    (ht : t.Effective) (hd : IsDomain D) (he : IsDomain E)
    (hx : IsBox t P D E A B X) (hx' : IsBox t P D E A' B' X')
    {f : ∀ W, Mor (A W) (A' W)} {g : ∀ V, Mor (B V) (B' V)}
    (hf : A.Natural A' D f) (hg : B.Natural B' E g) :
    ∃ u, X.Natural X' (joint D E) u ∧
      ∀ ⦃W V⦄ (hw : W ∈ D) (hv : V ∈ E),
        Fits (hx.splitting.iso hw hv) (hx'.splitting.iso hw hv)
          (u (W.sum V)) (P.map (f W) (g V)) := by
  let v W (hw : W ∈ D) V (hv : V ∈ E) :=
    (hx.splitting.iso hw hv).hom ≫ₐ P.map (f W) (g V) ≫ₐ (hx'.splitting.iso hw hv).inv
  have fits {W V} (hw : W ∈ D) (hv : V ∈ E) :
      Fits (hx.splitting.iso hw hv) (hx'.splitting.iso hw hv)
        (v W hw V hv) (P.map (f W) (g V)) := by simp [v, Fits]
  obtain ⟨u,hu,eu⟩ := joint_full ht hd he hx.pencil hx'.pencil v (by
    intro W W' V V' hw hw' hv hv' a b
    apply ((hx.splitting.fits hw hw' hv hv' a b).seq (fits hw' hv')).eq_left
    rw [← P.map_seq, hf hw hw', hg hv hv', P.map_seq]
    exact (fits hw hv).seq (hx'.splitting.fits hw hw' hv hv' a b))
  exact ⟨u,hu,fun W V hw hv => by rw [eu W hw V hv]; exact fits hw hv⟩

end

variable {R : Arith} {s : Scalar R} [PencilExtension.{0}]

abbrev Box (s : Scalar R) (D : Set (Width d)) (E : Set (Width e)) :=
  IsBox s.target (tensorBi R.B) D E

variable {A A' : Diagram d R.B} {B : Diagram e R.B}
variable {X X' : Diagram (d ⊕ e) R.B}

noncomputable def splitIso (h : Box s D E A B X) {W V}
    (hw : W ∈ D) (hv : V ∈ E) :
    IsoA (R.obj (X (W.sum V))) (R.obj (A W) ⊗ₒ R.obj (B V)) :=
  R.obj.iso (h.splitting.iso hw hv)

theorem boxMap (ht : s.target.Effective) (hd : Upper D) (he : Upper E)
    (hx : Box s D E A B X) (hx' : Box s D E A' B X')
    {f : ∀ W, Mor (A W) (A' W)} (hf : A.Natural A' D f) :
    ∃ u, X.Natural X' (joint D E) u ∧
      ∀ ⦃W V⦄ (hw : W ∈ D) (hv : V ∈ E),
        Fits (splitIso hx hw hv) (splitIso hx' hw hv)
          (R.obj.map (u (W.sum V))) (R.obj.map (f W) ⊗ₐ aid _) := by
  have hg : B.Natural B E (fun _ => aid _) := by intro V V' _ _ a; simp
  obtain ⟨u,hu,eu⟩ := boxNatural ht hd.domain he.domain hx hx' hf hg
  exact ⟨u,hu,fun _ _ hw hv => (eu hw hv).map R.obj⟩

set_option backward.isDefEq.respectTransparency.types false in
/-- If loss data holds on the first factor, it holds after taking product
with a rank-one pencil. -/
theorem boxLoss (ht : s.target.Effective) (hd : Upper D) (he : Upper E)
    {A'' : Diagram d R.B} {X'' : Diagram (d ⊕ e) R.B}
    (hx : Box s D E A B X) (hx' : Box s D E A' B X') (hx'' : Box s D E A'' B X'')
    {f : ∀ W, Mor (A W) (A' W)} {g : ∀ W, Mor (A W) (A'' W)}
    (hf : A.Natural A' D f) (hg : A.Natural A'' D g)
    (hm : ∀ W ∈ D, (bip.lift (R.obj.map (f W)) (R.obj.map (g W))).Monic)
    {c : ℝ}
    (hc : ∀ W ∈ D, Prices (A W) (A' W) (A'' W) c)
    (hb : ∀ V ∈ E, brank (B V) = 1)
    {U} (hu : U ∈ joint D E) :
    Prices (X U) (X' U) (X'' U) c := by
  obtain ⟨a,ha,ea⟩ := boxMap ht hd he hx hx' hf
  obtain ⟨b,hb',eb⟩ := boxMap ht hd he hx hx'' hg
  refine loss ht hd he hx.pencil hx'.pencil hx''.pencil ha hb' ?_ ?_ hu
  · intro W hw V hv
    dsimp only
    apply Mor.Monic.of_seq (g :=
      bip.map (splitIso hx' hw hv).hom (splitIso hx'' hw hv).hom)
    let F := tRight (R.obj (B V))
    have : Arith.IsBundle (R.obj (B V)) :=
      inferInstanceAs (Arith.IsBundle (B V : R.Bundle).obj)
    have m := ((R.exact_right (R.obj (B V))).map_monic (hm W hw)).seq
      (F.bipIso _ _).hom_monic
    rw [F.bipIso_lift] at m
    change (bip.lift (R.obj.map (f W) ⊗ₐ aid _) (R.obj.map (g W) ⊗ₐ aid _)).Monic at m
    convert (splitIso hx hw hv).hom_monic.seq m using 1
    apply bip.ext_in
    · simpa using! (ea hw hv).eq
    · simpa using! (eb hw hv).eq
  · intro W hw V hv
    obtain ⟨r,d⟩ := hc W hw
    have e {A X} (h : Box s D E A B X) :
        brank (X (W.sum V)) = brank (A W) ∧
        bdeg (X (W.sum V)) = brank (A W) * bdeg (B V) + bdeg (A W) := by
      simpa only [rank_tensor, degree_tensor, hb V hv, mul_one] using
        price_split (show IsoA (X (W.sum V)) (A W ⊗ₒ B V) from h.splitting.iso hw hv)
    exact ⟨by rw [(e hx).1, (e hx').1, (e hx'').1, r], by
      rw [(e hx).2, (e hx').2, (e hx'').2, r]
      linarith⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Renewal
