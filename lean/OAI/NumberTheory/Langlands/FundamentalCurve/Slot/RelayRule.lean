module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelayRect
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.RelaySpan
import OAI.NumberTheory.Langlands.TensorPP.AssocLCyl
import OAI.NumberTheory.Langlands.TensorPP.Spectate
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.PP.IsoMore

/-! Relay image bounds, also with spectator. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slot
open scoped Ac
variable {C : Ac} [Tensor C] {A B E X Z : C}

omit [Tensor C] in
private lemma image_move (S : PP C) {A' B' : C} (u : IsoA A' A) (v : IsoA B' B)
    {R : S.pred (bip A B)} {R' : S.pred (bip A' B')}
    {x : S.pred A'} {y : S.pred B'} (h : S.image R' x ≤ y)
    (e : R ≤ S.pre (bip.map u.inv v.inv) R') :
    S.image R (S.map u.hom x) ≤ S.map v.hom y := by
  rw [S.map_hom, S.map_hom]
  simp only [pp_chase] at e h ⊢
  rintro _ ⟨_, hx, hr⟩
  exact h _ ⟨_, hx, e _ _ hr⟩

variable (S : WireSys C)

lemma rect_associate (X) (x : S.pred B) (z : S.pred Z) :
    S.map (tAssoc X _ _).hom (S.ten.rect (S.ten.lcyl X x) z) =
      S.ten.lcyl X (S.ten.rect x z) := by
  rw [TensorPP.rect, S.map_hom_inf, S.ten.assoc_lcyl, TensorPP.rect, S.ten.lcyl_inf,
    S.ten.lcyl_cyl_eq]
  rfl

variable [S.Independent] {r : Mor A B} {α β : Mor E Z}
  {L Q : S.pred Z} {J : S.pred (B ⊗ₒ Z)}

lemma rule {x : S.pred A} {y : S.pred B} {k : S.pred (B ⊗ₒ E)}
    (hc : IsCompl L Q) (hr : S.map r x ≤ y)
    (hk : S.pre (B ◁ₐ β) (J ⊔ S.ten.rect y L) ≤ k) :
    S.image (relay S.toRawPP (r ⊗ₐ α) (B ◁ₐ β)
      (S.ten.lcyl B L) (S.ten.lcyl B Q) J) (S.ten.cyl E x) ≤ k := by
  rw [← strip_Q S y hc] at hk
  have hm := (S.ten.map_cyl_le r α x).trans (S.ten.cyl_mono Z hr)
  exact (relay_image ..).trans ((S.pre_mono _
    (sup_le_sup_left (inf_le_inf_right _ (sup_le_sup hm le_rfl)) _)).trans hk)

lemma spectator_rule {x : S.pred (X ⊗ₒ A)} {y : S.pred (X ⊗ₒ B)}
    {k : S.pred ((X ⊗ₒ B) ⊗ₒ E)}
    (hc : IsCompl L Q) (hr : S.map (X ◁ₐ r) x ≤ y)
    (hk : S.pre ((X ⊗ₒ B) ◁ₐ β)
      (S.pre (tAssoc _ _ _).hom (S.ten.lcyl X J) ⊔ S.ten.rect y L) ≤ k) :
    S.image (relL S X (relay S.toRawPP (r ⊗ₐ α) (B ◁ₐ β)
      (S.ten.lcyl B L) (S.ten.lcyl B Q) J))
      (S.map (tAssoc _ _ _).hom (S.ten.cyl E x)) ≤ S.map (tAssoc _ _ _).hom k := by
  apply image_move _ _ _ (rule S (α := α) hc hr hk)
  refine (relL_relay ..).trans (relay_move _ _ _ (tAssoc X B Z).inv ?_ ?_ ?_ ?_ ?_)
  · rw [tAssoc_inv_nat]
  · rw [tAssoc_inv_nat, tMap_aid]
  · rw [← S.ten.assoc_lcyl, S.map_inv_hom]
  · rw [← S.ten.assoc_lcyl, S.map_inv_hom]
  · rw [S.map_inv]

end OAI.NumberTheory.Langlands.FundamentalCurve.Slot
