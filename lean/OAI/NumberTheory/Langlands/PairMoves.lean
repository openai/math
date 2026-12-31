module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ledger
public import OAI.NumberTheory.Langlands.WireSys.EmbOver.OverTensor

public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace WireSys.EmbOver

variable {C D : Ac.{0}} [Tensor C] [Tensor D] {S : WireSys C} {T : WireSys D}
    {F : TFun C D} (f : S.EmbOver F T)
    {X Y Z : C}

theorem pair_pre_l (X : C) (g : Mor Y Z) (x) :
    f.pair X Y (S.pre (X ◁ₐ g) x) = T.pre (F X ◁ₐ F.map g) (f.pair X Z x) := by
  rw [pair_pre, F.map_aid]

theorem pair_pre_r (g : Mor X Y) (Z : C) (x) :
    f.pair X Z (S.pre (g ▷ₐ Z) x) = T.pre (F.map g ▷ₐ F Z) (f.pair Y Z x) := by
  rw [pair_pre, F.map_aid]

theorem pair_map_l (X : C) (g : Mor Y Z) (x) :
    f.pair X Z (S.map (X ◁ₐ g) x) = T.map (F X ◁ₐ F.map g) (f.pair X Y x) := by
  rw [pair_map, F.map_aid]

theorem pair_map_r (g : Mor X Y) (Z : C) (x) :
    f.pair Y Z (S.map (g ▷ₐ Z) x) = T.map (F.map g ▷ₐ F Z) (f.pair X Z x) := by
  rw [pair_map, F.map_aid]

theorem pair_rk (x) : rk (f.pair X Y x) = rk x := by
  rw [RankHom.rk_apply,pair_scale,one_mul]

theorem pair_inj (X Y) : Function.Injective (f.pair X Y) :=
  (f.pair X Y).injective (by simp)

theorem pair_le (X Y) {x y} : f.pair X Y x ≤ f.pair X Y y ↔ x ≤ y :=
  (f.pair X Y).le_iff_le (by simp) x y

theorem pair_iso (X Y) : Isometry (f.pair X Y) :=
  isometry_iff_dist_eq.mpr fun x y => by
    rw [dist_eq_rdist, dist_eq_rdist, RankHom.rdist_apply,pair_scale,one_mul]

theorem triple_via_pair (x z) (h :
    f.pair (X ⊗ₒ Y) Z x = T.map ((F.mul X Y).hom ▷ₐ F Z) z) :
    f.triple X Y Z (S.map (tAssoc ..).hom x) = T.map (tAssoc ..).hom z := by
  apply T.map_hom_injective (tripleMul F X Y Z)
  rw [map_triple, f.app_map, tripleMul_hom, ← T.map_seq, ← F.assoc, T.map_seq,
    ← h, T.map_seq, map_pair]

end WireSys.EmbOver

namespace FundamentalCurve.Ledger.Page.Holds
variable {C : Ac.{0}} [Tensor C] {S : WireSys C}
  {E : Ledger S} {a : E.Page} {d : ℝ} {w : NNReal} {X Y : C}

theorem jet_iso (h : a.Holds d) (hw : d ≤ w) (i : IsoA X Y) (x) :
    a.jet w (S.map i.hom x) = S.map (i.hom ▷ₐ E.T w) (a.jet w x) := by
  refine le_antisymm ?_ (h.inc hw i.hom le_rfl)
  let j := i.tensor (.refl (E.T w))
  rw [← S.map_inv_le_iff j]
  exact (h.inc hw i.inv (S.map_inv_hom i x).le).trans (S.map_inv_hom j _).ge

end FundamentalCurve.Ledger.Page.Holds
end OAI.NumberTheory.Langlands
