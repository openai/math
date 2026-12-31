module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Prior
public import OAI.NumberTheory.Langlands.FundamentalCurve.Slot.Relay
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Slot
open scoped Ac
variable {C : Ac} {X Y Z : C}

lemma square {S : PP C} {X' Y' Z' : C}
    {R : S.pred (bip X Y)} {R' : S.pred (bip X' Y')}
    {a : Mor X Z} {b : Mor Y Z'} {a' : Mor X' Z} {b' : Mor Y' Z'}
    {D : S.pred Z} {E : S.pred Z'}
    (h : IsArrow S.toRawPP R) (h' : IsArrow S.toRawPP R')
    (hD : IsArrow S.toRawPP (link S.toRawPP a a' D))
    (hE : IsArrow S.toRawPP (link S.toRawPP b b' E))
    (T : S.pred (bip Z Z')) (ht : S.image T D ≤ E)
    (hr : R ≤ S.pre (bip.map a b) T) (hr' : R' ≤ S.pre (bip.map a' b') T) :
    S.seq R (link S.toRawPP b b' E) = S.seq (link S.toRawPP a a' D) R' := by
  symm
  apply arrow_eq (seq_arrow hD h') (seq_arrow h hE)
  simp only [pp_chase, pair_link] at ht hr hr' ⊢
  rintro x y' ⟨x',hd,hrx'⟩
  obtain ⟨y,hrx⟩ := total h.1 x
  refine ⟨y,hrx, ht _ ⟨_,hd,?_⟩⟩
  rw [← S.model.pair_sub_pair]
  exact S.model.sub_mem (hr _ _ hrx) (hr' _ _ hrx')

variable [Tensor C] (S : WireSys C)

lemma relR_link (a : Mor X Z) (b : Mor Y Z) (D : S.pred Z) (E : C) :
    relR S (link S.toRawPP a b D) E =
      link S.toRawPP (a ▷ₐ E) (b ▷ₐ E) (S.ten.cyl E D) := by
  rw [relR, link, S.ten.cyl_pre]
  let F := tRight E
  change S.map (F.bipIso _ _).hom (S.pre (F.map (bip.desc a (-b))) _) = _
  rw [S.toPP.map_hom, ← S.toPP.pre_seq, F.bipIso_desc, F.map_neg]
  rfl

private lemma wl_sub (E : C) (a b : Mor X Y) :
    E ◁ₐ (a - b) = E ◁ₐ a - E ◁ₐ b := (tLeft E).map_sub a b

lemma relL_relay (E : C) (a : Mor X Z) (b : Mor Y Z) (L Q J : S.pred Z) :
    relL S E (relay S.toRawPP a b L Q J) ≤ relay S.toRawPP (E ◁ₐ a) (E ◁ₐ b)
      (S.ten.lcyl E L) (S.ten.lcyl E Q) (S.ten.lcyl E J) := by
  rw [relL, relay, S.ten.lcyl_map, ← S.toPP.map_seq]
  apply (S.toPP.map_le_iff ..).mpr
  simp only [joint, S.ten.lcyl_inf, S.ten.lcyl_pre, wl_sub, wl_seq]
  simp only [pp_chase]
  rintro x ⟨⟨l,q⟩,j⟩
  rw [← ModelA.act_seq, ← ModelA.act_seq, ← wl_seq, ← wl_seq,
    bip.map_fst, Mor.seq_aid, bip.map_snd, wl_seq, ModelA.act_seq, pair_relay]
  exact ⟨_,l,q,j⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Slot
