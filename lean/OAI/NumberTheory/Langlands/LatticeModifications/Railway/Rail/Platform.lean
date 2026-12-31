module

public import OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail
public import OAI.NumberTheory.Langlands.LatticeModifications.LoftLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
import OAI.NumberTheory.Langlands.AG.StrongIso

/-! The marker orientation on a supported rail is shared with a linked rail. -/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail
open AG Space uBranch

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p] [PerfectRing k p]
  {n : ℕ} {E : Type} [Finite E] {σ : E ≃ E}
  {a t l : ℕ} {w u v : List (Step n E)}
  {T I Y W : Space k} {beam : I ⟶ T} {tie : Y ⟶ T} {seat : W ⟶ I}
  {start : T ⟶ latSpace p k n E} {M : (isoJet.gd p k n E (range a t)).Action start}
  {r : MarkRange w a t l} {s : MarkRange u a t l}
  (R : Rail σ r beam tie seat M)


abbrev out : W ⟶ uAtlas p k σ w l := seat ≫ R.arm
abbrev gate : W ⟶ Y ×ₛ latSpace p k n E :=
  prod.lift R.read (R.out ≫ returnLeg.base ..)

lemma portal_cart :
    IsPullback R.node R.gate (portal ..) (prod.map R.stop (𝟙 _)) := by
  have h : IsPullback (prod.map R.stop (𝟙 (latSpace p k n E))) prod.fst prod.fst R.stop :=
    by
      rw [← IsPullback.flip_iff]
      exact .of_bot (prod.isPullback ..) rfl (prod.isPullback ..)
  refine .of_bot R.read_cart.flip (prod.hom_ext R.read_cart.w.symm ?_) h
  exact (R.cartW.w.symm =≫ returnLeg.base ..)

variable {R} {S : Rail σ s beam tie seat M}

lemma Linked.portal_cart (z : R.Linked S) :
    IsPullback S.node R.gate (portal ..) (prod.map S.stop (𝟙 _)) := by
  unfold gate out
  rw [z.read,Category.assoc,z.base]
  exact S.portal_cart

lemma Linked.finish (z : R.Linked S) :
    R.stop ≫ finish (bounded.ι ..) = S.stop ≫ finish (bounded.ι ..) := by
  change R.stop ≫ bounded.path .. ≫ chain.tgt .. = S.stop ≫ bounded.path .. ≫ chain.tgt ..
  rw [← R.cartY.w_assoc,z.tgt,S.cartY.w_assoc]

lemma Linked.clasp (z : R.Linked S) :
    R.node ≫ clasp .. = S.node ≫ clasp .. := by
  change R.node ≫ pieceProject .. ≫ returnLeg.clutch .. = S.node ≫ pieceProject .. ≫ _
  rw [← R.cartW.w_assoc,z.clutch,S.cartW.w_assoc]


variable [ChowBM k] [Biv (Space k)] [JetOrientation p k n E] [JetOrientationLaws p k n E]
  [JetHomotopy p k n E] [MarkerOrientation p k n E] [MarkerOrientationLaws p k n E]
  [LoftLaw p k n E]

variable (R) in
def beta : Op R.gate := (orient ..).base R.portal_cart

lemma Linked.beta (z : R.Linked S) :
    (orient ..).base z.portal_cart = R.beta := by
  have p := pb_map_portal t l R.stop (show R.stop ≫ bounded.ι .. = _ from rfl)
  let i := IsPullback.isoIsPullback _ _ p R.portal_cart
  have e : i.hom ≫ R.node = map _ _ _ rfl := IsPullback.isoIsPullback_hom_fst ..
  have h : IsPullback i.hom (portal ..) R.gate (𝟙 _) :=
    .of_horiz_isIso ⟨(IsPullback.isoIsPullback_hom_snd ..).trans (Category.comp_id _).symm⟩
  have k' : IsPullback (i.hom ≫ S.node) (portal ..) (portal ..) (prod.map S.stop (𝟙 _)) :=
    by simpa only [Category.id_comp] using h.paste_horiz z.portal_cart
  have b := orient_base r (bounded.ι_mapsBounded.comp R.stop) s bounded.ι_mapsBounded
    (MarkerOrientationLaws.calibrated s bounded.ι_mapsBounded).rep
    S.stop z.finish.symm _ (by rw [Category.assoc,← z.clasp,← Category.assoc,e]; rfl)
    (by rw [Category.assoc,← z.key,← Category.assoc,e]; rfl)
    k'

  rw [← MarkerOrientationLaws.base r bounded.ι_mapsBounded R.stop rfl] at b
  have g : IsPullback i.inv R.gate (portal ..) (𝟙 _) :=
    .of_horiz_isIso ⟨(IsPullback.isoIsPullback_inv_snd ..).trans (Category.comp_id _).symm⟩
  have a := congrArg (fun x => Op.base x g) b

  rw [Op.base_base,Op.base_base] at a
  exact (Op.base_congr _ (Iso.inv_hom_id_assoc i _).symm (Category.id_comp _).symm).trans
    (a.trans (Op.base_congr _ (IsPullback.isoIsPullback_inv_fst _ _ p R.portal_cart)
      (Category.id_comp _)))
end OAI.NumberTheory.Langlands.LatticeModifications.Railway.Rail
