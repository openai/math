module

public import OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg.Cupola
public import OAI.NumberTheory.Langlands.LatticeModifications.Acyclic
import OAI.NumberTheory.Langlands.LatticeModifications.AtlasAction
import OAI.NumberTheory.Langlands.AG.GD.Action.Shunt
public import OAI.NumberTheory.Langlands.AG.ChowDescent
public import OAI.NumberTheory.Langlands.AG.ChowHomotopy
public import OAI.NumberTheory.Langlands.AG.AffineEtale
public import OAI.NumberTheory.Langlands.AG.ChowModel
public import OAI.NumberTheory.Langlands.LatticeModifications.Battery
import OAI.NumberTheory.Langlands.LatticeModifications.Sap
import OAI.NumberTheory.Langlands.LatticeModifications.EdgeJet
import OAI.NumberTheory.Langlands.AG.Classify
import OAI.NumberTheory.Langlands.AG.Finite

/-! # Detection after adjoining returning frames

As in `Dome`, with coefficients; some of that proof repeated here so as
not to trigger a rebuild of Dome's users.
-/

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg

open Langlands
open Langlands.AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [ZeroCast k p]
  [PerfectRing k p] {n : ℕ} {E : Type} [Finite E] {σ : Equiv.Perm E} {w : List (Step n E)}
  {X Y : Space k}

open isoJet

variable {R : CommAlgCat.{0} k} [PerfectRing R p]

private lemma primer {l : ℕ∞} (hl : 0 < l) (x : uAtlas p k σ w l R) :
    ∃ c : isoJet p k n E (1 : ℕ) R, Wired σ c ∧ (src ..).app c = x.base := by
  let a := (lower (show ↑(1 : ℕ) ≤ l from Order.add_one_le_of_lt hl)).app x.clutch
  have ha : (gd p k n E (1 : ℕ)).Edge a x.base x.path.tgt :=
    ⟨(src_lower_app ..).trans x.start, (tgt_lower_app ..).trans x.finish⟩
  obtain ⟨j,hj⟩ := chain.exists_edge x.path (1 : ℕ)
  have h := ha.comp hj.inv
  exact ⟨_, h.tgt.trans (x.src.trans (congrArg (latSpace.F p k n 1 σ).app h.src.symm)), h.src⟩

private lemma lamp {l : ℕ∞} (hl : 0 < l) (x : Spec R ⟶ uAtlas p k σ w l) :
    ∃ q : Spec R ⟶ sap p k n σ 0 (1 : ℕ), q ≫ sap.cell .. = x ≫ returnLeg.base .. := by
  obtain ⟨c, h, e⟩ := primer hl (x.app (𝟙 R))
  refine ⟨ofPoint ⟨(c, _), ⟨Within.refl .., canCarry_src c, (carry_src _).trans h⟩⟩, ext_spec ?_⟩
  erw [Space.comp_app,ofPoint_id]; exact e

private lemma promote {x y : latSpace p k n E R} {j}
    (h : (gd p k n E (1 : ℕ)).Edge j x y) (m : ℕ∞) :
    ∃ j, (gd p k n E m).Edge j x y := by
  obtain ⟨L,rfl⟩ := Lats.pt_bijective.surjective x
  obtain ⟨M,rfl⟩ := Lats.pt_bijective.surjective y
  obtain ⟨g,e,-⟩ := edge_exists_pt (L := L) (M := M) rfl rfl h (by simp)
  exact ⟨_,edge_pt rfl rfl e⟩

private lemma see_action [ChowBM k] [Biv (Space k)] {L : Space k} {G : GD L}
    {f : X ⟶ L} (P : G.Action f)
    (h : BAcyclic G.src) (py : BProper Y.toPt) (α : Coeff Y X) :
    see P.action α = see (pb.snd ..) α := by
  let g := pb.snd G.src f
  have bg : BAcyclic g := h.base (pb.isPullback ..)
  obtain ⟨β,(b : see g β = _)⟩ :=
    (bg.bijective (auxiliary py X).rep (prod.map_fst_pb g Y).flip).surjective (see P.action α)
  rw [← b]
  let s : X ⟶ pb G.src f := pb.lift (f ≫ G.id) (𝟙 _) (Space.hom_ext fun _ _ => G.src_id _)
  have es : s ≫ P.action = 𝟙 _ := Space.hom_ext fun _ _ => P.act_id ..
  apply_fun (see s) at b
  rw [← see_comp, ← see_comp, es, show s ≫ g = 𝟙 _ from rfl,
    see_id,see_id] at b
  rw [b]

variable [ChowBM k] [Biv (Space k)] [Orientation k] [AffineHomotopyAPI k]

private lemma test (p : ℕ) [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
    (py : BProper Y.toPt) {α β : Coeff Y X}
    (h : ∀ (R : CommAlgCat.{0} k) [PerfectRing R p] (y : Spec R ⟶ X),
      see y α = see y β) : α = β := by
  apply Op.ext_of_exists
  intro T _ u
  obtain ⟨S,_,f,hf⟩ := spec_basis p T
  have e : see u α = see u β :=
    (hf.bijective (auxiliary py T).rep (prod.map_fst_pb f Y).flip).injective
      (show see _ _ = see _ _ from by rw [← see_comp, ← see_comp]; exact h ..)
  unfold see at e
  exact ⟨_,_,_,(prod.map_fst_pb u Y).flip, fun _ => by rw [← Op.base_eval, ← Op.base_eval,e]⟩

variable [LangAPI k] [IntegralLang p n E] [DescentAPI k] [AffineEtaleAPI k]
  [ChowModelAPI k] [FlatBasic k] [TargetLocal (k := k) FiniteMap]

private lemma detect {l : ℕ} (hl : 0 < l)
    (py : BProper Y.toPt) (m : ℕ∞)
    {α β : Coeff Y (uAtlas p k σ w l)}
    (h : ∀ (R : CommAlgCat.{0} k) [PerfectRing R p] (x : Spec R ⟶ uAtlas p k σ w l)
      (j : Spec R ⟶ isoJet p k n E m),
      j ≫ isoJet.src .. = (Spec R).toPt ≫ latSpace.stdHom .. →
      j ≫ isoJet.tgt .. = x ≫ returnLeg.base .. →
      see x α = see x β) : α = β := by
  have ht : 0 < (↑(1 : ℕ) : ℕ∞) := by simp
  have r : (↑(1 : ℕ) : ℕ∞) + (0 : ℕ) + (0 : ℕ) ≤ (1 : ℕ) := by simp
  let g := oak.ooze p k n σ 0 (1 : ℕ) (1 : ℕ)
  obtain ⟨fg,eg⟩ := oak.ooze_geo p k n σ ht r
  have bg : BProper g := fg.proper.universallyClosed.bproper
    (fg.affine.bsmooth_etale eg).rep
  have sg := oak.ooze_surj p k n σ ht r
  apply test p py
  intro R _ x
  obtain ⟨q,e⟩ := lamp (by exact_mod_cast hl) x
  have s := pb.isPullback g q
  have surj : Function.Surjective (ptMap (pb.snd g q)) := by
    rw [← Set.range_eq_univ, s.flip.range_ptMap, Set.range_eq_univ.mpr sg, Set.preimage_univ]
  refine op_injective_proper (bg.base s) surj (prod.map_fst_pb _ _).flip ?_
  change see _ _ = see _ _
  apply test p py
  intro S _ z
  rw [← see_comp, ← see_comp, ← see_comp, ← see_comp]
  let L := latSpace.std p n E S
  let a := (pb.fst g q).app (z.app (𝟙 S))
  let j := (oak.key ..).app a
  have hj : (gd p k n E (1 : ℕ)).Edge j L ((sap.cell ..).app (g.app a)) :=
    ⟨(oak.fits a).std,rfl⟩
  obtain ⟨u,hu⟩ := promote hj m
  refine h _ _ (ofPoint u) (ext_spec ?_) ?_
  · erw [Space.comp_app,ofPoint_id]; exact hu.src
  · simp only [Category.assoc] at e ⊢
    rw [← e, ← s.w_assoc]
    apply ext_spec
    erw [Space.comp_app,ofPoint_id]; exact hu.tgt


variable (p k n E)

public lemma cupola [JetAcyclic p k n E] : Cupola k p n E where
  detect {σ w l} hl {X Y} py {j} s α β h := by
    let m := l + w.length + w.length
    have hm : 0 < m := by unfold m; omega
    let P := uAtlas.action p k σ (show uAtlas.Room w l m by simp [uAtlas.Room,m])
    apply detect hl py m
    intro R _ y i a b
    have w : (i ≫ isoJet.reverse ..) ≫ (isoJet.gd p k n E m).src = y ≫ returnLeg.base .. := by
      change _ ≫ isoJet.src .. = _
      simpa using b
    have ey := P.shunt_over _ _ w
    change _ = _ ≫ isoJet.tgt .. at ey
    simp [a] at ey
    have hz := (JetAcyclic.acyclic (p := p) (k := k) (n := n) (E := E) hm).src
    have el : see (P.shunt _ _ w) α = see (P.shunt _ _ w) β := by
      rw [← s.lift_fst _ _ ey, see_comp, h, ← see_comp]
    unfold GD.Action.shunt at el
    erw [see_comp,see_action P hz py α, ← see_comp, pb.lift_snd,
      see_comp,see_action P hz py β, ← see_comp,pb.lift_snd] at el
    exact el

end OAI.NumberTheory.Langlands.LatticeModifications.IntegralPeg
