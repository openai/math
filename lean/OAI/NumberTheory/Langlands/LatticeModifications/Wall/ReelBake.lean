module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Kiln
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shrine
import OAI.NumberTheory.Langlands.LatticeModifications.BranchPerfect
import OAI.NumberTheory.Langlands.AG.RedCore
import OAI.NumberTheory.Langlands.AG.ClosedReduced

/-!
# Sending the palette cap to the shrine
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Set _root_.CategoryTheory AG Space

private lemma discrete_ample {k : Type} [Field k] [ChartedAPI k]
    {B : Space k} (h : PerfectQP B) : ∃ L : ELine (GD.discrete B), Ample L.val := by
  obtain ⟨L,e⟩ := h.exists_ample
  let M : EQC (GD.discrete B) := {
    val := L.sheaf
    act {A x y} _ h := by
      have : x = y := h.src.symm.trans h.tgt
      subst y
      exact LinearMap.id
    act_bij {A x y} _ h := by
      have : x = y := h.src.symm.trans h.tgt
      subst y
      exact Function.bijective_id
    act_act {A x y z} _ _ _ h i _ _ v := by
      have e : x = y := h.src.symm.trans h.tgt
      have d : y = z := i.src.symm.trans i.tgt
      subst z y
      rfl
    map_act {A T x y x' y'} _ _ _ h h' _ _ _ _ := by
      have e : x = y := h.src.symm.trans h.tgt
      have d : x' = y' := h'.src.symm.trans h'.tgt
      cases e
      cases d
      rfl
  }
  exact ⟨⟨M,L.isLine⟩,e⟩

variable {R : Roster} {S : Shape R} {a : ℕ} {q q' : Eon}

class Shape.Hearth (S : Shape R) : Prop where
  home (i : R.I) (a : ℕ) : PerfectQP (S.shrine i a)
  uc (i : R.I) (a : ℕ) : UniversallyClosed (toPt (S.shrine i a))

private lemma polar_return {k : Type} [Field k] {X B : Space k} {G : GD X} {f g : X ⟶ B}
    (F : GD.Map G (GD.discrete B) f) (P : GD.Map G (GD.discrete B) g) (e : g = f)
    (L : ELine (GD.discrete B)) :
    Nonempty ((L.pull F).sheaf ≅ (L.pull P).sheaf) := by
  subst g
  have : F.arr = P.arr := by
    ext A x
    exact (F.src x).trans (P.src x).symm
  cases F; cases P; cases this
  exact ⟨Iso.refl _⟩

variable [ChartedAPI R.k]
namespace Eon.Valid

variable (h : q.Valid S a) (h' : q'.Valid S a) (e : q ≤ q') (i : R.I)

lemma Cairn.temple [S.Hearth] (c : h.Cairn h' e i) : (h.lowerMap h' e i).Temple := by
  let t : GD.Refuge (h.lowerMap h' e i) :=
    ⟨_,Shape.Hearth.home i a,Shape.Hearth.uc i a,c.r,c.zar,_,
      (h'.assignedMap i).lift _ c.src,⟨.ofEq c.tgt c.arr⟩⟩
  obtain ⟨L,ha⟩ := discrete_ample t.pqp
  exact ⟨L.pull (h.assignedMap i),t,L,ha,polar_return _ (c.r.map.trans (h.assignedMap i))
    c.section_eq L⟩

private lemma charted_closed {k : Type} [Field k] [ChartedAPI k] {X Y : Space k}
    {f : X ⟶ Y} (hf : ClosedImm f) (hx : Reduced X) (hy : Charted Y) : Charted X := by
  let v := Y.red (range (ptMap f))
  have c := hf.universallyClosed.isClosed_range
  have hv := hy.red_closed c
  have := hf.mono
  have := hv.mono
  obtain ⟨g,e⟩ := hf.exists_lift (reduced_red _) v.ι (range_red _).subset
  obtain ⟨l,d⟩ := hv.exists_lift hx f (range_red _).symm.subset
  refine (hy.red c.isLocallyClosed).of_iso ⟨l,g,?_,?_⟩
  · rw [← cancel_mono f,Category.assoc,e,d,Category.id_comp]
  · rw [← cancel_mono v.ι,Category.assoc,d,e,Category.id_comp]

variable [ReelBase R] [WrapAPI R.k] [CourtyardAPI R.k]

lemma piece_charted : Charted (h.piece i) := by
  obtain ⟨u⟩ := WrapAPI.wrap (ReelBase.branch h i)
  refine charted_closed u.classifier.closedImm ?_ (h.reed_valid i Unit).chart
  have hs := (S.atlas_pqp q.l).qcSepScheme
  have hp := (S.atlas_pqp q.l).charted.isPerfect R.p
  have : PerfectLocal R.p (marked.piece R.p R.k R.σ (S.profile i).word a).space :=
    inferInstanceAs (PerfectLocal _ (bounded ..))
  have : PerfectLocal R.p (uBranch.piece R.p R.k R.σ (S.profile i).word a q.t q.m) :=
    perfectLocal_pb ..
  have : PerfectLocal R.p (h.piece i) := perfectLocal_pb ..
  exact PerfectLocal.reduced R.p

variable [GD.TempleAPI R.k]

open Mint

omit [ChartedAPI R.k] [CourtyardAPI R.k] in
lemma via_marker {X : Space R.k} {G : GD X}
    {f : S.atlas q.l ⟶ X} {F : (S.gd q.l).Map G f}
    (hf : ((h.ppAct i).map.trans F).Temple) (α : Type) [Finite α] :
    Node.Kiln ((h.beacon i α).trans F) := by
  let P := h.ppAct i
  let Q := palette.action P α
  obtain ⟨u⟩ := palette.exists_multi (ReelBase.branch h i) α
  have j := u.equivariant P
  let inc := (h.node i α).capIncl.trans (Reed.repeatMap Q)
  obtain ⟨v,d,e,t⟩ := j.cart_over.cover u.classifier.closedImm (reduced_red _) inc (by
    rw [u.range_mark]
    exact (range_red _).subset)
  apply (hf.pre (d.trans (palette.copy_fst P α).map)).congr
  · change (v ≫ prod.fst) ≫ h.project i ≫ f = _
    rw [Category.assoc, ← Category.assoc prod.fst]
    change v ≫ palette.copies (h.project i) α ≫ f = _
    rw [← u.classifier.w,Category.assoc, ← Category.assoc v,e]
    rfl
  · change d.arr ≫ j.map.arr ≫ Q.map.arr ≫ F.arr = _
    rw [← Category.assoc,t]
    simp only [inc,GD.Map.trans,Category.assoc]
    rw [← Category.assoc (Reed.repeatMap Q).arr, Reed.repeat_arr]
    rfl

variable [LandAPI S] [AmpleAPI] [GD.TileAPI R.k] [ScanAPI R]

lemma Cairn.baked [S.Hearth] (c : h.Cairn h' e i) (b : S.Bright q.l)
    (α : Type) [Finite α] : h.Baked h' e i α := by
  have p := (c.temple h h' e i).post_affine b.floor
    (h.ppAct i).cart (h.piece_charted i)
    (ReelBase.branch h i).finiteMap.affine
  let r := h.down h' e i α
  have t := via_marker h' i (F := S.forgetMap r.eqv.le)
    (p.congr (h.lower_snd h' e i) rfl) α
  unfold Baked Node.Kiln
  unfold Node.Kiln at t
  apply t.congr
  · ext A y; exact (r.base _).symm
  · ext A x
    refine Reframe.Arrow.ext (r.base _).symm ?_
    change Shape.Actor.lower r.eqv.le (Shape.Actor.lower le_rfl x.val.actor) =
      Shape.Actor.lower le_rfl (Shape.Actor.lower r.eqv.le x.val.actor)
    simp only [Shape.Actor.lower_refl]

end Eon.Valid

lemma oven [ReelBase R] [WrapAPI R.k] [CourtyardAPI R.k] [GD.TempleAPI R.k]
    [∀ S : Shape R, LandAPI S] [AmpleAPI] [GD.TileAPI R.k] [ScanAPI R]
    [∀ S : Shape R, S.Hearth] [∀ S : Shape R, S.CairnLaw] : Oven R where
  baked b i α _ x := by
    obtain ⟨n,h⟩ := Shape.CairnLaw.reach x.2.1 i
    filter_upwards [Filter.eventually_ge_atTop x, Years.eventually_large n] with y e p
    obtain ⟨c⟩ := h y.2.1 e p.1
    exact ⟨e,c.baked _ _ _ _ (b.mono x.2.2) α⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
