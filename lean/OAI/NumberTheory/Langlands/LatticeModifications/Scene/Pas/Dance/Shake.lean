module

public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas.Tango
import OAI.NumberTheory.Langlands.PerformanceRuffle
import OAI.NumberTheory.Langlands.AcReassociation

/-! # Shaking the action -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas.Dance

open _root_.CategoryTheory DG Filter Orch Active
open scoped Ac

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

variable {ι : Type} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
  {D : DGCat.{0}} [Stable D] {B C : Ac.{0}} [Tensor B]
  {i : (A.sec m).C ⟶ D} {t : Concert D B}
  {F : AF B C} {M : Type} {T : Orch C B} {s : T.Sound}
  {c : Camera t.data T M}
  {z : (ActionA.regular B).ModData (T.action s) F}
  {R : Store.{0}} {N : Ac.{0}} {r : A.seed.Carriage N} {j : AF N B}
  {p : Pas (F := F) i c r j} {V : z.active.Vault R}
  {ρ : R.Region} {rank : B → ℝ}
  {v : p.Script}

variable {a b : B} (d : p.Dance V ρ rank)

abbrev eye (n) := (acFunctor i.rep.h).seq (c.obs n)

abbrev ray (x n l) (a) := (d.pair.seq (c.bridge n)).grow z (p.row x n l) a

abbrev stage (a x) := d.play.data.obj a ((A.gen m).seat x)

def Speaks (x) (f : Mor (F a) (F b)) (g : Mor (d.stage a x) (d.stage b x)) :=
  ∀ n l, (eye (i := i) (c := c) n).map g ≫ₐ d.ray x n l b =
    d.ray x n l a ≫ₐ z.active.wl _ f

variable (tr : p.Tracks V v)
include tr

lemma piece (x n l a) : Piece (d.ray x n l a) := by
  obtain ⟨r,e⟩ := z.aug_piece (tr.piece x n l) a
  let g := (d.pair.seq (c.bridge n)).go a ((A.gen m).seat x)
  exact ⟨r ≫ₐ g.inv, by
    erw [ray,Bridge.grow,Mor.seq_assoc,raₐ% e]
    exact g.hom_inv⟩

variable [DirectedStore R] {q : Lab.Prices ι D} {k : ℝ}
  (ac : A.Acoustic m) (hi : A.Runs m q k i)
  (span : ∀ a, ∃ e, rank a = rank (j e))
include ac hi span

lemma back {x} {f : Mor (F a) (F b)} {f' g g'}
    (h : d.Speaks x f g) (h' : d.Speaks x f' g') (e : f ≫ₐ f' = aid _) :
    g ≫ₐ g' = aid _ := by
  apply tr.detect ac hi (d.seeds span _ _) (d.seeds span _ _)
  refine (tr.high x).mono fun n l => ?_
  change (eye (i := i) (c := c) n).map _ = (eye (i := i) (c := c) n).map _
  apply (d.piece tr x n l a).cancel
  rw [AF.map_seq,AF.map_aid,Mor.seq_assoc,h',raₐ% h, ← Active.wl_seq,e]
  simp

lemma spoke (x) (u : IsoA (F a) (F b))
    (h : V.holds ρ u.hom) (h' : V.holds ρ u.inv) :
    ∃ v : IsoA (d.stage a x) (d.stage b x), d.Speaks x u.hom v.hom := by
  obtain ⟨_,p⟩ := d.shift x u.hom h
  obtain ⟨_,r⟩ := d.shift x u.inv h'
  exact ⟨⟨_,_,d.back tr ac hi span p r u.hom_inv,d.back tr ac hi span r p u.inv_hom⟩,p⟩

lemma spoke_edge {x y} (e : A.seed.edge x y)
    {f : Mor (F a) (F b)} {g l}
    (xg : d.Speaks x f g) (yl : d.Speaks y f l)
    (h : ∀ n p q, z.active.Commute (v.edge e n p q) f) :
    (d.play.data.obj a).map ((A.gen m).speak e) ≫ₐ l =
      g ≫ₐ (d.play.data.obj b).map ((A.gen m).speak e) := by
  apply tr.detect ac hi (d.seeds span _ _) (d.seeds span _ _)
  refine ((tr.high x).and (tr.high y)).mono fun n ⟨r,t⟩ => ?_
  let o := eye (i := i) (c := c) n
  have k a : o.map ((d.play.data.obj a).map ((A.gen m).speak e)) ≫ₐ d.ray y n t a =
      d.ray x n r a ≫ₐ z.active.wr (v.edge e n r t) a :=
    (d.pair.seq (c.bridge n)).grow_obj z (tr.edge e n r t) a
  change o.map _ = o.map _
  apply (d.piece tr y n t b).cancel
  rw [AF.map_seq,AF.map_seq,Mor.seq_assoc,Mor.seq_assoc,yl, raₐ% k,k,
    raₐ% xg,(h n r t).eq]

variable (w : R.Region → IsoA (F a) (F b))
  (hw : ∀ᶠ t in R.tails, V.holds (ρ \ t) (w t).hom ∧ V.holds (ρ \ t) (w t).inv)

include hw

lemma wiggle (x) :
    ∃ u : R.Region → IsoA (d.stage a x) (d.stage b x),
      ∀ᶠ t in R.tails, d.Speaks x (w t).hom (u t).hom := by
  have h : ∀ᶠ t in R.tails,
      ∃ f : IsoA (d.stage a x) (d.stage b x), d.Speaks x (w t).hom f.hom :=
    hw.mono fun _ ⟨u,j⟩ => d.spoke tr ac hi span _ _ (V.mono sdiff_le _ u) (V.mono sdiff_le _ j)
  obtain ⟨_,f,-⟩ := h.exists
  let : Nonempty (IsoA (d.stage a x) (d.stage b x)) := ⟨f⟩
  exact ⟨fun t => Classical.epsilon fun u => d.Speaks x (w t).hom u.hom,
    h.mono fun _ k => Classical.epsilon_spec k⟩

lemma shake [SealLaw] (ch : p.Choreography V ρ v) :
    ∃ u : R.Region → ∀ x, IsoA (d.play.action x a) (d.play.action x b),
      (∀ {x y} (f : Mor x y), ∀ᶠ t in R.tails,
        d.play.action.map f (aid a) ≫ₐ (u t y).hom = (u t x).hom ≫ₐ d.play.action.map f (aid b)) ∧
      (∀ x, ∀ᶠ t in R.tails, d.Speaks x (w t).hom (u t _).hom) := by
  choose j e using d.wiggle tr ac hi span w hw
  obtain ⟨u,k,l⟩ := ac.ruffle R.stageMist d.play d.inner a b (fun t x => j x t) (by
    intro x y g
    obtain ⟨r,t,h⟩ := ch.edge g
    refine ((e x).and ((e y).and (hw.and t.eventually_le))).mono fun s ⟨f,i,b,m⟩ =>
      d.spoke_edge tr ac hi span g f i fun _ _ _ => V.commute (h ..) b.1 ?_
    exact (disjoint_sdiff_self_right.mono_left m).sup_left
      (disjoint_compl_left.mono_right sdiff_le))
  refine ⟨u, ?_, fun x => ((l x).and (e x)).mono fun t ⟨h,p⟩ => h.symm ▸ p⟩
  intro x y f
  refine (k f).mono fun t g => ?_
  unfold Performance.action
  rw [action_aid,action_aid]
  exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Scene.Pas.Dance
