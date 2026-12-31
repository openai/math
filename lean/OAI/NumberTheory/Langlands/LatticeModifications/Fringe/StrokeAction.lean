module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fringe.Force
public import OAI.NumberTheory.Langlands.AG.GD.Action

/-!
# Equivariant action descent
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Fringe

open AG Space _root_.CategoryTheory

variable {k : Type} [CommRing k] {X Y : Space k} {G : GD X} {H : GD Y}
  {A B : CommAlgCat.{0} k}

variable {p : ℕ} [Fact p.Prime] [ZeroCast k p] [PerfectRing k p]
  {I : Type} {Z : I → Space k} {f : ∀ i, Z i ⟶ X}

namespace Stroke

section
variable {M : QC X} {s : Stroke G M} {g : Y ⟶ X}

lemma rise (P : G.Action g) {x : Y A} {y a} (h : G.Edge a (g.app x) y) :
    ∃ z b, P.gd.Edge b x z ∧ g.app z = y ∧ P.map.arr.app b = a :=
  ⟨P.act a x h.src,⟨(a,x),h.src⟩,⟨rfl,rfl⟩,(P.app_act ..).trans h.tgt,rfl⟩

variable (s) (P : G.Action g) (N : EQC P.gd) (e : sub g M ≅ N.val)

def Matches : Prop :=
  ∀ {A} {x y : Y A} {a} (h : P.gd.Edge a x y) v,
    e.hom.app y (s.run (h.push P.map) v) = N.act h (e.hom.app x v)

variable {s P N e}

lemma Matches.atLift (hs : Matches s P N e) (x : Y A) : s.LawsAt (g.app x) := by
  have inj (x : Y A) : Function.Injective (e.hom.app x) :=
    Function.LeftInverse.injective (g := e.inv.app x) (fun v => by simp)
  constructor
  · intro v
    apply inj x
    change e.hom.app x (s.run ((P.gd.edge_id x).push P.map) v) = _
    rw [hs (P.gd.edge_id x),N.act_id]
  · intro y z a b c h i j eq v
    obtain ⟨y,a,ha,rfl,rfl⟩ := rise P h
    obtain ⟨z,b,hb,rfl,rfl⟩ := rise P i
    have e' : P.map.arr.app (P.gd.comp a b (ha.link hb)) = c := (P.map.comp ..).trans eq
    clear eq
    subst c
    apply inj z
    rw [hs hb,hs ha,hs (ha.comp hb)]
    exact N.act_act ha hb (ha.comp hb) rfl _
end

variable [PerfectLocal p X] [PerfectLocal p G.arr]
  (F : Force p f) (P : ∀ i, G.Action (f i))

set_option backward.isDefEq.respectTransparency.types false in
include F in
lemma system_desc {M : QC X} (m : M.IsBundle) (N : ∀ i, EQC (P i).gd)
    (e : ∀ i, sub (f i) M ≅ (N i).val) :
    ∃ (s : Stroke G M) (hs : s.Laws), ∀ i,
      Nonempty ((EQC.pull (P i).map).obj (s.system hs) ≅ N i) := by
  have wf : Whole (fun i => (P i).map.arr) := F (fun i => (pb.isPullback G.src (f i)).flip)
  let t (i) : Stroke (P i).gd (N i).val := of (N i)
  have leg (i) {A} (a : (P i).gd.arr A) := GD.Edge.push (a := a) ⟨rfl,rfl⟩ (P i).map
  obtain ⟨s,eq⟩ := interpolate (M := M) (wf (m.pull G.src) (m.pull G.tgt)).2
    (fun i => (P i).gd.src ≫ f i) (fun i => (P i).gd.tgt ≫ f i) (fun i => leg i)
    (fun i => (QC.pull (P i).gd.src).map (e i).hom ≫ (t i).mark ≫
      (QC.pull (P i).gd.tgt).map (e i).inv)
  have h (i) : s.Matches (P i) (N i) (e i) := by
    rintro A x y a ⟨rfl,rfl⟩ v
    change (e i).hom.app _ ((s.probe (x := (P i).gd.src ≫ f i)
      (y := (P i).gd.tgt ≫ f i) (leg i)).app a v) = _
    rw [eq]
    simp
    rfl
  exact ⟨s,laws F m (fun i => Matches.atLift (h i)),fun i => ⟨EQC.mkIso (e i) (h i)⟩⟩

include F in
lemma iso_desc {M N : EQC G} (m : M.val.IsBundle) (n : N.val.IsBundle)
    (e : ∀ i, (EQC.pull (P i).map).obj M ≅ (EQC.pull (P i).map).obj N) :
    Nonempty (M ≅ N) := by
  obtain ⟨u,hu⟩ := (F.whole m n).2 (fun i => (e i).hom.hom)
  obtain ⟨v,hv⟩ := (F.whole n m).2 (fun i => (e i).inv.hom)
  have um (i) : (QC.pull (f i)).map u = (e i).hom.hom := congrFun hu i
  have vm (i) : (QC.pull (f i)).map v = (e i).inv.hom := congrFun hv i
  have a : u ≫ v = 𝟙 _ := by
    apply (F.whole m m).1
    funext i
    beta_reduce
    rw [Functor.map_comp,um,vm,CategoryTheory.Functor.map_id]
    exact congrArg EQC.Hom.hom (e i).hom_inv_id
  have b : v ≫ u = 𝟙 _ := by
    apply (F.whole n n).1
    funext i
    beta_reduce
    rw [Functor.map_comp,vm,um,CategoryTheory.Functor.map_id]
    exact congrArg EQC.Hom.hom (e i).inv_hom_id
  refine ⟨EQC.mkIso ⟨u,v,a,b⟩ (respects F (s := of M) (t := of N) (u := u) m n ?_)⟩
  intro i A x y a h z
  obtain ⟨y,a,h',rfl,rfl⟩ := rise (P i) h
  change ((QC.pull (f i)).map u).app y _ = (N.act h) (((QC.pull (f i)).map u).app x z)
  rw [um]
  exact (e i).hom.app_act h' z

end Stroke

lemma eclass (a : EPic G) : ∃ l : ELine G, l.cls = a := Quotient.exists_rep a
lemma pclass (a : Pic X) : ∃ l : QC.Line X, l.cls = a := Quotient.exists_rep a

namespace Force

variable [PerfectLocal p X] [PerfectLocal p G.arr]

lemma epic_inj (F : Force p f) (P : ∀ i, G.Action (f i))
    {a b : EPic G} (h : ∀ i, EPic.pull (P i).map a = EPic.pull (P i).map b) : a = b := by
  obtain ⟨l,rfl⟩ := eclass a
  obtain ⟨m,rfl⟩ := eclass b
  rw [ELine.cls_eq_iff]
  simp only [EPic.pull_cls, ELine.cls_eq_iff] at h
  exact Stroke.iso_desc F P l.isLine.isBundle m.isLine.isBundle (fun i => (h i).some)

lemma epic_lift (F : Force p f) (P : ∀ i, G.Action (f i))
    (a : ∀ i, EPic (P i).gd) (c : Pic X)
    (h : ∀ i, Pic.pull (f i) c = EPic.forget _ (a i)) :
    ∃ b, ∀ i, EPic.pull (P i).map b = a i := by
  obtain ⟨l,rfl⟩ := pclass c
  choose m hm using fun i => eclass (a i)
  have e (i) : Nonempty ((l.pull (f i)).sheaf ≅ (m i).val.sheaf) :=
    (QC.Line.cls_eq_iff ..).mp (by simpa only [← hm] using! h i)
  obtain ⟨s,hs,r⟩ := Stroke.system_desc F P l.isLine.isBundle (fun i => (m i).sheaf)
    (fun i => (e i).some)
  exact ⟨ELine.cls ⟨s.system hs,l.isLine⟩, fun i => by rw [← hm]; exact ELine.cls_eq (r i).some⟩

end Force

end OAI.NumberTheory.Langlands.LatticeModifications.Fringe
