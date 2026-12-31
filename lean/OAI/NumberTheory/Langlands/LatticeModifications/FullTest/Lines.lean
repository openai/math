module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Show
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Taut
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Route.LabRoute
import OAI.NumberTheory.Langlands.LatticeModifications.Stairs

/-!
# Guying a common pencil across testers

Given a common rank one packet, choose fresh axes around it and rebase the grid atlas
to that packet. This gives shared high pencils in the economic and full testers,
and *raw comparisons* from the packet to the origin pencil terms. These comparisons
are inverted in both testers and compatible in live readings.

Used for comparing tester evaluations on those individual packets. The line doesn't
in general go literally through the packet: its origin term has extra axis factors,
and here we use the origin vacuum comparisons.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Stock

open PIT Supply Program DG _root_.CategoryTheory Taut Cube
variable {I : Type} {M : Machine I} {S : Stock M} [Serre.Available.{0}]

/-- An arrow between common packets, mapped by a common representative and
inverted in both. -/
def Shared {a b} (p : S.E.program.ok a) (p' : S.OK a)
    (q : S.E.program.ok b) (q' : S.OK b) :=
  ∃ f, S.E.program.Go false a b f ∧ S.book.Go false a b f ∧
    IsIso (S.E.program.test.gen.map (S.E.program.arrow ⟨_,p⟩ ⟨_,q⟩ f)) ∧
    IsIso (S.test.gen.map (S.book.arrow ⟨_,p'⟩ ⟨_,q'⟩ f))

lemma Lit.shared [RoofLaw] (k : S.Lit)
    {a b} (p : S.E.program.ok a) (p' : S.OK a) (q : S.E.program.ok b) (q' : S.OK b)
    (l : a.tag.width ≤ b.tag.width)
    (w : Conveys (e := S.E) ⟨_,p⟩ ⟨_,q⟩) :
    Shared p p' q q' := by
  obtain ⟨g,h,u⟩ := w
  let f := S.E.program.rep g
  have e : S.E.program.arrow ⟨_,p⟩ ⟨_,q⟩ f = g := S.E.program.arrow_rep g
  have t := S.E.program.go_rep g
  have r : S.book.Go false a b f := go l (Loom.uses t)
  let g' := S.book.arrow ⟨_,p'⟩ ⟨_,q'⟩ f
  refine ⟨f,t,r,e.symm ▸ h,S.test.unit_of_null_cube (beam g') ?_ rod⟩
  refine (k.detects.floats _).mp ⟨_,.empty,fun x b _ v => ?_⟩
  rintro ⟨d,j⟩
  rw [Test.Reading.apply_tot] at j
  refine j (acyclic _ ?_)
  have i : S.spot x ⟨_,p'⟩ := d (⊥ : Vtx 1)
  have o : S.spot x ⟨_,q'⟩ := d (⊤ : Vtx 1)
  have i' : Dom (e := S.E) x ⟨_,p⟩ := ⟨i.use,i.white⟩
  have o' : Dom (e := S.E) x ⟨_,q⟩ := ⟨o.use,o.white⟩
  have s : S.arrow x.sheet g' = look S.reader x g := by
    rw [← e]
    exact (v.arrow i o r).trans ((k.verified.proper b.toOK).arrow i' o' t).symm
  change IsIso (S.arrow x.sheet g')
  rw [s]
  exact u (Upper.audited_full k.basic k.rise k.verified b.stamp)
    ⟨x,b.toOK,rfl⟩ i' o'

end Stock

open Stock PIT Supply Emission _root_.CategoryTheory DG Probe

/-- Covers and enters on a translated axis. -/
lemma translated {F : Face} {v : Lab.Stencil F F}
    (h : v.dir = (F.window F).dir) :
    v.Covers F.cone ∧ v.route.Enters F.cone F.cone := by
  have u : Lab.Route.ofRat v.mat = Lab.Route.id _ := by
    have e := F.window_route F
    rw [Face.route_self, Lab.Stencil.route, show (F.window F).origin = 0 from rfl,
      map_zero,map_zero,neg_zero,Lab.Route.shift_zero,Lab.Route.id_comp] at e
    rw [show v.mat = (F.window F).mat by unfold Lab.Stencil.mat; rw [h], e]
  rw [Lab.Stencil.Covers, Lab.Stencil.route,u,Lab.Route.comp_id]
  refine ⟨fun z a => ⟨z + Lab.rc (Lab.qr v.origin),?_,by simp⟩,
    .of_maps fun z a => ?_⟩
  · change F.cone.Pos (Lab.im _)
    simpa using (show F.cone.Pos (Lab.im z) from a)
  · change F.cone.Pos (Lab.im _)
    simpa using (show F.cone.Pos (Lab.im z) from a)

namespace Show
variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
    {P : Bonus.Port K T} {s : ℕ → ℕ} {π : (I → Tokens) → Prop}
    (h : Show P s π)

local notation "S" => stock P π

include h
variable [GridLaw]

lemma rebase {a} (p : (S).E.program.ok a) (p' : (S).OK a)
    (r : rank P.M P.U a.box = 1) :
    ∃ v, v.dir = (P.F.window P.F).dir ∧
    ∃ (A : Atlas P.M (P.F.degrees s)), ∃ θ,
      (S).Ray v A a.tag θ ∧ A.origin = a.box := by
  obtain ⟨A,θ,l,j,_⟩ := h.axis _ p'.usage
  let B := { A with origin := a.box }
  let v := (S).E.stencil a.tag θ
  have e : v.dir = (P.F.window P.F).dir := by
    rw [l.prism.stencil]; rfl
  have sub : ∀ᶠ i in P.U.f, B.whole i ⊆ a.box.use i ∪ A.whole i :=
    .of_forall fun _ => Finset.union_subset_union Finset.Subset.rfl Finset.subset_union_right
  refine ⟨v,e,B,θ,h.lit.ray
    { stencil := rfl
      paneled := l.prism.paneled
      used := (p'.usage.union l.prism.used).mono sub
      policy := h.lit.ideal.mono (h.lit.ideal.union p'.policy l.prism.policy) sub
      licit := { l.prism.licit with
        origin := (S).E.ok_iff.mp p
        rank := r
        fresh := fun b => j.mono fun i d => d.mono_right ?_ } }
    (by rw [e]; exact l.dir),rfl⟩
  let := Fintype.ofFinite P.F
  exact fun _ t => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨b,Finset.mem_univ _,t⟩)

lemma line [RoofLaw] (k : Littoral.Press (S).w (S).v)
    {a} (p : (S).E.program.ok a) (p' : (S).OK a)
    (r : rank P.M P.U a.box = 1) :
    ∃ v : Lab.Stencil P.F P.F, v.Covers P.F.cone ∧
      let d := P.F.degrees s
      ∃ (l : (small P).test.Pencil d v) (m : (studio P π).test.Pencil d v),
      (studio P π).High m ∧
      ∃ (w : ((small P).film l).Match ((studio P π).film m)) (t : Line ℚ d)
        (f : (⟨_,p⟩ : (small P).test.Packet) ⟶ l.f.obj t)
        (g : (⟨_,p'⟩ : (studio P π).test.Packet) ⟶ m.f.obj t),
        IsIso ((small P).test.gen.map f) ∧ IsIso ((studio P π).test.gen.map g) ∧
        ∀ i, (small P).roll.live i ⟨_,p⟩ →
          ∃ h : ((studio P π).film m).live i t, (small P).roll.map i f ≫ (w.iso i t h).hom = (studio P π).roll.map i g := by
  obtain ⟨v,e,A,θ,l,orig⟩ := h.rebase p p' r
  obtain ⟨cv,en⟩ := translated e
  let w : ((small P).film l.ready.pencil).Match ((studio P π).film l.pencil) :=
    ⟨id,fun _ _ _ => .refl _,
      fun i _ _ f x y => (Category.comp_id _).trans
        ((l.map_eq (h.context i) f (h.spot x) (h.spot y)).symm.trans (Category.id_comp _).symm),
      fun _ _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm⟩
  have z : (A.sheet a.tag θ 0).tag = a.tag := by simp [Atlas.sheet,Atlas.tag]
  obtain ⟨u,x,y,i,j⟩ := h.lit.shared p p' (l.ready.ok 0) (l.ok 0) (by rw [z])
    (Taut.tied (p := ⟨_,p⟩) (q := ⟨_,l.ready.ok 0⟩) k h.lit.basic l.prism.licit (by rw [orig]) rfl)
  refine ⟨v,cv,l.ready.pencil,l.pencil,h.correct.high l.pencil en,w,bundle _ 0,
    (S).E.program.arrow ⟨_,p⟩ ⟨_,l.ready.ok 0⟩ u, (S).book.arrow _ _ u,i,j,fun b t => ?_⟩
  have n : (roll P π).live b (l.packet 0) := by
    change P.F.White ((ctx b).sheet.tag + (A.sheet a.tag θ 0).tag).width
    rw [z]; exact t
  have s := h.spot (p := ⟨_,p'⟩) (a := b) t
  have v := h.spot n
  have c := h.context b
  refine ⟨n,?_⟩
  change (Taut.look (S).reader (ctx b) ((S).E.program.arrow ⟨_,p⟩ ⟨_,l.ready.ok 0⟩ u)) ≫
      𝟙 _ = (S).arrow (ctx b).sheet ((S).book.arrow ⟨_,p'⟩ (l.packet 0) u)
  rw [Category.comp_id]
  have i' : Taut.Dom (ctx b) (e := (S).E) ⟨_,p⟩ := ⟨s.use,s.white⟩
  have j' : Taut.Dom (ctx b) (e := (S).E) ⟨_,l.ready.ok 0⟩ := ⟨v.use,v.white⟩
  exact ((h.lit.verified.proper c).arrow i' j' x).trans
      ((h.det.page _ c).arrow s v y).symm

end Show
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
