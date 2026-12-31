module

public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Taut.Beacon
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.KeystoneLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.FullTest.Bow
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.RevWire
import OAI.NumberTheory.Langlands.LatticeModifications.SlideView
import OAI.NumberTheory.Langlands.LatticeModifications.EntryReceipt
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Permit.Tie
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Slide

/-!
# Unit arrow inverted under arbitrary tensor on left
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest

namespace Taut

open PIT _root_.CategoryTheory DG Cube Program Upper

variable {I : Type} {M : Machine I} {S : Stock M} [Serre.Available.{0}]

abbrev Keeping (S : Stock M) := Kept S.E (fun r => r = S.reader)

/-- Seen as isomorphism in all contexts. -/
structure Cushion (p q : S.E.Packet) (f : MX M p.val.box q.val.box) : Prop where
  go : S.E.program.Go false p.val q.val f
  win (x : Context M Idle) : x.OK S.s → Dom x p → Dom x q →
    IsIso (show S.reader.obj (x.sheet*p.val) ⟶ S.reader.obj (x.sheet*q.val) from
      S.reader.map _ _ (f.wl x.sheet.box))

lemma cushion (h : Keeping S) {p q} (u : Conveys p q) :
    ∃ f, Cushion (S := S) p q f := by
  obtain ⟨a,_,k⟩ := u
  refine ⟨_,S.E.program.go_rep a,fun x v i j => ?_⟩
  have w := audited_full h.ready.basic h.ready.rise (h.ready.verified _ rfl) v.stamp
  exact k w ⟨x,v,rfl⟩ i j

def Gold {ι : Type} (e : Edict M Idle ι) (p q : e.Packet)
    (f : MX M p.val.box q.val.box) :=
  IsIso (e.program.test.gen.map (e.program.arrow p q f))

lemma after [RoofLaw] (h : Keeping S) {p q m} (a : Compatible m p) (b : Compatible m q)
    (hm : rk m = 1) (hq : rk q = 1) (d : p.val.tag = q.val.tag)
    {f} (c : Cushion (S := S) p q f) :
    Gold S.E (pair a) (pair b) (f.wl m.val.box) := by
  unfold Gold
  rw [← whisk_arrow a b c.go]
  refine reflect h.flat ?_ _ ?_
  · change S.E.head.lab (_ + p.val.tag) = _
    rw [d]; rfl
  rintro _ rfl u ou i j
  let x : Moor S.E _ := ⟨u,ou,rfl⟩
  have l := permit_signed h.ready.basic (h.ready.verified _ rfl) x.stamp
  have e : x.has m := j.1.mono ((aboard hq).inLeft b)
  let F := beam (S.E.program.arrow p q f)
  have vbit : ∀ v : Vtx 1, v = ⊥ ∨ v = ⊤ := by decide
  have vtx (v) : Compatible m (F.obj v) := by
    rcases vbit v with rfl|rfl
    · exact a
    · exact b
  have spot (v) : x.dom S.E.head (pair (vtx v)) := by
    rcases vbit v with rfl|rfl
    · exact i
    · exact j
  have there (v) : (x.add e).dom S.E.head (F.obj v) :=
    x.dom_add e (vtx v) ((spot v).1.mono ((aboard hm).inRight _)) (spot v)
  have fromiso : IsIso ((l.see (x.add e) F there).map rod) := by
    change IsIso (look S.reader (x.add e).toContext (S.E.program.arrow p q f))
    erw [look,(l.proper _).arrow (there ⊥) (there ⊤) c.go]
    exact c.win _ (x.add e).ok (there ⊥) (there ⊤)
  obtain ⟨z⟩ := l.tie x e F vtx there spot
  exact (NatIso.isIso_map_iff z rod).mp fromiso

theorem cushion_unit [RoofLaw] (h : Keeping S) (k : Littoral.Press S.w S.v)
    {q : S.E.Packet} (hq : rk q = 1) (z : q.val.tag = 0)
    (w : ∀ᶠ i in S.U.f, wt q i = 1) :
    ∃ f, Cushion (S := S) S.E.unit q f := by
  have b := h.ready.basic
  refine cushion h ((insert k b (by exact rank_unit ..) hq z w (Edict.unit_compatible q)).trans
    (.ofIso (Edict.left b q)) fun _ _ j => j.mono (zero_add _) ?_)
  refine (pairIn _).trans (In.join ?_ (?_))
  · rw [addr_unit]; exact In.empty _
  · exact .of_forall fun _ => Finset.Subset.rfl

end Taut
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
/-! Backwards transfer of the unit connectors. -/

namespace OAI.NumberTheory.Langlands.LatticeModifications.FullTest
namespace Taut

open PIT _root_.CategoryTheory DG Program Upper Supply Emission Filter

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {U : UFrame I} {F : Face} {m n : T.Records}

local notation "M" => x.edict m U F
local notation "N" => x.edict n U F

/-- Any legally supported packet shot paid (here only at tag 0). -/
def Waiver {M' : Machine I} (S : Stock M') :=
  ∀ (q : S.E.Packet), q.val.tag = 0 → ∀ g : Shot M' q.val.box, S.E.fired false q.val g

@[implicit_reducible]
def stand (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) : Stock (x.machine m) where
  w := x.wharf m U F
  v := x.viewer m

structure Orbit (x : Years K T) (U : UFrame I) (F : Face) (m n : T.Records) : Prop where
  cover : (m.station U F).TwinCover (x.machine m) (x.machine n).R
  kit : ∀ᶠ i in U.f, m.kit i ≤ n.kit i
  rate : Theme.Rate U F m.kit m.scale n.scale 1

variable (k : Orbit x U F m n)
include k

private lemma earlier {A B}
    (a : Allowed U m.kit F A) (b : Allowed U m.kit F B)
    (c : (M).st.Before A B) : (N).st.Before A B := by
  filter_upwards [k.kit,a.valid,b.valid,c] with i z w u t
  exact (Kit.before_iff z w u).mp t

private lemma travel {c : Context (x.machine m) Idle} (a : c.OK (M).st) :
    Context.OK (N).st («M» := x.machine n)
      ⟨⟨c.stamp.mark,c.stamp.aux⟩,c.pre⟩ := by
  let p := a.parcel
  let z := a.stamp
  refine ⟨⟨z.allowed.enlarge k.kit (fun _ => id),z.mark,z.spare,?_⟩,
    ⟨⟨p.approaches,p.allowed.enlarge k.kit (fun _ => id),p.term⟩,
      p.usage.enlarge k.kit (fun _ => id) (.of_forall fun _ _ => id),
      p.bound⟩,
    earlier k p.allowed z.allowed a.before⟩
  have rt := k.rate c.stamp.mark
    ((z.mark.and z.allowed.valid).mono fun _ w => ⟨w.1.1,w.2⟩)
  have lim := z.factor.div rt one_ne_zero
  rw [div_one] at lim
  refine lim.congr fun i => ?_
  let y := c.stamp.mark i
  let b := (x i).bench.rank (c.stamp.aux i)
  change ((m.scale i).unit y * b) / ((m.scale i).unit y / (n.scale i).unit y) =
    (n.scale i).unit y * b
  rw [div_div_eq_mul_div, div_eq_iff ((m.scale i).unit_pos y).ne']
  ring

variable [Serre.Available.{0}]

open ULPlan

private abbrev sees (x : Years K T) (m : T.Records) (U : UFrame I) (p q : Sheet (x.machine m).N Idle)
    (f : MX (x.machine m) p.box q.box) :
    ((x.viewer m).reader U).obj p ⟶ ((x.viewer m).reader U).obj q :=
  ((x.viewer m).reader U).map p q f

private lemma twin_iso {p q} {f g}
    (t : MX.TwinAt («M» := x.machine m) (R := (x.machine n).R) (M).st f g)
    (h : IsIso (sees x n U p q g)) :
    IsIso (sees x m U p q f) := by
  have a := (x.viewer m).twin_obj k.cover t.holds_src rfl
  have b := (x.viewer m).twin_obj k.cover t.holds_tgt rfl
  have c : sees x m U p q f ≫ (jumpIso (rankedJump b)).hom =
      (jumpIso (rankedJump a)).hom ≫ sees x n U p q g :=
    rankedJump_square a b ((t.viewer k.cover _).mono fun _ e => e.jump)
  exact IsIso.of_isIso_fac_right c

lemma carry {q} (qm : (M).program.ok q) {qn : (N).program.ok q}
    (z : q.tag = 0) (pay : Waiver (stand x U F m)) {g}
    (h : Cushion (S := stand x U F n) (N).unit ⟨_,qn⟩ g) :
    ∃ f, Cushion (S := stand x U F m) (M).unit ⟨_,qm⟩ f ∧
      ∀ᶠ i in U.f, (f.val i ()).Twin (g.val i ()) := by
  let f := g.clone («M» := x.machine n) (x.machine m).R
  have a := (parcel (M).unit).toClear.holds
  have b := qm.toClear.holds
  have t : ∀ᶠ i in U.f, (f.val i ()).Twin (g.val i ()) := by
    filter_upwards [k.cover,a,b] with i l m n
    exact (Mat.twin_clone _ l.symm m n).symm
  have w : MX.TwinAt («M» := x.machine m) (R := (x.machine n).R) (M).st f g :=
    ⟨rfl,rfl,a,b,t.mono fun _ e _ => e⟩
  refine ⟨f,⟨.invited ⟨.extra (.shot (pay ⟨_,qm⟩ z f)),?_,.of_forall fun _ _ _ _ => trivial⟩,?_⟩,t⟩
  · have v := Loom.uses h.go
    filter_upwards [t,v] with i e u
    intro _ v j
    exact (e v j).symm.subst
      (p := fun _ => ((x.machine m).bench i).s.Supports ((M).region i)) (u () v j)
  · intro c o d e
    have ww := w.wl k.cover rfl o.marked.toClear.holds
    refine twin_iso k (p := c.sheet * 1) (q := c.sheet * q) ww ?_
    have r := h.win _ (travel k o)
    refine r ?_ ?_
    · exact ⟨⟨d.1.1,earlier k (parcel (M).unit).allowed o.stamp.allowed d.1.2⟩,d.2⟩
    · exact ⟨⟨e.1.1,earlier k qm.allowed o.stamp.allowed e.1.2⟩,e.2⟩

end Taut
end OAI.NumberTheory.Langlands.LatticeModifications.FullTest
