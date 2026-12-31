module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Embroidery
public import OAI.NumberTheory.Langlands.LatticeModifications.FlameProof
public import OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port.Join
public import OAI.NumberTheory.Langlands.LatticeModifications.Eden
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneCast
public import OAI.NumberTheory.Langlands.LatticeModifications.EntryNoon
import OAI.NumberTheory.Langlands.LatticeModifications.SunDial

/-! # Full and domestic evaluations match relative to positive readings -/

@[expose] public section

noncomputable section


-- Control defeq costs
set_option backward.isDefEq.lazyProjDelta false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port

open _root_.CategoryTheory DG Emission PIT Supply Licence FullTest

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I} [Serre.Available.{0}]
variable (P : Port K T)
variable {s : ℕ → ℕ}
  {Y : Mint P.heart}
  {π : (I → Tokens) → Prop}
  {m : Seal.Mode} {e : P.Extension}

variable [CanvasLaw] {P}

def swell (h : e.Accounted) : P.H.grove.graph.Map P.seed :=
  ⟨fun i => i, fun a => (h.enlarge a).choose⟩

def Monitor.less {z : P.Sibling m e} (w : P.Monitor s Y π z)
    (h : e.Accounted) (v : P.Family m) :
    Watch (P.F.degrees s) Y.metal (((studio P π).roll.post Y.up).pre (swell h))
      (P.A.sec m).P.price ((P.A.gen m).pre P.join) :=
  ⟨w.view,w.display,
    ⟨fun i => ⟨(w.frame.vertex i).iso,(w.frame.vertex i).naturality⟩, by
      intro i j a t l r
      change (_root_.CategoryTheory.NatTrans.app (
        ((stock P π).test.observe Y.metal.C).map (w.view.h.map (P.due m a))) t) ≫ _ = _
      rw [← v.old z h a _ (h.enlarge a).choose_spec]
      exact w.frame.naturality ((swell h).map a) t l r
    ⟩⟩

def lessMatch (h : e.Accounted) {U : Type} [SmallCategory U]
    {l : U ⥤ (small P).test.Packet} {r : U ⥤ (studio P π).test.Packet}
    (mch : ((small P).roll.via l).Match ((studio P π).roll.via r)) :
    ((P.bill.studio.roll.via l).pre P.join).Match
      (((studio P π).roll.via r).pre (swell h)) where
  live := mch.live
  iso := mch.iso
  test := @mch.test
  edge {i j} a t x y := by
    change P.paint a.shoot _ ≫ _ = _
    rw [← (h.enlarge a).choose_spec]
    exact mch.edge ((swell h).map a) t x y

open Supply.Face

omit [CanvasLaw] in
theorem unity_fuel (b : Pair P s π) :
    Fuel (P.F.degrees s) (small P).test ∧ Fuel (P.F.degrees s) (studio P π).test := by
  obtain ⟨l,r,_⟩ := b.shared
  have i (x) : (P.F.window P.F).label x = x := by
    rw [Lab.Stencil.label,window_mat,extendTo_self]
    exact zero_add _
  have j (z) : (P.F.window P.F).route z = z := by
    rw [window_route, route_self]
    rfl
  exact ⟨⟨⟨_,b.validSmall.rich⟩,⟨_,i,j,⟨l⟩⟩,rfl⟩,
    ⟨⟨_,b.valid.rich⟩,⟨_,i,j,⟨r⟩⟩,rfl⟩⟩

variable [Pair.Illum.Gear.Gels]

theorem stitch
    (v : P.bill.studio.Valid P.F.cone (P.F.light s))
    (g : P.H.Coherent)
    (pair : ∀ π, (stock P π).Arsenal s → Pair P s π) :
    P.Embroidered s := by
  intro Y y π armed m e ce z x w σ _ d c l r mch hi u
  have e' := ce.toAccounted
  have fam : P.Family m :=
    ⟨v.ready,v.tiny m,⟨fun _ => Complex.I,fun _ => by simp⟩⟩
  let W := Monitor.less w e' fam
  let X := (v.watch (P.F.degrees s) y x).pre P.join
  obtain ⟨fx,fy⟩ := unity_fuel (pair _ armed)
  have sparse := join_witness g v m
  have pos := hi.positive Y
  obtain ⟨i,b,g,e,r⟩ := Watch.twinSheet X W
    (S := (small P).test) (A := P.A) (l := l) (r := r)
    v.ready y.metal sparse fx fy ((lessMatch e' mch).post Y.up)
    ⟨fun i => pos.live i, fun {i t} => pos.ok (i := i) (t := t)⟩ u
  exact ⟨b,r,fun {_} => ⟨i,g,e⟩⟩

theorem Embroidered.united (h : P.Embroidered s)
    (v : P.bill.studio.Valid P.F.cone (P.F.light s))
    (guy : ∀ π, (stock P π).Arsenal s → ∀ q : Joint P π,
      (small P).test.rank q.left = 1 → Guy P π s q) :
    P.United s := by
  intro Y y π armed m e ce z w x q one
  let X := v.watch (P.F.degrees s) y x
  obtain ⟨c,u,l,r,mch,hi,t,a,b,la,_,eq⟩ := guy π armed q one
  obtain ⟨n,r,-⟩ := h Y y armed ce x w mch hi u
  let i := Functor.isoWhiskerRight n ((evaluation ..).obj t)
  have : IsIso (((P.x.stage P.U).bill P.F P.m).studio.test.gen.map a) := la
  have := X.isIso_arrow a
  have := w.isIso_arrow b
  let f := asIso (X.arrow a)
  let g := asIso (w.arrow b)
  refine ⟨f ≪≫ i ≪≫ g.symm,
    (X.gelArrow a _ rfl).trans ((r t).1.trans (w.gelArrow b _ rfl).symm), fun j d => ?_⟩
  obtain ⟨h,p⟩ := eq j d
  refine (Watch.back (f.app _) (g.app _)
    _ _ (w.iso j _ d) (w.iso j _ h)
    (X.arrow_iso (P.key j) a d (mch.live h)) (w.arrow_iso j b d h)
    (m := 𝟙 _) ?_ _ ((r t).2 j h)).trans (Category.comp_id _)
  refine Eq.trans ?_ (Category.id_comp _).symm
  exact (Y.up.map_comp _ _).symm.trans (congrArg Y.up.map p)

variable [ZenithLaw] [CastLaw] [PaintLaw] {p : P.x.Buttons}

theorem embroider {d} (h : P.x.Age P.U p s d P.F P.m) : P.Embroidered s :=
  stitch (ZenithLaw.polished h).toProduction.valid
    h.hedge_basic.coherent (fun _ => PaintLaw.armed P h)

theorem unified [GuysLaw] {d} (h : P.x.Age P.U p s d P.F P.m) : P.United s :=
  (embroider h).united (ZenithLaw.polished h).toProduction.valid (fun _ => GuysLaw.guy P h)

end OAI.NumberTheory.Langlands.LatticeModifications.Bonus.Port
