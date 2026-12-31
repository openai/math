module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShuttleSouvenir
public import OAI.NumberTheory.Langlands.Price.Bonded
public import OAI.NumberTheory.Langlands.DG.SeqUP

/-!
# Binding on the raw generators
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG
open PIT Supply Lab

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
  {T : DGCat.{0}} [Stable T]

private theorem restrictFull (h : Hinged H v) {A : Type} [SmallCategory A] [Preadditive A]
    (p q : Raw H v ⥤ A) [p.Additive] [q.Additive]
    (e : (caught H v).post p ⟶ (caught H v).post q) :
    ∃ f : p ⟶ q, ∀ a, f.app ((caught H v).obj a) = e.app a := by
  refine ⟨⟨fun a => e.app (index a), fun a b f => ?_⟩, fun _ => rfl⟩
  refine h.naturality ?_ f
  exact @e.naturality (index a) (index b)

private theorem bind_cpx [MoritaLaw] (h : Hinged H v)
    (F G : Enh (cpx (Raw H v)) T)
    (n : ∀ a b, T.NoNeg (F.ob ((cpx.ι _).obj a)) (G.ob ((cpx.ι _).obj b))) :
    ((caught H v).post (cpx.ι _)).Binds F G := by
  rw [Graph.Rep.binds_iff]
  constructor
  · exact fun u w e => (cpx.control T).ext n (fun a => e (index a))
  intro e
  obtain ⟨t,l⟩ := restrictFull h (cpx.ι _ ⋙ F.h) (cpx.ι _ ⋙ G.h) e
  obtain ⟨u,k⟩ := (cpx.control T).lift n t
  exact ⟨u,fun a => (k _).trans (l a)⟩

variable [RoofLaw]

theorem ReadsRaw.binds {D : DGCat.{0}} [Stable D]
    {P : Diag seq (cpx (Raw H v)) → Prop} {j : Enh (cpx (Raw H v)) D}
    {x : H.grove.graph.Rep D.Obj} {F G : Enh D T}
    (r : ReadsRaw x j) (h : Hinged H v) (up : seq.Presents P j)
    (f : seq.Realizes P j F) (g : seq.Realizes P j G)
    (n : ∀ a b, T.NoNeg (F.ob (x.obj a)) (G.ob (x.obj b))) :
    x.Binds F G := by
  apply Graph.Rep.Binds.of_iso _ r.some
  change (((caught H v).post (cpx.ι _)).post j.h).Binds F G
  refine Graph.Rep.Binds.post (bind_cpx h _ _ fun a b => ?_) ((up.up T).bijective _ _ f g)
  exact (n (index a) (index b)).of_iso (F.h.mapIso (Graph.Rep.isoAt r.some.symm (index a)))
    (G.h.mapIso (Graph.Rep.isoAt r.some.symm (index b)))

variable {V : H.st.F.cone.Venue} {W : Graph} {i : W.Obj}
  {x : (H.grove.graph.box W).Rep V.C.Obj} {s : ℕ → ℕ}
  {F G : Enh V.C T} {Q : Price T.triCat}

theorem Souvenir.binds (h : Souvenir H v V x i s) {z}
    (t : z ∈ H.st.F.cone.tube)
    (d : (V.P.price z).DirectComplete) (d' : Q.DirectComplete)
    (f : (V.P.price z).MapBounded Q F.h)
    (g : (V.P.price z).MapBounded Q G.h)
    (n : ∀ a b, T.NoNeg (F.ob ((x.row i).obj a)) (G.ob ((x.row i).obj b))) :
    (x.row i).Binds F G :=
  h.read.binds h.hinged (h.whole t) (f.realizes_pres d d') (g.realizes_pres d d') n

theorem Souvenir.bonded (h : Souvenir H v V x i s) {z}
    (t : z ∈ H.st.F.cone.tube)
    (d : (V.P.price z).DirectComplete) :
    (V.P.price z).Bonded (x.row i) :=
  ⟨fun d' f g n => h.binds t d d' f g n⟩

/-- For bounded maps into a directly complete price, a comparison on raw cells
in a row lifts to an enhanced comparison provided no negative Ext between cell images. -/
theorem Souvenir.iso (h : Souvenir H v V x i s) {z}
    (t : z ∈ H.st.F.cone.tube)
    (d : (V.P.price z).DirectComplete) (d' : Q.DirectComplete)
    (f : (V.P.price z).MapBounded Q F.h)
    (g : (V.P.price z).MapBounded Q G.h)
    (n : ∀ a b, T.NoNeg (F.ob ((x.row i).obj a)) (F.ob ((x.row i).obj b)))
    (e : (x.row i).post F.h ≅ (x.row i).post G.h) :
    ∃ u : F ≅ G, ∀ a, atV u.hom ((x.row i).obj a) = e.hom.app a :=
  (h.bonded t d).lift_iso d' f g n e

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
