module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.ShuttleSouvenir
public import OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Single
public import OAI.NumberTheory.Langlands.Fractions.DGFractions
import OAI.NumberTheory.Langlands.DG.SeqExtend
import OAI.NumberTheory.Langlands.Price.Scripts

/-!
# Single-price determination from sequence presentation
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG Graph PIT

variable [RoofLaw]

private lemma scripts {R D T : DGCat.{0}} [Stable R] [Stable D] [Stable T]
    {j : Enh R D} {P : Diag seq R → Prop} (h : seq.Presents P j) :
    seq.ScriptUP P j T := by
  obtain ⟨c, f⟩ := h.fractions
  have : Stable (seq.Scripts P) := (seq ⤇ R).stable_full h.stable
  exact c.up h.stops f.isVerdier

variable {I : Type} {M : Machine I} {H : Hedge M} {v : Viewer M}
    {C D : DGCat.{0}} [Stable C] [Stable D]
    {P : Price C.triCat} {Q : Price D.triCat}
    {k : Enh (cpx (Raw H v)) C} {F J : C ⟶ D}

private abbrev castImage (k : Enh (cpx (Raw H v)) C) :=
  (caught H v).post (cpx.ι _ ⋙ k.h)

set_option backward.isDefEq.lazyProjDelta false in
private lemma lift_core
    (h : Hinged H v) (w : Whole P k) (c : P.DirectComplete) (d : Q.DirectComplete)
    (f : P.MapBounded Q F.h) (j : P.MapBounded Q J.h)
    (e : (castImage k).post F.h ≅ (castImage k).post J.h)
    (n : ∀ i b, D.NoNeg (J.h.obj ((castImage k).obj i)) (J.h.obj ((castImage k).obj b))) :
    F = J ∧ ∃ u : F.h ≅ J.h, ∀ i, u.hom.app ((castImage k).obj i) = e.hom.app i := by
  let e' : cpx.ι _ ⋙ (F.rep.comp k).h ≅ cpx.ι _ ⋙ (J.rep.comp k).h :=
    NatIso.ofComponents (fun a => Rep.isoAt e (index a)) (fun {a b} g => by
      apply h.naturality
      intro p
      simp only [Functor.comp_map, DGCat.Obj.comp_h_map]
      exact @e.hom.naturality (index a) (index b) p)
  obtain ⟨l,r⟩ := (cpx.control D).lift_iso
    (fun a b => (n _ (index b)).of_iso ((Rep.isoAt e (index a)).symm) (.refl _)) e'
  obtain ⟨u,hu⟩ := (scripts w).lift_iso
    (f.realizes_pres c d) (j.realizes_pres c d) l
  refine ⟨by simpa only [DMap.mk_rep] using DMap.mk_eq.mpr ⟨u⟩, underlyingIso u, fun i => ?_⟩
  have a := r ((caught H v).obj i)
  rw [← hu, atV_pre] at a
  exact a

omit [RoofLaw] in
private lemma nat_cancel {A B : Type} [Category.{0} A] [Category.{0} B]
    {u v : A ⥤ B} (n : u ≅ v) {X Y} (p : X ≅ Y) (g : u.obj Y ⟶ v.obj Y)
    (e : n.hom.app X = u.map p.hom ≫ g ≫ v.map p.inv) :
    n.hom.app Y = g := by
  rw [← cancel_epi (u.map p.hom), n.hom.naturality, e]
  simp

set_option backward.isDefEq.lazyProjDelta false in
lemma ReadsRaw.lift_seed {x : H.grove.graph.Rep C.Obj}
    (r : ReadsRaw x k) (h : Hinged H v) (w : Whole P k)
    (c : P.DirectComplete) (d : Q.DirectComplete)
    (f : P.MapBounded Q F.h) (j : P.MapBounded Q J.h)
    (e : x.post F.h ≅ x.post J.h)
    (n : ∀ i b, D.NoNeg (J.h.obj (x.obj i)) (J.h.obj (x.obj b))) :
    F = J ∧ ∃ u : F.h ≅ J.h, ∀ i, u.hom.app (x.obj i) = e.hom.app i := by
  obtain ⟨p⟩ := r
  obtain ⟨l,u,v⟩ := lift_core h w c d f j
    (Rep.isoPost p F.h ≪≫ e ≪≫ Rep.isoPost p.symm J.h)
    (fun i b => (n i b).of_iso (J.h.mapIso (Rep.isoAt p.symm i)) (J.h.mapIso (Rep.isoAt p.symm b)))
  exact ⟨l,u,fun i => nat_cancel u (Rep.isoAt p i) _ (v i)⟩

lemma Souvenir.single {G : Graph} [Subsingleton G.Obj]
    {V : H.st.F.cone.Venue} {x : (H.grove.graph.box G).Rep V.C.Obj} {i : G.Obj} {s}
    (h : Souvenir H v V x i s)
    (c : ∀ z ∈ H.st.F.cone.tube, (V.P.price z).DirectComplete) :
    Bedplate.Single ⟨V, x⟩ where
  unique {z} hz {D} _ {_} qc {F J} f j e n := by
    obtain ⟨l,u,k⟩ := h.read.lift_seed h.hinged (h.whole hz) (c _ hz) qc f j
      ((Rep.preF (Graph.row _ _ i)).mapIso e) (fun a b => n (a,i) (b,i))
    refine ⟨l,u,?_⟩
    rintro ⟨a,b⟩
    obtain rfl : b = i := Subsingleton.elim _ _
    exact k a

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
