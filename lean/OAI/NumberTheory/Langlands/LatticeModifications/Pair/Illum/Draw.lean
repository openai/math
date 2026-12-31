module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.MoveAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera

/-!
# Drawing calculus; peering
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open DG _root_.CategoryTheory Emission Supply PIT
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

namespace Gear.Draw

variable {A B C : DGCat.{0}} [Stable A] [Stable B] [Stable C] {E : Ac.{0}}
    {f g h : Gear A B} {Y : AF B.triCat.ac E}
    {x : A.triCat.ac} {a b c : E} {p : IsoA (Y (f.ac x)) a}
    {q : IsoA (Y (g.ac x)) b} {r : IsoA (Y (h.ac x)) c}
    {δ : IsoA a b} {ε : IsoA b c}

variable [Gear.Gels]

lemma symm (d : Draw f g Y p q δ) : Draw g f Y q p δ.symm := by
  obtain ⟨i, w, k⟩ := d
  refine ⟨_, w.symm, (Y.iso ((aiso i).app x)).hom_isIso.cancel_left.mp ?_⟩
  change Y.map _ ≫ₐ Y.map ((aiso i).app x).inv ≫ₐ _ =
    Y.map _ ≫ₐ q.hom ≫ₐ δ.inv
  rw [← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq,
    ← Mor.seq_assoc, k, Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid]

lemma trans (d : Draw f g Y p q δ) (e : Draw g h Y q r ε) :
    Draw f h Y p r (δ.trans ε) := by
  obtain ⟨i, w, k⟩ := d
  obtain ⟨j, t, l⟩ := e
  refine ⟨_, w.trans t, ?_⟩
  change Y.map (((aiso i).app x).hom ≫ₐ ((aiso j).app x).hom) ≫ₐ _ = _
  rw [AF.map_seq, Mor.seq_assoc, l, ← Mor.seq_assoc, k, Mor.seq_assoc, IsoA.trans_hom]

lemma pre (s : Gear C A) {z : C.triCat.ac} (t : IsoA (s.ac z) x)
    (d : Draw f g Y p q δ) :
    Draw (s.seq f) (s.seq g) Y (((f.ac.seq Y).iso t).trans p)
      (((g.ac.seq Y).iso t).trans q) δ := by
  obtain ⟨i, w, k⟩ := d
  refine ⟨_, w.pre s, ?_⟩
  change Y.map (((aiso i).app _).hom) ≫ₐ Y.map (g.ac.map t.hom) ≫ₐ _ =
    (Y.map (f.ac.map t.hom) ≫ₐ _) ≫ₐ _
  erw [← Mor.seq_assoc, ← Y.map_seq, ← (aiso i).natural, Y.map_seq,
    Mor.seq_assoc, k, Mor.seq_assoc]

omit [Gear.Gels] in
lemma resize {a' b'} {δ' : IsoA a' b'} (α : IsoA a a') (β : IsoA b b')
    (eq : δ.hom ≫ₐ β.hom = α.hom ≫ₐ δ'.hom)
    (d : Draw f g Y p q δ) :
    Draw f g Y (p.trans α) (q.trans β) δ' := by
  obtain ⟨i, w, k⟩ := d
  refine ⟨_, w, ?_⟩
  rw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, k, Mor.seq_assoc, eq, Mor.seq_assoc]

omit [Gear.Gels] in
lemma resize_three {a' b' y} {δ' : IsoA a' b'} {r : IsoA (Y (g.ac x)) y} {t : IsoA y b}
    (α : IsoA a a') (β : IsoA b b') (eq : δ.hom ≫ₐ β.hom = α.hom ≫ₐ δ'.hom)
    (d : Draw f g Y p (r.trans t) δ) :
    Draw f g Y (p.trans α) (r.trans (t.trans β)) δ' := by
  rw [← IsoA.trans_assoc]
  exact d.resize α β eq

end Gear.Draw

variable [Gear.Gels]

section
variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}

namespace Focus

variable {F : Face} {m : f.records I} {O : Objective (f.years I) U F m}

lemma distance_gel (g : Focus O) {p q : O.Token} (e : O.test.gen.obj p ≅ O.test.gen.obj q) :
    (g.gaze p).Gel (g.gaze q) (g.distance e) :=
  (Gear.Gels.peer e).pre _

end Focus

namespace StarFinder

variable {F : Face} {m : f.records I} {c : Seal.Mode}
local notation "B" => f.bare U F m c

variable (g : StarFinder f U F m c)

lemma spray {w i j δ} (h : Swing w i j δ) : g.Spray i j δ := by
  induction h with
  | @edge i j δ _ _ e =>
    obtain ⟨u, k, eq⟩ := e
    let v := asIso ((B).test.gen.map u)
    refine ⟨_, g.focus.distance_gel v, ?_⟩
    change ((g.focus.adj v).app _).hom ≫ₐ _ = _
    rw [← g.focus.observe v u rfl, eq]
    exact g.ready.beam (B).root u i.live j.live
  | symm _ h => exact h.symm
  | trans _ _ h e => exact h.trans e

end StarFinder
end

namespace Gear
section

variable {C D E : DGCat.{0}} {F : Gear C D} {x : C.Obj} {y : D.Obj} {a b : E.Obj}

/-- A tagged enhanced comparison, as in Sees. -/
def Peek (F : Gear C D) (i : F.h.obj x ≅ y) (V : Gear C E) (W : Gear D E)
    (p : V.h.obj x ≅ a) (q : W.h.obj y ≅ b) (d : a ≅ b) :=
  ∃ u : F.h ⋙ W.h ≅ V.h, Gel (F.seq W) V u ∧
    u.hom.app x ≫ p.hom = W.h.map i.hom ≫ q.hom ≫ d.inv

variable {i : F.h.obj x ≅ y} {V V' : Gear C E} {W W' : Gear D E}
variable {p : V.h.obj x ≅ a} {q : W.h.obj y ≅ b} {d : a ≅ b}

lemma Peek.change {l : V'.h ≅ V.h} {r : W'.h ≅ W.h}
    (hl : V'.Gel V l) (hr : W'.Gel W r)
    (h : Peek F i V' W' (l.app x ≪≫ p) (r.app y ≪≫ q) d) :
    Peek F i V W p q d := by
  obtain ⟨u, k, e⟩ := h
  refine ⟨_, (hr.symm.pre F).trans (k.trans hl), ?_⟩
  simp only [Iso.trans_hom, Iso.app_hom, Category.assoc] at e
  change ((r.app _).inv ≫ u.hom.app x ≫ l.hom.app x) ≫ _ = _
  erw [Category.assoc, Iso.inv_comp_eq, Category.assoc, e, NatTrans.naturality_assoc]
  rfl

lemma Peek.draw [Stable C] [Stable D] [Stable E] {A : Ac.{0}} (Y : AF E.triCat.ac A)
    (h : Peek F i V W p q d) :
    Draw V (F.seq W) Y (Y.iso (acIso p))
      (((W.ac.seq Y).iso (acIso i)).trans (Y.iso (acIso q)))
      (Y.iso (acIso d)) := by
  obtain ⟨u, k, e⟩ := h
  refine ⟨_, k.symm, ?_⟩
  have t : (u.app x).inv ≫ W.h.map i.hom ≫ q.hom = p.hom ≫ d.hom := by
    erw [Iso.inv_comp_eq, ← Category.assoc, Iso.app_hom, e, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id]
  change Y.map _ ≫ₐ Y.map _ ≫ₐ Y.map _ = Y.map _ ≫ₐ Y.map _
  erw [← AF.map_seq, ← AF.map_seq, ← AF.map_seq]
  exact congrArg (fun f => Y.map f) t

end

open Probe

variable {ι σ : Type} {d : σ → ℕ} {L : Lab ι} {A : Scene L} {m : Seal.Mode}
variable {D : DGCat.{0}} {F : (A.sec m).C ⟶ D} {M : Metal}
  {J : Light (A.sec m).C M d} {K : Light D M d}
  {G : Graph} {R S : Roll G (Line ℚ d) M.C.Obj} {g : G.Rep D.Obj}
  {z : G.Rep (A.sec m).C.Obj}
  {w : z.post F.h ≅ g} {x : Light.Frame J R z} {y : Light.Frame K S g}

omit [Gear.Gels] in
lemma Peek.lamp (e : S.Match R) (p : LampSquare w x (y.usingMatch e))
    (i t) (u : R.live i t) (h : ((ofMap F).seq (strip K t)).Gel (strip J t) (p.line t)) :
    Peek (ofMap F) (Graph.Rep.isoAt w i) (strip J t) (strip K t)
      (x.iso i t u) (y.iso i t (e.live u)) (e.iso i t u).symm :=
  ⟨_, h, p.line_sq i t u⟩

end Gear

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}

namespace Crossing.Handle

variable {r : Crossing f U} (p : r.Handle)

/-- Before converting to Album wires. -/
abbrev Specks (a : r.A) (b : r.B) {s : r.left.Scope} {t : r.right.Scope}
    (i : s.Eye) (j : t.Eye) (δ : IsoA i.raw j.raw) :=
  Gear.Draw (a.focus.gaze i.p) (r.through.seq (b.focus.gaze j.p)) (f.money U).H0
    (a.snap i) (((b.focus.Γ j.p).iso p.atRoot).trans (b.snap j)) δ

omit [Gear.Gels] in
lemma wires {a : r.A} {b : r.B} {s : r.left.Scope} {t : r.right.Scope}
    {i : s.Eye} {j : t.Eye} {δ : IsoA i.raw j.raw} (h : p.Specks a b i j δ) :
    p.Wires a b i j (a.bundleWire b i j δ) :=
  h.resize_three (a.row i) (b.row j) ((IsoA.hom_inv_seq ..).symm)

lemma caught {a : r.A} {b : r.B}
    {i i' : r.left.all.Eye} {j j' : r.right.all.Eye} {w α δ β}
    (l : Swing w i i' α) (h : p.Specks a b i' j' δ) (n : Swing w j' j β) :
    p.Wires a b i j (a.bundleWire b i j (α.trans (δ.trans β))) :=
  wires p ((a.spray l).trans (h.trans ((b.spray n).pre r.through p.atRoot)))

end Crossing.Handle

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
