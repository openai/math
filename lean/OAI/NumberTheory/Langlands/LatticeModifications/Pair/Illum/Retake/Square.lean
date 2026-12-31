module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Gear.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.PaidFrame

/-!
# A comparison at a tagged cell with gel (toward pairing's system of probes)

Work on the money-side frames; take zeroth cohomology only once after forming
a gelled square. Thus we remember which enhanced comparison yields this match.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Retake

open DG _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {H J : Heart} {Y : Mint H} {Z : Mint J} {y : Y.Tails} {z : Z.Tails}
  {V : AF H.C J.C} {C D : DGCat.{0}} [Stable C] [Stable D]

/-- Tags at distinguished objects match across an enhanced comparison's flash. -/
@[expose]
public def Match (p : Postage Y Z V) (l : Gear C Y.metal.C)
    (F : Gear C D) (k : Gear D Z.metal.C)
    {x : C.triCat.ac} {s : D.triCat.ac} {a : H.C} {b : J.C}
    (w : Mor (F.ac x) s) (t : Mor (Y.H0 (l.ac x)) a)
    (u : Mor (Z.H0 (k.ac s)) b) (m : Mor b (V a)) : Prop :=
  ∃ g : PrismGel p l F k,
    (g.flash.app x).hom ≫ₐ Z.H0.map (k.ac.map w) ≫ₐ u ≫ₐ m = V.map t

/-- Value of a money tag. -/
public abbrev ticket (y : Y.Tails) {x : Y.metal.C.Obj} {a : H.C}
    (t : x ⟶ Y.up.obj a) : Mor (Y.H0 x) a :=
  Y.H0.map t ≫ₐ (y.settle.app a).hom

variable (c : Currency y z V)

-- Apply zeroth cohomology to one composite and settle.
private lemma cash {a : H.C} {b : J.C} {r : Y.metal.C.triCat.ac}
    {s o : Z.metal.C.triCat.ac}
    {t : Mor r (Y.rise a)} {u : Mor o (Z.rise b)} {m : Mor b (V a)}
    {i : Mor (c.pays.send.ac r) s} {d : Mor s o}
    (h : i ≫ₐ d ≫ₐ u ≫ₐ Z.rise.map m =
        c.pays.send.ac.map t ≫ₐ (c.up.app a).hom) :
    ((c.h.app r).hom ≫ₐ Z.H0.map i) ≫ₐ Z.H0.map d ≫ₐ
      (Z.H0.map u ≫ₐ (z.settle.app b).hom) ≫ₐ m =
      V.map (Y.H0.map t ≫ₐ (y.settle.app a).hom) := by
  have l := z.settle.natural m
  have n := c.h.natural t
  rw [AF.seq_map, AF.seq_map] at n
  erw [Mor.seq_assoc, Mor.seq_assoc, ← l, AF.seq_map Z.rise]
  have e := congrArg Z.H0.map h
  erw [AF.map_seq, AF.map_seq, AF.map_seq, AF.map_seq] at e
  erw [← Mor.seq_assoc (Z.H0.map u), ← Mor.seq_assoc (Z.H0.map d),
    ← Mor.seq_assoc (Z.H0.map i), e,
    Mor.seq_assoc, ← Mor.seq_assoc, ← n, Mor.seq_assoc, c.settle, ← V.map_seq]

variable [Gear.Gels]

-- `l`, `k` are viewers; `L` and `K` are strips and `P` the strip
-- after posting. `q` compares through the lamp square.
private lemma link
    {l L : Gear C Y.metal.C} {P : Gear C Z.metal.C}
    {F : Gear C D} {k K : Gear D Z.metal.C}
    {x : C.Obj} {s : D.Obj} {a : H.C} {b : J.C}
    {w : F.h.obj x ⟶ s}
    {t : l.h.obj x ⟶ Y.up.obj a} {u : k.h.obj s ⟶ Z.up.obj b}
    {m : b ⟶ V a}
    {i j e q}
    (h : L.Gel l i) (g : K.Gel k j) (d : P.Gel (L.seq c.pays.send) e)
    (r : (F.seq K).Gel P q)
    (sq : (q.app x).hom ≫
      ((e.app x).hom ≫ c.post.h.map ((i.app x).hom ≫ t)) ≫ (c.up.app a).hom =
      K.h.map w ≫ ((j.app s).hom ≫ u) ≫ Z.up.map m) :
    Match c.pays l F k w (ticket y t) (ticket z u) m := by
  let bwd := e ≪≫ Functor.isoWhiskerRight i c.pays.send.h
  let cmp := (q ≪≫ bwd).symm ≪≫ Functor.isoWhiskerLeft F.h j
  have gel := (r.trans (d.trans (h.post c.pays.send))).symm.trans (g.pre F)
  have key : (cmp.app x).hom ≫ k.h.map w ≫ u ≫ Z.up.map m =
      c.post.h.map t ≫ (c.up.app a).hom := by
    change (((q ≪≫ bwd).app x).inv ≫ j.hom.app _) ≫ _ = _
    erw [Category.assoc, Iso.inv_comp_eq, ← NatTrans.naturality_assoc]
    change _ = ((q.app x).hom ≫ (e.app x).hom ≫ _) ≫ _
    erw [Functor.map_comp, Category.assoc, Category.assoc, Category.assoc] at sq
    erw [Category.assoc, Category.assoc]
    exact sq.symm
  exact ⟨⟨cmp, gel⟩, cash c key⟩

open Probe

section
variable {σ : Type} {d : σ → ℕ} {G : Graph}

/-- A frame linked to the viewer at a distinguished cell, with tag `t`. -/
@[expose]
public def Linked (Y : Mint H)
    (L : Light C Y.metal d) (R : Roll G (Line ℚ d) H.C) (g : G.Rep C.Obj)
    (x p) (u : R.live x p) (l : Gear C Y.metal.C)
    (t : l.h.obj (g.obj x) ⟶ Y.up.obj (R.obj x p)) : Prop :=
  ∃ (a : Light.Frame L (R.post Y.up) g) (i : (Gear.strip L p).h ≅ l.h),
    (Gear.strip L p).Gel l i ∧
      (a.iso x p u).hom = (i.app _).hom ≫ t

omit [Stable C] [Gear.Gels] in
public lemma Linked.pre {G' : Graph} (f : G'.Map G) (x : G'.Obj)
    {L : Light C Y.metal d} {R : Roll G (Line ℚ d) H.C} {g : G.Rep C.Obj} {p u l t}
    (h : Linked Y L R g (f.obj x) p u l t) :
    Linked Y L (R.pre f) (g.pre f) x p u l t := by
  obtain ⟨a, i, h⟩ := h
  exact ⟨a.fpre f, i, h⟩
end

/-- The match furnished by a square on two lamps, with traced frames at a
distinguished cell. On the old side (`L`), post the lamp and its frame.
On the new side (`K`), frame is followed by a roll match. -/
public theorem square
    {ι σ : Type} [Fintype σ] [SealLaw] [PricingAPI] [PrismLaw]
    {lab : Lab ι} {A : Scene lab} {n : Seal.Mode} {d : σ → ℕ}
    {L : Light (A.sec n).C Y.metal d} {K : Light D Z.metal d}
    {F : (A.sec n).C ⟶ D} {g : A.seed.Rep D.Obj}
    {R : Roll A.seed (Line ℚ d) H.C} {S : Roll A.seed (Line ℚ d) J.C}
    (ha : A.Ready) (w : (A.gen n).post F.h ≅ g)
    (e : S.Match (R.post (us V)))
    (pos : (Z.metal.portrait d).Positive ((R.post (us V)).post Z.up))
    {m : Lab.Stencil σ ι} (cov : m.Covers lab)
    {r s} (h₁ : (Light.post L c.post).Shines lab m (A.sec n).P.price r)
    (h₂ : Light.Shines (F ≫ K) lab m (A.sec n).P.price s)
    {l : Gear (A.sec n).C Y.metal.C} {k : Gear D Z.metal.C}
    {x p} (live : R.live x p)
    {t u}
    (lhs : Linked Y L R (A.gen n) x p live l t)
    (rhs : Linked Z K S g x p (e.live live) k u) :
    Match c.pays l (.ofMap F) k (w.hom.app x)
      (ticket y t) (ticket z u) (e.iso x p live).hom := by
  obtain ⟨a, i, old, ta⟩ := lhs
  obtain ⟨b, j, new, ub⟩ := rhs
  obtain ⟨q, _, gel⟩ := Gear.lampSquare ha z.metal w pos
    (c.forward a) (b.usingMatch (e.post Z.up)) cov h₁ h₂
  refine link c old new (Gear.Gels.tracePost L c.post p) (gel p) ?_
  erw [← ta, ← ub]
  exact q.line_sq x p live

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Retake
