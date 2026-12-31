module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Recast
public import OAI.NumberTheory.Langlands.BUP.Gather

/-!
# Playing acceleration on a naked seed

Consumer interface: an anchor (how acceleration treats a naked
seed), raw scalar compatibility criterion. We derive how the same
accelerator treats the seed on every spectator.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open DG Filter Pocket Recast
open scoped Ac

variable {I : Type} {U : UFrame I}

namespace Reel

variable {C : I → DGCat.{0}} [∀ i, Stable (C i)] (K : BUP U C)

/-- Casting objects with a bulk witness. -/
structure Film where
  rep (i) : (C i).triCat.ac
  bulk : K.Bulk (fun i => (C i).triCat.unpack (rep i))

variable {K}

abbrev Film.pre (X : Film K) : K.pre.Obj := ⟨_,X.bulk⟩
abbrev Film.get (X : Film K) := K.cat.triCat.pack (K.ob X.pre)

variable (K)

/-- BUP raw arrows. -/
structure Dub where
  map (X Y : Film K) : (∀ i, Mor (X.rep i) (Y.rep i)) → Mor X.get Y.get
  aid (X) : map X X (fun _ => aid _) = aid X.get
  seq (X Y Z f g) : map X Y f ≫ₐ map Y Z g = map X Z (fun i => f i ≫ₐ g i)
  cong (X Y : Film K) {f g} : (∀ᶠ i in U.f, f i = g i) → map X Y f = map X Y g
  sum (X Y : Film K) {n : ℕ} (f : Fin n → ∀ i, Mor (X.rep i) (Y.rep i)) :
    (∑ j, map X Y (f j)) = map X Y (fun i => ∑ j, f j i)
  raw (X Y : Film K) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    ∃ p, map X Y f = K.cat.triCat.packMor (K.q.h.map (X := X.pre) (Y := Y.pre) p) ∧
      ∀ i, (C i).triCat.packMor ((K.eval i).h.map p) = f i

variable [Serre.Available.{0}] {E : I → Ac.{0}} [∀ i, Abel (E i)] {P : ULPlan U E}
    {F : ∀ i, AF (C i).triCat.ac (E i)} {K}

theorem Dub.gather (d : Dub K) (g : K.Gather P F)
    (X Y : Film K) (f : ∀ i, Mor (X.rep i) (Y.rep i)) :
    g.get.map (d.map X Y f) ≫ₐ (g.app Y.pre).hom =
    (g.app X.pre).hom ≫ₐ P.map _ (g.raw Y.pre) (fun i => (F i).map (f i)) := by
  obtain ⟨p,hp,h⟩ := d.raw X Y f
  erw [hp, g.natural p]
  exact congrArg (_ ≫ₐ ·) (P.map_congr _ _ fun i => congrArg (F i).map (h i))

end Reel

open Reel

variable [Serre.Available.{0}] {H : Ac.{0}} [Tensor H] [Abel H] [Measured H]
    [TensorMeasured H] {E : Ac.{0}} [Abel E] [Measured E]
    {F : AF (world U H) E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : DGCat.{0}} [Stable C]

variable (x : Player (unit d r) C.triCat.ac) (K : BUP U (fun _ => C))

abbrev nakedFilm
    (b : K.Bulk (fun _ => C.triCat.unpack x.idol)) : Film K :=
  ⟨fun _ => x.idol, b⟩

structure Reel where
  dub : Dub K
  acc : AF C.triCat.ac K.cat.triCat.ac
  bulk : K.Bulk (fun _ => C.triCat.unpack x.idol)
  rowBulk (v : world U H) : K.Bulk (fun i => C.triCat.unpack (x.act (row d r v i)))
  anchor : IsoA (acc x.idol) (nakedFilm x K bulk).get

namespace Reel

variable {x K} (m : Reel x K)

abbrev naked := nakedFilm x K m.bulk
abbrev useRow (v : world U H) : Film K :=
  ⟨_,m.rowBulk v⟩

def Speaks (f : Mor (unit d r) (unit d r)) (s : I → Mor (unit d r) (unit d r)) : Prop :=
  m.acc.map (x.play f) ≫ₐ m.anchor.hom =
    m.anchor.hom ≫ₐ m.dub.map m.naked m.naked (fun i => x.play (s i))

variable {z : Recast F} {v : world U H}

def Tuned (t : z.Teeth d r v) : Prop :=
  ∀ j l, m.Speaks (t.outMap j ≫ₐ t.inMap l) (fun i => t.outRow i j ≫ₐ t.inRow i l)

def TunesAll (z : Recast F) : Prop :=
  ∀ v, ∃ t : z.Teeth d r v, m.Tuned t

abbrev Riser (v : world U H) := IsoA (m.acc (x.act (passive d r v))) (m.useRow v).get

def Aligned (t : z.Teeth d r v) (e : m.Riser v) : Prop :=
  ∀ j, m.acc.map (x.col (t.outMap j)) ≫ₐ e.hom =
    m.anchor.hom ≫ₐ m.dub.map m.naked (m.useRow v) (fun i => x.col (t.outRow i j))

theorem rise {t : z.Teeth d r v} (h : m.Tuned t) :
    ∃ e, m.Aligned t e := by
  let r := fun j => m.acc.map (x.row (t.inMap j))
  let s := fun j => m.dub.map (m.useRow v) m.naked (fun i => x.row (t.inRow i j))
  refine matrix_pass t.n r _ s _ ((x.keys t.toKeys).map m.acc).total ?_ m.anchor ?_
  · simp only [s, m.dub.seq, m.dub.sum]
    refine Eq.trans ?_ (m.dub.aid _)
    exact m.dub.cong _ _ (t.totalRow.mono fun i hi => x.total _ _ hi)
  · intro j l
    unfold r s
    erw [← m.acc.map_seq, x.col_row, h j l, m.dub.seq]
    refine congrArg (_ ≫ₐ ·) (m.dub.cong _ _ ?_)
    exact Eventually.of_forall (fun _ => (x.col_row ..).symm)

end Reel

end OAI.NumberTheory.Langlands.LatticeModifications.Pair

/-!
# Flash

Accelerated comparison for one view.

* Given player `x`, and acceleration `m` on the naked idol with a key
compatibility (`TunesAll`).
* Given `Eyeline x`, a view, with wire reading.
* Flash: viewer compatibility, gathering from the BUP, with an
isomorphism (two ways to apply acceleration and view).
* Upright: a scalar commutation property of the comparison on the naked idol.
* Then there is a script (rowwise comparison), that reads the accelerated
view after acting by **any** spectator, by whiskering.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair
open DG Filter Pocket Recast Reel
open scoped Ac

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {E : Ac.{0}} [Abel E] [Measured E]
    {F : AF (world U H) E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : DGCat.{0}} [Stable C] {x : Player (unit d r) C.triCat.ac}
    {K : BUP U (fun _ => C)}

variable {m : Reel x K} {z : Recast F} {a : Eyeline x}

structure Flash (m : Reel x K) (z : Recast F) (a : Eyeline x) where
  via : K.Gather (plan U E) (fun _ => a.view)
  square : AI (a.view.seq z.loc) (m.acc.seq via.get)

namespace Flash
variable (t : Flash m z a)

def roll {X : C.triCat.ac} {Y : Film K} (e : IsoA (m.acc X) Y.get) :
    IsoA (z.loc (a.view X)) (t.via.raw Y.pre) :=
  (t.square.app X).trans ((t.via.get.iso e).trans (t.via.app Y.pre))

lemma roll_nat {X Y : C.triCat.ac} {X' Y' : Film K}
    (e : IsoA (m.acc X) X'.get) (g : IsoA (m.acc Y) Y'.get)
    (f : Mor X Y) (f' : ∀ i, Mor (X'.rep i) (Y'.rep i))
    (h : m.acc.map f ≫ₐ g.hom = e.hom ≫ₐ m.dub.map X' Y' f') :
    z.loc.map (a.view.map f) ≫ₐ (t.roll g).hom = (t.roll e).hom ≫ₐ
      (plan U E).map _ (t.via.raw Y'.pre) (fun i => a.view.map (f' i)) := by
  unfold roll
  simp only [IsoA.trans_hom, AF.iso_hom, Mor.seq_assoc]
  erw [← Mor.seq_assoc, t.square.natural f, Mor.seq_assoc]
  refine congrArg (_ ≫ₐ ·) ?_
  erw [← Mor.seq_assoc, ← t.via.get.map_seq, h, t.via.get.map_seq, Mor.seq_assoc, m.dub.gather]

def speed : IsoA (z.loc (F a.wire)) (t.via.raw m.naked.pre) :=
  (z.loc.iso a.fb.naked).trans (t.roll m.anchor)

/-- Nested scalar test, left over the original repeated wire; right
on the repeat of a naked player. -/
def Upright : Prop :=
  ∀ s, z.scalar d r s a.wire ≫ₐ t.speed.hom = t.speed.hom ≫ₐ
    (plan U E).map _ (t.via.raw m.naked.pre) (fun i => a.view.map (x.play (s i)))

variable (a z) in
/-- Directions to implement an acceleration, coming from comparing
solely on the naked idol. -/
abbrev Script := ∀ i, Mor (F (diagonal U (a.wire.rep i))) (F a.wire)

-- z drops
variable (p : Script a)

def speedRight : IsoA (target d r a.wire).get (t.via.raw m.naked.pre) :=
  (plan U E).iso _ _ (fun _ => a.fb.naked)

def raw := (z.source d r a.wire).path (target d r a.wire) p

def Directs : Prop :=
  t.speed.hom = (z.push a.wire).hom ≫ₐ raw (z := z) p ≫ₐ t.speedRight.hom

lemma directs_exists (leg : z.Legal r) :
    ∃ p, t.Directs p := by
  obtain ⟨p,h⟩ := leg.full ((z.push a.wire).inv ≫ₐ t.speed.hom ≫ₐ t.speedRight.inv)
  refine ⟨p, ?_⟩
  unfold Directs raw Track.path
  erw [h, Mor.seq_assoc, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid, IsoA.hom_inv_seq]

lemma central (u : t.Upright) (h : t.Directs p) :
    (z.source d r a.wire).Central (target d r a.wire) (raw (z := z) p) := by
  intro s
  have g : t.speedRight.hom ≫ₐ
      (plan U E).map _ (t.via.raw m.naked.pre) (fun i => a.view.map (x.play (s i))) =
      (target d r a.wire).play s ≫ₐ t.speedRight.hom := by
    unfold Track.play
    change (plan U E).map _ _ _ ≫ₐ _ = _ ≫ₐ (plan U E).map _ _ _
    rw [← ULPlan.map_seq, ← ULPlan.map_seq]
    exact (plan U E).map_congr _ _ (fun i => a.fb.play (s i))
  have eq := u s
  rw [h] at eq
  erw [← Mor.seq_assoc, scalar_push, Mor.seq_assoc, Mor.seq_assoc (z.push a.wire).hom,
    Mor.seq_assoc (raw (z := z) p), g] at eq
  apply t.speedRight.hom_isIso.cancel_right.mp
  erw [Mor.seq_assoc, Mor.seq_assoc (raw (z := z) p)]
  exact (z.push a.wire).hom_isIso.cancel_left.mp eq

variable {v : world U H}

abbrev lamp (v : world U H) :
    IsoA (F (a.wire ⊗ₒ v)) (a.view (x.act (passive d r v))) :=
  a.fb.run.app _

def scene (e : m.Riser v) :
    IsoA (z.loc (F (a.wire ⊗ₒ v))) (t.via.raw (m.useRow v).pre) :=
  (z.loc.iso (lamp v)).trans (t.roll e)

def edited (v : world U H) :
    Mor (z.lift (a.wire ⊗ₒ v)) (t.via.raw (m.useRow v).pre) :=
  (plan U E).map _ _ fun i => A.wr (p i) (diagonal U (v.rep i)) ≫ₐ (lamp (diagonal U (v.rep i))).hom

def Reads : Prop :=
  ∀ (v : world U H), ∃ e : m.Riser v,
    (t.scene e).hom = (z.push (a.wire ⊗ₒ v)).hom ≫ₐ t.edited p v

variable {p} {k : z.Teeth d r v}

lemma scene_col {e : m.Riser v} (h : m.Aligned k e) (j) :
    z.loc.map ((spool d r a.wire).col (k.outMap j)) ≫ₐ (t.scene e).hom =
      t.speed.hom ≫ₐ (plan U E).map _ (t.via.raw (m.useRow v).pre)
        (fun i => a.view.map (x.col (k.outRow i j))) := by
  unfold scene speed
  simp only [IsoA.trans_hom, AF.iso_hom]
  erw [← Mor.seq_assoc, ← z.loc.map_seq, ← a.fb.col (k.outMap j), z.loc.map_seq,
    Mor.seq_assoc, t.roll_nat _ _ _ _ (h j), ← Mor.seq_assoc (z.loc.map a.fb.naked.hom)]

variable (leg : z.Legal r)

def side (v : world U H) :
    Mor ((target d r a.wire).act (ok_tgt d r (leg.amp _) v))
      (t.via.raw (m.useRow v).pre) :=
  (plan U E).map _ _ (fun _ => (lamp _).hom)

lemma edited_eq (v : world U H) :
    t.edited p v = (z.source d r a.wire).wr (target d r a.wire)
      (z.ok_src d r _ v) (ok_tgt d r (leg.amp _) v) p ≫ₐ t.side leg v := by
  unfold Track.wr side
  erw [← ULPlan.map_seq]
  rfl

lemma side_col (b : ∀ i, Mor (unit d r) (row d r v i)) :
    (target d r a.wire).col (ok_tgt d r (leg.amp _) v) b ≫ₐ t.side leg v =
      t.speedRight.hom ≫ₐ (plan U E).map _ (t.via.raw (m.useRow v).pre)
        (fun i => a.view.map (x.col (b i))) := by
  unfold Track.col side
  change _ = (plan U E).map _ _ _ ≫ₐ _
  erw [← ULPlan.map_seq, ← ULPlan.map_seq]
  exact (plan U E).map_congr _ _ fun i => (a.fb.col _).symm

include leg in
theorem reads (u : t.Upright) (h : t.Directs p) (all : m.TunesAll z) :
    t.Reads p := by
  intro v
  obtain ⟨k,hk⟩ := all v
  obtain ⟨e,he⟩ := m.rise hk
  refine ⟨e,?_⟩
  apply (((spool d r a.wire).keys k.toKeys).map z.loc).ext
  intro j
  have square := (z.source d r a.wire).central_col (target d r a.wire)
    (z.ok_src d r _ v) (ok_tgt d r (leg.amp _) v) leg.bank
    k.inRow k.outRow k.totalRow p (t.central _ u h) (fun i => k.outRow i j)
  erw [t.scene_col he j, ← Mor.seq_assoc _ (z.push _).hom, k.compares j,
    t.edited_eq leg v]
  conv_rhs =>
    erw [Mor.seq_assoc, ← Mor.seq_assoc ((z.source d r a.wire).col _ _),
      square, Mor.seq_assoc, t.side_col leg]
  erw [h, Mor.seq_assoc (z.push _).hom, Mor.seq_assoc (raw _)]
  rfl

include leg in
theorem record (u : t.Upright) (all : m.TunesAll z) : ∃ p, t.Reads p := by
  obtain ⟨p,h⟩ := t.directs_exists leg
  exact ⟨_, t.reads leg u h all⟩

end Flash
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
