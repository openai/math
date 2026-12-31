module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Reset
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase.Censor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap

/-!
# A test out of a wire
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase

open ArithmeticIntersections Arith
open scoped Ac

variable {R S : Arith} {C : Ac} [Tensor C] {F : TFun C R.B} {G : TFun C S.B}

/-- A test out of a wire, typically epic. -/
structure Thread (F : TFun C R.B) (X : C) (A : R.C) where
  hom : Mor (F.bundle X).obj A

namespace Thread

variable {X Y : C} {A B : R.C} {A' B' : S.C}

def post (f : Thread F X A) (i : Mor A B) : Thread F X B := ⟨f.hom ≫ₐ i⟩

def Sends (f : Thread F X A) (g : Thread F X B) (i : Mor A B) :=
  f.hom ≫ₐ i = g.hom

def Rows (m : BasedTMap F G) (f : Thread F X A) (g : Thread G X A')
    (i : Mor (m.c A) A') :=
  Patch (m.ciso X).hom i (m.c.map f.hom) g.hom

variable {m : BasedTMap F G}
lemma Rows.seq {f : Thread F X A} {g : Thread G X A'} {h : Thread G X B'}
    {i : Mor (m.c A) A'} {j : Mor A' B'} (p : Rows m f g i) (q : Sends g h j) :
    Rows m f h (i ≫ₐ j) := by
  rw [Rows,Patch,← Mor.seq_assoc,p,Mor.seq_assoc,q]

lemma Rows.post {f : Thread F X A} {g : Thread G X A'}
    {i : Mor (m.c A) A'} {j : Mor (m.c B) B'} {k : Mor A B} {l : Mor A' B'}
    (p : Rows m f g i) (q : Patch i j (m.c.map k) l) :
    Rows m (f.post k) (g.post l) j := by
  simp only [Rows,Thread.post,AF.map_seq]
  exact Patch.seq p q
lemma Sends.post {A₁ A₂ B₁ B₂ : R.C} {f : Thread F X A₁} {g : Thread F X A₂}
    {i : Mor A₁ A₂} {j : Mor B₁ B₂} {k : Mor A₁ B₁} {l : Mor A₂ B₂}
    (p : Sends f g i) (q : Patch i j k l) :
    Sends (f.post k) (g.post l) j := by
  simp only [Sends,Thread.post,Mor.seq_assoc]
  rw [q,← Mor.seq_assoc,p]

def unfurl (F : TFun C R.B) (X Y : C) :
    IsoA (F.bundle (X ⊗ₒ Y)).obj ((F.bundle X).obj ⊗ₒ (F.bundle Y).obj) :=
  R.obj.iso (F.mul X Y).symm
def pad (f : Thread F Y A) (X : C) : Thread F (X ⊗ₒ Y) ((F.bundle X).obj ⊗ₒ A) :=
  ⟨(unfurl F X Y).hom ≫ₐ _ ◁ₐ f.hom⟩

lemma pad_epic {f : Thread F Y A} (h : f.hom.Epic) (X : C) :
    (f.pad X).hom.Epic :=
  (unfurl F X Y).hom_isIso.epic.seq ((R.exact_left (F.bundle X).obj).map_epic h)

lemma Sends.pad {f : Thread F Y A} {g : Thread F Y B} {i : Mor A B}
    (p : Sends f g i) (X : C) : Sends (f.pad X) (g.pad X) ((F.bundle X).obj ◁ₐ i) := by
  simp only [Sends,Thread.pad,Mor.seq_assoc]
  rw [← p]
  exact congrArg _ ((tLeft _).map_seq f.hom i).symm
/-- Pad a row number by X, crossing m. -/
def wing (m : BasedTMap F G) (X : C) (i : Mor (m.c A) A') :
    Mor (m.c ((F.bundle X).obj ⊗ₒ A)) ((G.bundle X).obj ⊗ₒ A') :=
  (m.tc.mul _ _).inv ≫ₐ ((m.ciso X).hom ⊗ₐ i)

lemma wing_patch {i : Mor (m.c A) A'} {j : Mor (m.c B) B'} {k : Mor A B} {l : Mor A' B'}
    (p : Patch i j (m.c.map k) l) (X : C) :
    Patch (wing m X i) (wing m X j) (m.c.map (_ ◁ₐ k)) (_ ◁ₐ l) := by
  have a : Patch (m.tc.mul _ _).hom (m.tc.mul _ _).hom
      (m.c.map (aid (F.bundle X).obj) ⊗ₐ m.c.map k) (m.c.map ((F.bundle X).obj ◁ₐ k)) :=
    m.cT.mul_nat _ _
  rw [AF.map_aid] at a
  exact a.rev.down ((Patch.id _).tensor p)

lemma wing_span (m : BasedTMap F G) (X Y : C) :
    Patch (m.ciso (X ⊗ₒ Y)).hom (wing m X (m.ciso Y).hom)
      (m.c.map (unfurl F X Y).hom) (unfurl G X Y).hom := by
  let i := ((m.tc.mul _ _).trans (m.c.iso (unfurl F X Y)).symm)
  have h : Patch ((m.ciso X).hom ⊗ₐ (m.ciso Y).hom) (m.ciso (X ⊗ₒ Y)).hom
      i.hom (unfurl G X Y).symm.hom :=
    m.tiso.mul X Y
  have b := h.flip.rev.flip
  rw [Patch,wing,← Mor.seq_assoc]
  exact b

lemma Rows.pad {f : Thread F Y A} {g : Thread G Y A'} {i : Mor (m.c A) A'}
    (p : Rows m f g i) (X : C) : Rows m (f.pad X) (g.pad X) (wing m X i) := by
  simp only [Rows,Thread.pad,AF.map_seq]
  exact (wing_span ..).seq (wing_patch p X)

abbrev Pause (c : Frost R) (f : Thread F X A) (g : Thread F X B) :=
  c.Stops (bip.lift f.hom g.hom)

variable {c : Frost R}

lemma Pause.post {U V : R.C} {f : Thread F X A} {g : Thread F X B}
    (p : Pause c f g) {i : Mor A U} {j : Mor B V}
    (x : i.Epic) (y : j.Epic) : Pause c (f.post i) (g.post j) :=
  p.pair (i := aid _) (by rw [Patch,Mor.aid_seq]; rfl)
    (by rw [Patch,Mor.aid_seq]; rfl) x y

lemma Pause.pad {f : Thread F Y A} {g : Thread F Y B} (p : Pause c f g)
    (h : ∀ {Z}, c.mem Z → ∀ D : R.Bundle, c.mem (D.obj ⊗ₒ Z)) (X : C) :
    Pause c (f.pad X) (g.pad X) :=
  (Frost.tensor_fork h p (F.bundle X)).pair (i := (unfurl F X Y).inv)
    (j := aid _) (k := aid _) (by simp [Patch,Thread.pad]) (by simp [Patch,Thread.pad])
    (IsoA.refl _).hom_isIso.epic (IsoA.refl _).hom_isIso.epic

lemma Pause.stop {f : Thread F X A} {g : Thread G X A'} {h : Thread G X B'}
    {i : Mor (m.c A) A'} {j : Mor (m.c A) B'} {e : Frost S}
    (p : Pause e g h) (u : Rows m f g i) (v : Rows m f h j) :
    e.Stops (bip.lift i j) :=
  p.pair (i := (m.ciso X).inv ≫ₐ m.c.map f.hom) (j := aid _) (k := aid _)
    (by rw [Patch,Mor.seq_aid,Mor.seq_assoc,u,IsoA.inv_hom_seq])
    (by rw [Patch,Mor.seq_aid,Mor.seq_assoc,v,IsoA.inv_hom_seq]) (IsoA.refl _).hom_isIso.epic (IsoA.refl _).hom_isIso.epic

/-- Reflect a pause along two slot isomorphisms out. -/
lemma Pause.pull {f : Thread F X A} {g : Thread F X B} {n : BasedMap F G}
    {f' : Thread G X A'} {g' : Thread G X B'}
    {i : IsoA (n.c A) A'} {j : IsoA (n.c B) B'} {e : Frost S}
    (p : Pause e f' g') (u : Rows n.toBasedTMap f f' i.hom)
    (v : Rows n.toBasedTMap g g' j.hom) :
    Pause (e.pull n.toMap) f g :=
  Frost.pull_fork n.toMap (p.pair (Patch.rev u) (Patch.rev v)
    i.inv_isIso.epic j.inv_isIso.epic)

lemma Rows.gen {U : R.Bundle} {V : S.Bundle}
    {f : Thread F X U.obj} {g : Thread G X V.obj} {i : Mor (m.c U.obj) V.obj}
    (p : Rows m f g i) :
    Patch (m.giso X).hom ((m.bundle U).map V i) (m.g.map ((F.bundle X).map U f.hom))
      ((G.bundle X).map V g.hom) := by
  change Patch ((m.bundle (F.bundle X)).map (G.bundle X) (m.ciso X).hom) _ _ _
  rw [Patch,← m.bundle_map,← Bundle.map_seq,← Bundle.map_seq,p]
/-- Reset, tested on a thread. -/
lemma factor {m : BasedMap F G} {n : BasedTMap G G} (r : Reset m n)
    {U : R.Bundle} {V W : S.Bundle}
    {f : Thread F X U.obj} {g : Thread G X V.obj} {h : Thread G X W.obj}
    {i : Mor (m.c U.obj) V.obj} {j : Mor (m.c U.obj) W.obj}
    (e : f.hom.Epic) (a : Rows m.toBasedTMap f g i)
    (b : Rows m.toBasedTMap f h j) (c : ∃ k, Rows n g h k) :
    ∃ z, (keyAt r U).hom ≫ₐ (m.bundle U).map W j = n.g.map ((m.bundle U).map V i) ≫ₐ z := by
  obtain ⟨k,c⟩ := c
  use (n.bundle V).map W k
  let q := (F.bundle X).map U f.hom
  have p : Patch (n.g.map (m.g.map q)) (m.g.map q)
      (keyAt r (F.bundle X)).hom (keyAt r U).hom :=
    (r.key.natural q).symm
  apply (n.exactG.map_epic (m.exactG.map_epic
    (Bundle.epic_map (F.bundle X) U e))).cancel.mp
  exact (p.seq b.gen.flip).symm.trans
    ((congrArg (· ≫ₐ _) (r.fits X).symm).trans ((a.gen.flip.map n.g).seq c.gen.flip))

end Thread
end OAI.NumberTheory.Langlands.FundamentalCurve.Standard.Phase
