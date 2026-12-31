module
public import OAI.NumberTheory.Langlands.LatticeModifications.Rees.Scoreboard

/-!
# Track restrictions and relations

We encode raw indexed families of objects and their maps as Tracks (quiver
representations in an additive category). Tracks may be similarly pulled
back by a quiver map. We test equations on Tracks; these include additivity,
composition and cube equations.

Any such equation on all initial Tracks holds on intermediates of a PB
path too. Also, an equation on a common source Track passes to all those it
surjects onto.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rees

open scoped Ac


universe u v

variable {X Y : Type*} {E : X → X → Type*} {B : Y → Y → Type*}
    {C D : Ac.{0}}

/-- Quiver map. -/
structure Run {Y X : Type*} (B : Y → Y → Type*) (E : X → X → Type*) where
  obj : Y → X
  map {x y} : B x y → E (obj x) (obj y)

namespace Track

variable {f g h : Track E C}

def pre (f : Track E C) (r : Run B E) : Track B C where
  obj x := f.obj (r.obj x)
  map b := f.map (r.map b)

def Hom.pre (i : Hom f g) (r : Run B E) : Hom (f.pre r) (g.pre r) :=
  ⟨fun _ => i.app _, fun _ => i.natural _⟩

namespace Iso

def pre (i : Iso f g) (r : Run B E) : Iso (f.pre r) (g.pre r) :=
  ⟨fun _ => i.app _, fun _ => i.natural _⟩

def refl (f : Track E C) : Iso f f :=
  ⟨fun _ => IsoA.refl _, fun _ => by simp⟩


def trans (i : Iso f g) (j : Iso g h) : Iso f h where
  app x := (i.app x).trans (j.app x)
  natural e := by
    rw [IsoA.trans_hom, IsoA.trans_hom, ← Mor.seq_assoc, i.natural,
      Mor.seq_assoc, j.natural, Mor.seq_assoc]

def symm (i : Iso f g) : Iso g f where
  app x := (i.app x).symm
  natural {x y} e := by
    rw [IsoA.symm_hom, IsoA.symm_hom]
    apply (i.app x).hom_isIso.cancel_left.mp
    rw [← Mor.seq_assoc, ← i.natural]
    simp

def post (i : Iso f g) (F : AF C D) : Iso (f.post F) (g.post F) where
  app x := F.iso (i.app x)
  natural {x y} e := by
    change F.map (f.map e) ≫ₐ F.map _ = F.map _ ≫ₐ F.map (g.map e)
    rw [← F.map_seq, i.natural, F.map_seq]

end Iso

lemma Bounce.pre [Abel C] (b : Bounce f g h) (r : Run B E) :
    Bounce (f.pre r) (g.pre r) (h.pre r) := by
  obtain ⟨a,b,c,d,t⟩ := b
  exact ⟨a.pre r, b.pre r, c.pre r, d.pre r, fun _ => t _⟩

end Track

variable {J : Type*}

lemma PBPath.pre [Abel C] {δ : J → Track E C} {f g : Track E C}
    (p : PBPath δ f g) (r : Run B E) :
    PBPath (fun j => (δ j).pre r) (f.pre r) (g.pre r) := by
  induction p with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ e ih =>
    refine Relation.ReflTransGen.tail ih ?_
    rcases e with ⟨i⟩ | ⟨j,b⟩
    · exact Or.inl ⟨i.some.pre r⟩
    · exact Or.inr ⟨j,b.pre r⟩

lemma Carries.pre [Serre.Available.{0}] [Abel C] [Measured C]
    {P T : Type} {V : UFrame P} {U : UFrame T}
    {δ : J → Track E C} {ω : J → Track E (stage U (stage V C))}
    (p : Carries V U δ ω) (r : Run B E) :
    Carries V U (fun j => (δ j).pre r) (fun j => (ω j).pre r) := by
  intro j
  obtain ⟨last,h,t,⟨i⟩⟩ := p j
  exact ⟨fun k => (last k).pre r, fun _ => h _, fun k => (t k).pre r, ⟨i.pre r⟩⟩

/-- Polynomial tests on a Track. -/
inductive Form {X : Type u} (E : X → X → Type v) : X → X → Type (max u v)
  | edge {x y} : E x y → Form E x y
  | id {x} : Form E x x
  | zero {x y} : Form E x y
  | add {x y} : Form E x y → Form E x y → Form E x y
  | neg {x y} : Form E x y → Form E x y
  | seq {x y z} : Form E x y → Form E y z → Form E x z

namespace Track

def val (f : Track E C) {x y} : Form E x y → Mor (f.obj x) (f.obj y)
  | .edge e => f.map e
  | .id => aid _
  | .zero => 0
  | .add a b => f.val a + f.val b
  | .neg a => -f.val a
  | .seq a b => f.val a ≫ₐ f.val b

variable {f g h : Track E C} {x y : X}

lemma Hom.comm (i : Hom f g) (a : Form E x y) :
    f.val a ≫ₐ i.app y = i.app x ≫ₐ g.val a := by
  induction a with
  | edge => exact i.natural _
  | id | zero => simp [val]
  | add _ _ r s => simp [val, Mor.add_seq, Mor.seq_add, r, s]
  | neg _ r => simp [val,r]
  | seq _ _ r s =>
    rw [val, val, Mor.seq_assoc, s, ← Mor.seq_assoc, r, Mor.seq_assoc]

lemma val_post (f : Track E C) (F : AF C D) (a : Form E x y) :
    (f.post F).val a = F.map (f.val a) := by
  induction a with
  | edge => rfl
  | id => exact (F.map_aid _).symm
  | zero => exact (F.map_zero _ _).symm
  | add _ _ r s => rw [val, val, F.map_add, r, s]; rfl
  | neg _ r => rw [val, val, F.map_neg, r]; rfl
  | seq _ _ r s => rw [val, val, F.map_seq, r, s]; rfl

def Joint {I : Type*} (u : I → Hom f g) : Prop :=
  ∀ x {Z} {a b : Mor (g.obj x) Z},
    (∀ i, (u i).app x ≫ₐ a = (u i).app x ≫ₐ b) → a = b


variable {a b : Form E x y}

lemma Joint.pass {I : Type*} {u : I → Hom f g} (p : Joint u)
    (e : f.val a = f.val b) : g.val a = g.val b :=
  p x fun i => by rw [← (u i).comm, e, (u i).comm]

lemma Iso.pass (i : Iso f g) (e : f.val a = f.val b) : g.val a = g.val b :=
  Joint.pass (u := fun _ : Unit => i.hom)
    (fun _ _ _ _ h => (i.app _).hom_isIso.cancel_left.mp (h ())) e

lemma Bounce.pass [Abel C] (z : Bounce f g h)
    (e : f.val a = f.val b) (e' : h.val a = h.val b) : g.val a = g.val b := by
  obtain ⟨u,v,_,_,t⟩ := z
  apply (t y).monic.cancel.mp
  rw [bip.seq_lift, bip.seq_lift, u.comm, v.comm, e, e', u.comm, v.comm]

section
variable [Abel C] [Measured C] {T : Type} {U : UFrame T} {g : T → Track E C}

lemma seq_eval (h : Fits U g) (t : T) :
    (seq U g h).post ((stagePlan U C).eval t) = g t := rfl

lemma seq_pass (h : Fits U g) (e : ∀ t, (g t).val a = (g t).val b) :
    (seq U g h).val a = (seq U g h).val b := by
  apply (stagePlan U C).seqMor_ext
  intro t
  rw [← val_post, ← val_post]
  exact e t

variable [Serre.Available.{0}]

lemma limit_pass (h : Fits U g) (e : ∀ t, (g t).val a = (g t).val b) :
    (limit U g h).val a = (limit U g h).val b := by
  rw [limit, val_post, val_post, seq_pass h e]

lemma diag_pass (U : UFrame T) (e : f.val a = f.val b) :
    (f.diag U).val a = (f.diag U).val b :=
  limit_pass _ (fun _ => e)

end

end Track

variable {x y : X} {a b : Form E x y} {δ : J → Track E C} [Abel C]

lemma PBPath.pass {f g : Track E C} (p : PBPath δ f g)
    (e : ∀ j, (δ j).val a = (δ j).val b) (h : f.val a = f.val b) :
    g.val a = g.val b := by
  induction p with
  | refl => exact h
  | tail _ z ih =>
    rcases z with ⟨i⟩ | ⟨j,z⟩
    · exact i.some.pass ih
    · exact z.pass ih (e j)

lemma Carries.pass [Serre.Available.{0}] [Measured C]
    {P T : Type} {V : UFrame P} {U : UFrame T}
    {ω : J → Track E (stage U (stage V C))}
    (p : Carries V U δ ω)
    (e : ∀ j, (δ j).val a = (δ j).val b)
    (j) : (ω j).val a = (ω j).val b := by
  obtain ⟨_,h,t,⟨i⟩⟩ := p j
  have ed k := Track.diag_pass V (e k)
  exact i.pass (Track.limit_pass h fun w => (t w).pass ed (ed j))

end OAI.NumberTheory.Langlands.LatticeModifications.Rees
