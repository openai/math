module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Camera
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Paid

/-!
# Bivouac: stations and fee changes
-/

@[expose] public noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis

open DG Emission Supply PIT Pair Pair.Illum
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I : Type} [Serre.Available.{0}] [Db.Law] {f : Starlight} {U : UFrame I}
variable {e : Spool f U} {F : Face} {m : f.records I} {c : Seal.Mode}
variable {t : XP.Narrow (f.years I)} {a : ℚ} {wide : Qty → Prop} {pose : Qty → ℚ → Prop}

structure Bare (e : Spool f U) (F : Face) (m : f.records I) (c : Seal.Mode)
    (wide : Qty → Prop) where
  finder : StarFinder f U F m c
  mount : Mount e finder.focus
  isOpen : (⟨fun w _ => wide w⟩ : (f.bare U F m c).Scope).Open

structure Paid (e : Spool f U) (F : Face) (m : f.records I) (c : Seal.Mode)
    (t : XP.Narrow (f.years I)) (a : ℚ) (pose : Qty → ℚ → Prop) where
  finder : MoonFinder f U F m c t a
  lens : Illum.Lens finder.focus
  mount : Mount e finder.focus
  isOpen : (⟨pose⟩ : (f.paid U F m c t a).Scope).Open

namespace Bare

variable (x : Bare e F m c wide)

abbrev O (_ : Bare e F m c wide) := f.bare U F m c
abbrev scope : x.O.Scope := ⟨fun w _ => wide w⟩

abbrev focus : Focus x.O := x.finder.focus
abbrev lens : Illum.Lens x.focus := x.finder.lens
abbrev Eye := x.scope.Eye
abbrev allows (w : Qty) : Prop := x.scope.Allows w 0
abbrev setup := x.mount.setup x.lens (a := x.scope) x.isOpen
abbrev hall := x.setup.hall
abbrev box (i : x.Eye) := (x.O.plate i.p).box

end Bare

namespace Paid

variable (x : Paid e F m c t a pose)

abbrev O (_ : Paid e F m c t a pose) := f.paid U F m c t a
abbrev scope : x.O.Scope := ⟨pose⟩

abbrev focus : Focus x.O := x.finder.focus
abbrev Eye := x.scope.Eye
abbrev allows (w : Qty) (b : ℚ) : Prop := x.scope.Allows w b
abbrev setup := x.mount.setup x.lens (a := x.scope) x.isOpen
abbrev hall := x.setup.hall
abbrev box (i : x.Eye) := (x.O.plate i.p).box
abbrev rate (i : x.Eye) : ℚ := i.fee

end Paid

section Change
variable {O : Objective (f.years I) U F m}
variable (P : Objective (f.years I) U F m)

/-- Reissue a token at a new fee. -/
def reissue (p : O.Token) (b : P.D) : P.Token :=
  let h : O.edict.loom.OK p.val := p.ok
  ⟨⟨p.val.box, p.val.tag.width, p.val.tag.year, b⟩,
    ⟨⟨⟨h.approaches, h.allowed, h.term⟩, h.usage, h.bound⟩, trivial⟩⟩

variable {P}
variable {s : O.Scope} {q : P.Scope}

/-- Changing scope requires only width/fee eligibility. -/
def retake (i : s.Eye) (b : P.D) (h : q.Allows i.w b) : q.Eye :=
  ⟨reissue P i.p b, i.rank, h⟩

theorem equal_ambient (δ : Focus O) (γ : Focus P) (i : s.Eye) (k : q.Eye)
    (h : (O.plate i.p).box = (P.plate k.p).box) :
    δ.ambient i = γ.ambient k := by
  refine congrArg (fun w => f.via U w) (Subtype.ext ?_)
  exact congrArg ((f.years I).machine m).value h

end Change

variable (x : Bare e F m c wide) (u : Paid e F m c t a pose)

/-- Two eyes using the same box have the same ambient wire.
We impose width equality too, but no requirement that the year tags match. -/
structure Slip (i : x.Eye) (k : u.Eye) : Prop where
  box : u.box k = x.box i
  width : k.w = i.w

theorem Bare.lift (i : x.Eye) (b : ℚ) (h : u.allows i.w b) :
    ∃ k : u.Eye, Slip x u i k ∧ k.fee = b :=
  ⟨retake i b h, ⟨rfl, rfl⟩, rfl⟩

theorem Paid.lower (k : u.Eye) (h : x.allows k.w) :
    ∃ i : x.Eye, Slip x u i k :=
  ⟨retake k 0 h, rfl, rfl⟩

namespace Slip

variable {x u} {i : x.Eye} {k : u.Eye}

theorem full (σ : Slip x u i k) : u.focus.ambient k = x.hall.wire i :=
  equal_ambient u.focus x.focus k i σ.box

def incl (σ : Slip x u i k) : Mor (u.hall.wire k) (x.hall.wire i) :=
  Eq.rec (motive := fun z _ => Mor (u.hall.wire k) z) (u.lens.ι k) σ.full

theorem incl_eq (σ : Slip x u i k) :
    σ.incl = u.lens.ι k ≫ₐ (IsoA.ofEq σ.full).hom := by
  have gen {X V W : f.A U} (g : Mor X V) (e : V = W) :
      Eq.rec (motive := fun z _ => Mor X z) g e = g ≫ₐ (IsoA.ofEq e).hom := by
    cases e
    exact (Mor.seq_aid _).symm
  exact gen ..

theorem mono (σ : Slip x u i k) : σ.incl.Monic := by
  rw [incl_eq]
  exact (u.lens.cell k).mono.seq (IsoA.hom_monic _)

end Slip

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Borealis
