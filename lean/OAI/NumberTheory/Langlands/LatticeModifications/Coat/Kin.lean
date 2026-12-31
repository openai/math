module

public import OAI.NumberTheory.Langlands.LatticeModifications.CrateJacket

public import OAI.NumberTheory.Langlands.LatticeModifications.CoatMat

/-! # Coat agreement on a subtray -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Supply Dust

variable {N : Ac.{0}} [Tensor N]

namespace Coat

variable {r r' : Graded N PIT.Grade} (c : Coat r) (c' : Coat r')

/-- Literal agreement at one grade. -/
structure Same (g : PIT.Grade) : Prop where
  π : ArrowEq (c.π.app g) (c'.π.app g)
  σ : ArrowEq (c.σ g) (c'.σ g)
  i : ArrowEq (c.i.app g) (c'.i.app g)
  ρ : ArrowEq (c.ρ g) (c'.ρ g)

structure Kin (T : Tokens) : Prop where
  ambient : c.B.Covers c'.B T
  pigment : c.A.Covers c'.A T
  gear : r.Covers r' T
  same {g} : Housed T g → Same c c' g

variable {c c'} {T : Tokens} {g : PIT.Grade}

lemma Same.symm (u : c.Same c' g) : c'.Same c g :=
  ⟨u.π.symm,u.σ.symm,u.i.symm,u.ρ.symm⟩

lemma Kin.symm (u : c.Kin c' T) : c'.Kin c T :=
  ⟨u.ambient.symm,u.pigment.symm,u.gear.symm,fun h => (u.same h).symm⟩

lemma Kin.mono {U : Tokens} (k : c.Kin c' T) (h : U ⊆ T) : c.Kin c' U :=
  ⟨k.ambient.mono h,k.pigment.mono h,k.gear.mono h,fun a => k.same (a.mono h)⟩

variable {C : Ac.{0}} {F : AF N C} {a : Active F} {X Y : N}
variable {f : Car r a g X Y} {f' : Car r' a g X Y}
variable {u : Car c.B a g X Y} {u' : Car c'.B a g X Y}

lemma Same.rep (s : c.Same c' g) (p : f.Twin f') (t : u.Twin u') (h : c.Rep f u) :
    c'.Rep f' u' := by
  have π : ArrowEq (u.push c.π).arr (u'.push c'.π).arr :=
    t.arr.seq ((s.π.wl rfl).map F)
  have i : ArrowEq (f.push c.i).arr (f'.push c'.i).arr :=
    p.arr.seq ((s.i.wl rfl).map F)
  rw [h] at i
  exact Car.ext (i.symm.trans π).eq

lemma Same.legal {d : c.Ink a} {d' : c'.Ink a}
    (s : c.Same c' g) (p : f.Twin f') (m : d.toMedium = d'.toMedium)
    (h : d.Legal f) : d'.Legal f' := by
  obtain ⟨u,r,h⟩ := h
  have t := u.twin_clone (r' := c'.B) s.π.src
  rw [m] at h
  exact ⟨_,s.rep p t r,t.subst (p := fun _ => d'.ok) h⟩

private lemma heq_span [Abel C] {B V A B' V' A' : C}
    {p : Mor B A} {p' : Mor B' A'} {i : Mor V A} {i' : Mor V' A'}
    (s : ArrowEq p p') (t : ArrowEq i i') {hp hi hp' hi'} :
    HEq (cospan p i hp hi) (cospan p' i' hp' hi') := by
  cases s; cases t; rfl

lemma Same.chart [Abel C] (s : c.Same c' g) (F : AF N C) (X : N) :
    HEq (c.chart F X g) (c'.chart F X g) :=
  heq_span ((s.π.wl rfl).map F) ((s.i.wl rfl).map F)

lemma Same.plate {b : Bench} {r r' : Graded b.N PIT.Grade} {c : Coat r} {c' : Coat r'}
    (s : c.Same c' g) {H : Heart} (e : b.Eye H) (X) :
    c.plate e X g = c'.plate e X g := by
  unfold Coat.plate
  congr 1
  · rw [s.π.src]
  · rw [s.i.src]
  · exact s.chart e.eval X

end Coat
end OAI.NumberTheory.Langlands.LatticeModifications
