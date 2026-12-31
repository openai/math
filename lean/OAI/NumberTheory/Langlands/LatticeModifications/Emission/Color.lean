module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Subroll
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Matching filtered readings on rigs

A color specifies the use of certain subobjects at live positions in a
raw rig. We prove match of these readings provided their raw subobjects
match in the sense of the placement. We expose also the more flexible
criterion for arbitrary subrolls with no specified representatives.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open scoped Ac

namespace Flash.Place
variable [Serre.Available.{0}]
variable {I J : Type} {U : UFrame I} {V : UFrame J}
variable {A : I → Heart} {b : U.Branch V} {B : J → Heart}
variable {F : Flash A b B}

local notation "P" => Heart.plan U A
local notation "Q" => Heart.plan V B
local notation "N" => Heart.plan U (fun i => Heart.step (b.over i) B)
local notation "Z" => Heart.plan (U.bind b.over) (fun ij => B (Sigma.snd ij))

variable {X : ∀ i, (A i).C} {X' : ∀ j, (B j).C}

theorem Tint.total {x : F.Place X X'} (hx : (P).ok X)
    {s : ∀ i, Sb (X i)} {t : ∀ j, Sb (X' j)} (h : x.Tint s t)
    {r : Sb ((P).totalObj X)} {r' : Sb ((Q).totalObj X')}
    (hr : ((P).totalIso X hx).hom.push r = (P).sub _ s)
    (hr' : ((Q).totalIso X' (x.ok' hx)).hom.push r' = (Q).sub _ t) :
    (x.total hx).hom.push (F.left.sub r) = (right b B).sub r' := by
  have aux : (x.iso hx).hom.push
      ((F.left.map ((P).totalIso X hx).hom).push (F.left.sub r)) =
      ((right b B).map ((Q).totalIso X' (x.ok' hx)).hom).push ((right b B).sub r') := by
    rw [← F.left_scales.exact.sub_push, ← (right_scales b B).exact.sub_push, hr, hr']
    exact h.push hx
  simp only [Place.total, IsoA.trans, IsoA.symm, AF.iso]
  rw [Mor.seq_push, Mor.seq_push, aux, ← Mor.seq_push, ← AF.map_seq, IsoA.hom_inv]
  simp

end Flash.Place


open _root_.CategoryTheory PIT Filter DG

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable (P : Projector x y b)
variable {D : Type} [AddCommGroup D] {eff : D → Prop}
variable {T : Type} [SmallCategory T] {r : Rig x eff T} {s : Rig y eff T}

/-- Subroll using prescribed representatives. -/
structure Color (r : Rig x eff T) where
  roll : Roll (x.seeds eff) T x.step.C
  sub : Subroll roll r.roll
  cut (c t) : roll.live c t → ∀ i, Sb (x.v.obj (r.packet c t) i)
  eq (c t a ok) :
    (x.plan.totalIso (x.v.obj (r.packet c t)) ok).hom.push (sub.range a) =
      x.plan.sub _ (cut c t a)

namespace Projector.Splice

variable {P}
variable (m : P.Splice r s) (a : P.Admits) (h : P.Plugged) (ok : r.Fits)

variable {X : Roll (x.seeds eff) T x.step.C} {Y : Roll (y.seeds eff) T y.step.C}
variable (i : Subroll X r.roll) (j : Subroll Y s.roll)

local notation "L" => h.flash.left
local notation "R" => Flash.right b y.H

def Align : Prop :=
  ∀ (c : (x.core.seeds eff).Obj) t
    (u : X.live ((x.take eff).obj c) t)
    (v : Y.live ((y.take eff).obj (a.vert eff c)) t),
    (((m.strip c.1.val t).place h).total (ok ((x.take eff).obj c) t (i.live u))).hom.push
      ((L).sub (i.range (x := ((x.take eff).obj c)) (t := t) u)) =
      (R).sub (j.range (x := ((y.take eff).obj (a.vert eff c))) (t := t) v)

/-- Criterion for matched subrolls. -/
def subYoke (w : m.Align a h ok i j) :
    (a.signal eff).Yoke
      ((X.post (showAF L)).pre (x.take eff))
      ((Y.post (showAF R)).pre (y.take eff)) :=
  (m.yoke a h ok).restrict
    ((i.post L h.flash.left_scales.exact).pre (x.take eff))
    ((j.post R (Flash.right_scales b y.H).exact).pre (y.take eff)) (by
      intro c t u v
      have e := w c t u v
      erw [← i.range_post L h.flash.left_scales.exact,
        ← j.range_post R (Flash.right_scales b y.H).exact] at e
      exact e)

def Dyed (A : Color r) (B : Color s) : Prop :=
  ∀ (c : (x.core.seeds eff).Obj) t
    (u : A.roll.live ((x.take eff).obj c) t)
    (v : B.roll.live ((y.take eff).obj (a.vert eff c)) t),
    (m.strip c.1.val t).Tints (A.cut ((x.take eff).obj c) t u)
      (B.cut ((y.take eff).obj (a.vert eff c)) t v)

theorem dyed_align (A : Color r) (B : Color s) (w : m.Dyed a A B) :
    m.Align a h ok A.sub B.sub := by
  intro c t u v
  exact ((w c t u v).tint h).total (ok ((x.take eff).obj c) t (A.sub.live u))
    (A.eq ((x.take eff).obj c) t u _) (B.eq ((y.take eff).obj (a.vert eff c)) t v _)

end Projector.Splice
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
