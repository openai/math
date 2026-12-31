module

public import OAI.NumberTheory.Langlands.PorcelainWheel
public import OAI.NumberTheory.Langlands.Crawl
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps.Arena.Trail.Axes
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Jetstream.Gimbal.Skyline

/-!
The BP bay of Gimbal in Kiln coordinates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cable

open scoped Ac

variable {C : Ac.{0}} {I J : Type} [Fintype I] [Fintype J]
variable {X : I → C} {Y : J → C} {x y : C}
variable (p : Cable X x) (q : Cable Y y) (f : Mor (bipro X) (bipro Y))

def rehang : Mor x y := p.frame.inv ≫ₐ f ≫ₐ q.frame.hom

theorem frame_rehang :
    f ≫ₐ q.frame.hom = p.frame.hom ≫ₐ p.rehang q f := by simp [rehang]

theorem rehang_entry (i j) :
    p.incl i ≫ₐ p.rehang q f ≫ₐ q.proj j = bipro.entry f j i := by
  rw [← p.frame_incl]
  simp [rehang, frame_proj, bipro.entry]

theorem pull_cut [Abel C] (U) :
    p.frame.hom.pull (p.cut U) = Sb.prodPi U :=
  p.frame.hom_monic.pull_push _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Cable

namespace OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps

open Filter LatticeModifications Place Supply PIT Jetstream
open scoped Ac

variable [Wires.ExtensionKit.{0,0}] [Serre.Available.{0}] [Brew] [Blend]
variable [GenericKit.{0}]
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {B : Backdrop} {p : Nat.Primes}
variable {l : S.Scope p} {y : ℕ → S.QuakeShape}
variable {I : Type} {U : UFrame I}
variable {x : Rise l y I} {m : Actual B p} {t : Timbral m}
variable [QLinear B.N] {g : Foundry B S} {s : g.Shop}
variable {f : Face} {r : x.Forms t} {j : x.Season}
variable {D ι : Type}
variable {a : Arena x t s U f D ι} {n : ℕ}


namespace Arena.Trail
variable (k : a.Trail)

variable (i : I)

def shroud (u : a.DPacket i) (d : D) (b : Bool) : Sb (k.gimbal.bay u) :=
  Sb.prodPi fun j => k.flag i (a.office.duo.cut d b) (u.term j)

theorem shroud_high (u : a.DPacket i) (d : D) :
    k.shroud i u d false = k.gimbal.roof u d := by
  unfold shroud Gimbal.roof
  exact congrArg _ (funext fun j => (k.high i _ d).symm)

theorem shroud_low (u : a.DPacket i) (d : D) :
    k.shroud i u d true = k.gimbal.floor u d := by
  unfold shroud Gimbal.floor
  exact congrArg _ (funext fun j => (k.low i _ d).symm)

/-- Exact year-level rim presentation. -/
theorem shroud_eq (u : a.DPacket i) (d : D) (b : Bool) :
    (k.rack i u).frame.hom.pull (k.glazeD d b i u) = k.shroud i u d b := by
  rw [k.glazeD_rack, Cable.pull_cut]
  rfl

theorem fan {u v : a.DPacket i} {f : (k.foam i).DMat u v}
    {g : Mor (k.gimbal.bay u) (k.gimbal.bay v)}
    (h : k.gimbal.Takes f g) :
    (k.ash i u).ReadsD (k.ash i v)
      (((k.foam i).D.eye (a.j.level i)).map f.eval)
      ((k.rack i u).rehang (k.rack i v) g) := by
  have picks j l := ((k.foam i).taking_iff _ _ _ _).mp ((k.takes i _ _).mp (h j l))
  let c : (k.foam i).EMat (a.j.level i) u v := fun j l => (picks j l).choose
  have lift : (k.foam i).LiftDM (a.j.level i) f c := fun j l => (picks j l).choose_spec.1
  have eq : (k.rack i u).rehang (k.rack i v) g = (k.foam i).action (a.j.level i) c := by
    refine (k.rack i v).ext_in fun l => (k.rack i u).ext_out fun j => ?_
    erw [Cable.rehang_entry]
    exact (((k.foam i).action_cell (a.j.level i) c j l).trans (picks j l).choose_spec.2).symm
  rw [eq]
  exact lift.reads

end Arena.Trail
end OAI.NumberTheory.Langlands.ArithmeticShtukas.Alps
