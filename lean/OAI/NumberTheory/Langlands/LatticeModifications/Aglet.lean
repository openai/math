module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Receipt

/-! # Strict shift of addresses -/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I}

/-- An address increment. -/
@[ext]
structure Aglet (I : Type) where
  w : I → Tokens
  width : Qty

namespace Aglet

instance : Zero (Aglet I) := ⟨⟨fun _ => ∅, 0⟩⟩

instance : Add (Aglet I) :=
  ⟨fun a b => ⟨fun i => a.w i ∪ b.w i, a.width + b.width⟩⟩

variable (a b : Aglet I)

theorem zero_w : (0 : Aglet I).w = fun _ => ∅ := rfl
theorem zero_width : (0 : Aglet I).width = 0 := rfl
theorem add_w : (a+b).w = fun i => a.w i ∪ b.w i := rfl
theorem add_width : (a+b).width = a.width + b.width := rfl

instance : AddCommMonoid (Aglet I) where
  nsmul := nsmulRec
  add_assoc a b c := Aglet.ext
    (funext fun _ => Finset.union_assoc _ _ _) (add_assoc _ _ _)
  add_comm _ _ := Aglet.ext (funext fun _ => Finset.union_comm ..) (add_comm ..)
  zero_add _ := Aglet.ext (funext fun _ => Finset.empty_union _) (zero_add _)
  add_zero _ := Aglet.ext (funext fun _ => Finset.union_empty _) (add_zero _)

def year (i : I) := (a.w i).width
def grade (i : I) := deg (a.w i)

def Free (U : UFrame I) (a b : Aglet I) : Prop :=
  ∀ᶠ i in U.f, Disjoint (a.w i) (b.w i)


variable {N : I → Ac.{0}}

def bed (X : ∀ i, N i) : Grain N :=
  ⟨a.w, a.width, X⟩

def root (M : Machine I) : Grain M.N :=
  a.bed (fun _ => tUnit _)

end Aglet

def Grain.ag {N : I → Ac.{0}} (a : Grain N) : Aglet I := ⟨a.w, a.width⟩

/-- Strict shift of address (auxiliary unchanged). -/
def Grain.plus {N : I → Ac.{0}} (a : Grain N) (x : Aglet I) : Grain N :=
  (a.ag+x).bed a.aux

/-- Change grade (junk if not equal). -/
def _root_.OAI.NumberTheory.Langlands.LatticeModifications.Car.adjust
    {N C : Ac.{0}} [Tensor N] {F : AF N C} {A : Active F}
    {G : Type} [AddCommGroup G] {R : Graded N G}
    {g} {X Y : N} (f : Car R A g X Y) (h) : Car R A h X Y := by
  classical
  exact if e : g = h then f.regrade e else 0

namespace Shoot

variable {a b : Grain M.N}

/-- Strict shift, flexible addresses. -/
def pan (f : Shoot M a b) (p q : Aglet I) :
    Shoot M (p.bed a.aux) (q.bed b.aux) :=
  fun i => (f.val i).adjust _

def plus (f : Shoot M a b) (x : Aglet I) :
    Shoot M (a.plus x) (b.plus x) :=
  f.pan (a.ag+x) (b.ag+x)


end Shoot

def seedCar (M : Machine I) (i : I) {Y : Tokens} (g : EntryCoin M i Y) (E : M.N i) :
    Car (M.R i) (M.bench i).A (deg Y) E E :=
  Car.mk ((M.bench i).F.map (tRUnit E).inv ≫ₐ (M.bench i).A.wl E g)

/-- Sow coins. Endpoints flexible. -/
def sow {Y : I → Tokens} (g : Coins M Y) (a : Grain M.N) (b : Aglet I) :
    Shoot M a (b.bed a.aux) :=
  fun i => (seedCar M i (g i) (a.aux i)).adjust _

namespace Hedge
variable (H : Hedge M)

abbrev Using := Usage H.st.U H.st.K H.st.F H.roles

structure Ready (x : Aglet I) : Prop where
  usage : H.Using x.w
  width : HasWidth H.st.U H.st.F x.w x.width

end Hedge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT

