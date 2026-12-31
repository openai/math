module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.SceneGrain
public import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Value
public import OAI.NumberTheory.Langlands.AbelRat

/-!
# Germs of arrows; raw inlet
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory Supply PIT Filter
open scoped Ac

section Jet
variable {I : Type} (U : UFrame I) (X : I → Type)
  [∀ i, AddCommGroup (X i)] [∀ i, Module ℚ (X i)]

def vanish : Submodule ℚ (∀ i, X i) where
  carrier := {x | ∀ᶠ i in U.f, x i = 0}
  zero_mem' := .of_forall (fun _ => rfl)
  add_mem' := by
    intro x y hx hy
    change ∀ᶠ i in U.f, x i + y i = 0
    change ∀ᶠ i in U.f, _ at hx hy
    filter_upwards [hx, hy] with _ e f
    rw [e, f, add_zero]
  smul_mem' := by
    intro q x hx
    change ∀ᶠ i in U.f, q • x i = 0
    change ∀ᶠ i in U.f, _ at hx
    filter_upwards [hx] with _ e
    rw [e, smul_zero]

def Jet := (∀ i, X i) ⧸ vanish U X
  deriving AddCommGroup, Module ℚ

namespace Jet

variable {X}

def mk (x : ∀ i, X i) : Jet U X := Submodule.Quotient.mk x

lemma mk_eq {x y : ∀ i, X i} :
    mk U x = mk U y ↔ ∀ᶠ i in U.f, x i = y i := by
  refine (Submodule.Quotient.eq _).trans ?_
  change (∀ᶠ i in U.f, x i - y i = 0) ↔ _
  simp only [sub_eq_zero]

variable {U}
def atY (x : Jet U X) : ∀ i, X i := Quotient.out x

lemma mk_atY (x : Jet U X) : mk U x.atY = x :=
  Quotient.out_eq _

lemma ext {x y : Jet U X} (h : ∀ᶠ i in U.f, x.atY i = y.atY i) :
    x = y := by simpa only [mk_atY] using (mk_eq U).2 h

variable (U)
lemma atY_mk (x : ∀ i, X i) :
    ∀ᶠ i in U.f, (mk U x).atY i = x i := (mk_eq _).1 (mk_atY _)

variable {U}
lemma atY_zero : ∀ᶠ i in U.f, (0 : Jet U X).atY i = 0 :=
  atY_mk _ 0

lemma atY_add (x y : Jet U X) :
    ∀ᶠ i in U.f, (x+y).atY i = x.atY i + y.atY i := by
  refine (mk_eq U (y := x.atY + y.atY)).1 ?_
  rw [mk_atY]
  change _ = mk U x.atY + mk U y.atY
  rw [mk_atY, mk_atY]

lemma atY_smul (q : ℚ) (x : Jet U X) :
    ∀ᶠ i in U.f, (q • x).atY i = q • x.atY i := by
  refine (mk_eq U (y := q • x.atY)).1 ?_
  rw [mk_atY]
  change _ = q • mk U x.atY
  rw [mk_atY]

end Jet
end Jet

section Store
variable {S : Store} {N C : Ac.{0}} [Tensor N]
    {F : AF N C} {A : Active F} (D : Stored S A)

scoped instance car_rat [QLinear C] {G : Type} [AddCommGroup G]
    (R : Graded N G) (A : Active F) (g : G) (X Y : N) :
    Module ℚ (Car R A g X Y) :=
  inferInstanceAs (Module ℚ (Mor _ _))

lemma supports_rat [QLinear C] {r : S.Region} {X Y}
    {f : Mor (F X) (F Y)} (h : D.Supports r f) (q : ℚ) :
    D.Supports r (q • f) := by
  intro m n hh
  change (D.moveAdd m X Y) _ = (D.moveAdd n X Y) _
  rw [map_rat_smul, map_rat_smul]
  exact congrArg (q • ·) (h hh)

variable {G : Type} [AddCommGroup G] {R : Graded N G} {r : S.Region}
  {x y z : Atom N G}

lemma supports_regrade {g d : G} {X Y} {f : Car R A g X Y} (e : g = d)
    (h : D.Supports r f.arr) : D.Supports r (f.regrade e).arr := by
  subst d; exact h

lemma supports_ofEq (R : Graded N G) (e : x.g = y.g) {f}
    (h : D.Supports r f) : D.Supports r (Ent.ofEq R A e f).arr :=
  supports_regrade D _ (h.seq (D.supports_passive _ _))

lemma supports_id (r : S.Region) (R : Graded N G) (x : Atom N G) :
    D.Supports r (Ent.id R A x).arr :=
  supports_ofEq D _ _ (D.supports_aid _ _)

lemma supports_seq {f : Ent R A x y} {g : Ent R A y z}
    (hf : D.Supports r f.arr) (hg : D.Supports r g.arr) :
    D.Supports r (f.seq g).arr :=
  hf.seq ((hg.wr _).seq (D.supports_passive _ _))

end Store

section Inlet
variable {I : Type} {M : Machine I} (U : UFrame I) (v : Viewer M)
    (r : Region M) (a b c : Grain M.N)

abbrev Stream (i : I) :=
  Ent (M.R i) (v.lamp i).eye.active (a.atom i) (b.atom i)

/-- A single year. Zero outside actual year order. -/
structure Safe (i : I) (f : Stream v a b i) : Prop where
  room : (v.lamp i).eye.store.Supports (r i) f.arr
  thin : ¬ a.year i ≤ b.year i → f = 0

namespace Safe
variable {v r a b c} {i : I} {f g : Stream v a b i}

lemma zero : Safe v r a b i 0 := ⟨Stored.supports_zero .., fun _ => rfl⟩

lemma add (hf : Safe v r a b i f) (hg : Safe v r a b i g) :
    Safe v r a b i (f+g) := ⟨hf.room.add hg.room, fun h => by
      rw [hf.thin h, hg.thin h, add_zero]⟩

lemma smul (q : ℚ) (hf : Safe v r a b i f) :
    Safe v r a b i (q • f) := ⟨supports_rat _ hf.room q, fun h => by
      rw [hf.thin h, smul_zero]⟩

lemma id : Safe v r a a i (Ent.id ..) :=
  ⟨supports_id .., fun h => (h le_rfl).elim⟩

lemma seq {g : Stream v b c i}
    (hf : Safe v r a b i f) (hg : Safe v r b c i g) :
    Safe v r a c i (f.seq g) := by
  refine ⟨supports_seq _ hf.room hg.room, fun h => ?_⟩
  by_cases q : a.year i ≤ b.year i
  · rw [hg.thin (mt (le_trans q) h), Ent.seq_zero]
  · rw [hf.thin q, Ent.zero_seq]

lemma mono (hf : Safe v r a b i f) {s : Region M} (h : r i ≤ s i) :
    Safe v s a b i f := ⟨hf.room.mono h, hf.thin⟩

end Safe

def inlet : Submodule ℚ (Jet U (Stream v a b)) where
  carrier := {f | ∀ᶠ i in U.f, Safe v r a b i (f.atY i)}
  zero_mem' := by
    change ∀ᶠ i in U.f, _
    filter_upwards [Jet.atY_zero (X := Stream v a b)] with i h
    rw [h]
    exact Safe.zero
  add_mem' := by
    intro f g hf hg
    change ∀ᶠ i in U.f, _ at hf hg ⊢
    filter_upwards [Jet.atY_add f g, hf, hg] with i e hf hg
    rw [e]
    exact hf.add hg
  smul_mem' := by
    intro q f hf
    change ∀ᶠ i in U.f, _ at hf ⊢
    filter_upwards [Jet.atY_smul q f, hf] with i e hf
    rw [e]
    exact hf.smul q

def Inlet : Type := inlet U v r a b
  deriving AddCommGroup, Module ℚ

namespace Inlet
variable {U v r a b c}

def atY (f : Inlet U v r a b) : ∀ i, Stream v a b i := f.1.atY

lemma safe (f : Inlet U v r a b) :
    ∀ᶠ i in U.f, Safe v r a b i (f.atY i) := f.2

lemma ext {f g : Inlet U v r a b} (h : ∀ᶠ i in U.f, f.atY i = g.atY i) :
    f = g := Subtype.ext (Jet.ext h)

def mk (f : ∀ i, Stream v a b i) (h : ∀ᶠ i in U.f, Safe v r a b i (f i)) :
    Inlet U v r a b := ⟨.mk U f, by
      change ∀ᶠ i in U.f, _
      filter_upwards [h, Jet.atY_mk U f] with i hi e
      rw [e]; exact hi⟩

lemma atY_mk (f : ∀ i, Stream v a b i) (h : ∀ᶠ i in U.f, Safe v r a b i (f i)) :
    ∀ᶠ i in U.f, (mk f h).atY i = f i := Jet.atY_mk U f

variable (U v r a)

def id : Inlet U v r a a :=
  mk (fun _ => Ent.id ..) (.of_forall fun _ => Safe.id)

lemma atY_id :
    ∀ᶠ i in U.f, (id U v r a).atY i = Ent.id .. :=
  Jet.atY_mk U _

variable {U v r a}

def seq (f : Inlet U v r a b) (g : Inlet U v r b c) :
    Inlet U v r a c :=
  mk (fun i => (f.atY i).seq (g.atY i))
    ((f.safe.and g.safe).mono fun _ h => h.1.seq h.2)

lemma atY_seq (f : Inlet U v r a b) (g : Inlet U v r b c) :
    ∀ᶠ i in U.f, (f.seq g).atY i = (f.atY i).seq (g.atY i) :=
  Jet.atY_mk U _

def up {s : Region M} (h : ∀ᶠ i in U.f, r i ≤ s i)
    (f : Inlet U v r a b) : Inlet U v s a b :=
  ⟨f.1, (f.safe.and h).mono fun _ hh => hh.1.mono hh.2⟩

end Inlet
end Inlet

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
