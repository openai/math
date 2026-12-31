module

public import OAI.NumberTheory.Langlands.LatticeModifications.Graded.Hom
public import OAI.NumberTheory.Langlands.LatticeModifications.TesterCar
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Changing coefficients on carrying arrows
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]
variable {R S : Graded N G} (π : R.Hom S) {g h k : G}

namespace Graded.Hom

theorem eta (X : N) : (R.eta X).hom ≫ₐ X ◁ₐ π.app 0 = (S.eta X).hom := by
  rw [eta_hom, Mor.seq_assoc, ← wl_seq, π.unit, eta_hom]

theorem join (X : N) (e : g + h = k) :
    R.join X e ≫ₐ X ◁ₐ π.app k =
    (X ◁ₐ π.app h) ⊗ₐ π.app g ≫ₐ S.join X e := by
  rw [Graded.join, Mor.seq_assoc, ← wl_seq, π.mul, wl_seq, Graded.join,
    raₐ% tAssoc_nat]

end Graded.Hom

variable {F : AF N C} {A : Active F} {X Y Z : N}

namespace Car

def push (f : Car R A g X Y) : Car S A g X Y :=
  mk (f.arr ≫ₐ F.map (Y ◁ₐ π.app g))

theorem arr_push (f : Car R A g X Y) :
    (f.push π).arr = f.arr ≫ₐ F.map (Y ◁ₐ π.app g) := rfl

@[simp] theorem push_zero : (0 : Car R A g X Y).push π = 0 := by
  apply ext
  rw [arr_push, arr_zero, Mor.zero_seq, arr_zero]

theorem push_add (f f' : Car R A g X Y) :
    (f + f').push π = f.push π + f'.push π := by
  apply ext
  simp only [arr_push, arr_add, Mor.add_seq]

@[simp] theorem push_neg (f : Car R A g X Y) : (-f).push π = -(f.push π) :=
  eq_neg_of_add_eq_zero_left (by rw [← push_add, neg_add_cancel, push_zero])

theorem push_regrade (f : Car R A g X Y) (e : g = h) :
    (f.regrade e).push π = (f.push π).regrade e := by
  subst h
  rfl

theorem push_pure (A : Active F) (f : Mor (F X) (F Y)) :
    (pure R A f).push π = pure S A f := by
  apply ext
  rw [arr_push, arr_pure, Mor.seq_assoc, ← AF.map_seq, π.eta, arr_pure]

theorem push_act (f : Car R A h X Y) (e : g + h = k) :
    f.act e ≫ₐ F.map (Y ◁ₐ π.app k) =
    F.map (X ◁ₐ π.app g) ≫ₐ (f.push π).act e := by
  rw [act, Mor.seq_assoc, ← AF.map_seq, π.join,
    ← wl_seq_wr (Y ◁ₐ π.app h) (π.app g), AF.map_seq, AF.map_seq,
    Mor.seq_assoc, raₐ% A.wr_natural]
  simp only [act, arr_push, A.wr_seq, A.wr_passive, Mor.seq_assoc]

theorem push_thenTo (f : Car R A g X Y) (f' : Car R A h Y Z) (e : g + h = k) :
    (f.thenTo f' e).push π = (f.push π).thenTo (f'.push π) e := by
  apply ext
  rw [arr_push, arr_thenTo, arr_thenTo, arr_push, Mor.seq_assoc, push_act, Mor.seq_assoc]

theorem push_whiskL (Z : N) (f : Car R A g X Y) :
    (whiskL Z f).push π = whiskL Z (f.push π) := by
  apply ext
  have i : Z ◁ₐ (Y ◁ₐ π.app g) ≫ₐ (tAssoc _ _ _).inv =
      (tAssoc _ _ _).inv ≫ₐ (Z ⊗ₒ Y) ◁ₐ π.app g := by
    simpa only [tMap_aid] using tAssoc_inv_nat (aid Z) (aid Y) (π.app g)
  simp only [whiskL, arr_push, arr_mk, A.wl_seq, A.wl_passive, Mor.seq_assoc, ← AF.map_seq, i]

theorem push_whiskR (f : Car R A g X Y) (Z : N) :
    (f.whiskR Z).push π = (f.push π).whiskR Z := by
  apply ext
  simp only [whiskR, ← push_whiskL, arr_push, arr_mk, Mor.seq_assoc, ← AF.map_seq]
  rw [wr_seq_wl, wl_seq_wr]

end Car

end OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Undercoat: coefficients presented as a split subquotient

Paper 5 wedge. The raw graded algebra `R` need not specialize through homomorphisms.
Instead we present it through an ambient graded algebra `B` whose multiplication
is transparent across specialization, while coefficients in `R` are known to lie
in subquotients of `B` at the base point. The quotient and subobject are split
additively there. No specialization hypotheses needed for this file.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]

structure Coat (R : Graded N G) where
  B : Graded N G
  A : Graded N G
  π : B.Hom A
  i : R.Hom A
  σ (g) : Mor (A.v g) (B.v g)
  ρ (g) : Mor (A.v g) (R.v g)
  σπ (g) : σ g ≫ₐ π.app g = aid _
  iρ (g) : i.app g ≫ₐ ρ g = aid _

variable {R : Graded N G} {F : AF N C} {a : Active F} {g h k : G} {X Y Z : N}

namespace Coat

variable (c : Coat R)

/-- `u` is an ambient representative of `f`. -/
def Rep (f : Car R a g X Y) (u : Car c.B a g X Y) : Prop :=
  f.push c.i = u.push c.π

theorem zero : c.Rep (0 : Car R a g X Y) 0 := by
  simp [Rep]

theorem pure (a : Active F) (f : Mor (F X) (F Y)) :
    c.Rep (.pure _ a f) (.pure _ a f) := by
  simp only [Rep, Car.push_pure]

variable {c} {f f₁ : Car R a g X Y} {u u₁ : Car c.B a g X Y}

theorem Rep.add (hf : c.Rep f u) (hf₁ : c.Rep f₁ u₁) :
    c.Rep (f + f₁) (u + u₁) := by
  rw [Rep, Car.push_add, Car.push_add, hf, hf₁]

theorem Rep.neg (hf : c.Rep f u) : c.Rep (-f) (-u) := by
  rw [Rep, Car.push_neg, Car.push_neg, hf]

theorem Rep.regrade (hf : c.Rep f u) (e : g = h) :
    c.Rep (f.regrade e) (u.regrade e) := by
  rw [Rep, Car.push_regrade, Car.push_regrade, hf]

theorem Rep.whiskL (hf : c.Rep f u) (Z : N) :
    c.Rep (f.whiskL Z) (u.whiskL Z) := by
  rw [Rep, Car.push_whiskL, Car.push_whiskL, hf]

theorem Rep.whiskR (hf : c.Rep f u) (Z : N) :
    c.Rep (f.whiskR Z) (u.whiskR Z) := by
  rw [Rep, Car.push_whiskR, Car.push_whiskR, hf]

theorem Rep.thenTo {f' : Car R a h Y Z} {u' : Car c.B a h Y Z}
    (hf : c.Rep f u) (hf' : c.Rep f' u') (e : g + h = k) :
    c.Rep (f.thenTo f' e) (u.thenTo u' e) := by
  rw [Rep, Car.push_thenTo, Car.push_thenTo, hf, hf']

end Coat

end OAI.NumberTheory.Langlands.LatticeModifications

/-!
# Legal coefficient representatives
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac

variable {N C : Ac.{0}} [Tensor N] {G : Type} [AddCommGroup G]

variable {R : Graded N G} {F : AF N C}

namespace Coat

/-- A family of legal active arrows. -/
structure Medium (a : Active F) where
  ok {X Y : N} : Mor (F X) (F Y) → Prop
  zero {X Y : N} : ok (0 : Mor (F X) (F Y))
  add {X Y : N} {f g : Mor (F X) (F Y)} : ok f → ok g → ok (f + g)
  neg {X Y : N} {f : Mor (F X) (F Y)} : ok f → ok (-f)
  seq {X Y Z : N} {f : Mor (F X) (F Y)} {g : Mor (F Y) (F Z)} :
    ok f → ok g → ok (f ≫ₐ g)
  wr {X Y : N} {f : Mor (F X) (F Y)} : ok f → ∀ Z, ok (a.wr f Z)
  id (X) : ok (aid (F X))
  runit (X) : ok (F.map (tRUnit X).hom)
  lunit (X) : ok (F.map (tLUnit X).hom)
  lunit_inv (X) : ok (F.map (tLUnit X).inv)
  braid (X Y) : ok (F.map (tBraid X Y).hom)
  braid_inv (X Y) : ok (F.map (tBraid X Y).inv)
  assoc (X Y Z) : ok (F.map (tAssoc X Y Z).hom)
  assoc_inv (X Y Z) : ok (F.map (tAssoc X Y Z).inv)
  runit_inv (X) : ok (F.map (tRUnit X).inv)

/-- A legal class of representatives, e.g. active ambient arrows displayed
through all specializations. -/
structure Ink (c : Coat R) (a : Active F) extends Medium a where
  unit_inv : ok (F.map c.B.unit.inv)
  unit : ok (F.map c.B.unit.hom)
  mul {g h k} (e : g + h = k) : ok (F.map (c.B.mul e))

theorem Medium.wl {a : Active F} (d : Medium a) {X Y} {f : Mor (F X) (F Y)}
    (hf : d.ok f) (Z) : d.ok (a.wl Z f) :=
  d.seq (d.braid ..) (d.seq (d.wr hf _) (d.braid_inv ..))

namespace Ink

variable {a : Active F} {g h k : G} {X Y Z : N} {c : Coat R} (d : c.Ink a)

theorem pure {f : Mor (F X) (F Y)} (hf : d.ok f) :
    d.ok (Car.pure c.B a f).arr := by
  rw [Car.arr_pure, Graded.eta_hom, AF.map_seq, ← a.wl_passive]
  exact d.seq hf (d.seq (d.runit_inv _) (d.wl d.unit _))

theorem act {u : Car c.B a h X Y} (hu : d.ok u.arr) (e : g + h = k) :
    d.ok (u.act e) := by
  rw [Car.act, Graded.join, AF.map_seq, ← a.wl_passive]
  exact d.seq (d.wr hu _) (d.seq (d.assoc ..) (d.wl (d.mul _) _))

theorem thenTo {u : Car c.B a g X Y} {v : Car c.B a h Y Z}
    (hu : d.ok u.arr) (hv : d.ok v.arr) (e : g + h = k) :
    d.ok (u.thenTo v e).arr :=
  d.seq hu (d.act hv e)

theorem whiskL {u : Car c.B a g X Y} (hu : d.ok u.arr) (Z) :
    d.ok (u.whiskL Z).arr :=
  d.seq (d.wl hu _) (d.assoc_inv ..)

theorem whiskR {u : Car c.B a g X Y} (hu : d.ok u.arr) (Z) :
    d.ok (u.whiskR Z).arr := by
  rw [Car.whiskR, Car.arr_mk, ← a.wr_passive]
  exact d.seq (d.braid ..) (d.seq (d.whiskL hu _) (d.wr (d.braid_inv ..) _))

/-- Legal through `d`: has a representative at this window. -/
def Legal (f : Car R a g X Y) : Prop :=
  ∃ u, c.Rep f u ∧ d.ok u.arr

theorem legal_zero : d.Legal (0 : Car R a g X Y) :=
  ⟨_, c.zero, d.zero⟩

theorem legal_pure {f : Mor (F X) (F Y)} (hf : d.ok f) :
    d.Legal (Car.pure R a f) :=
  ⟨_, c.pure .., d.pure hf⟩

variable {d} {f f' : Car R a g X Y}

theorem Legal.add : d.Legal f → d.Legal f' → d.Legal (f + f')
  | ⟨_,hf,o⟩, ⟨_,hf',o'⟩ => ⟨_, hf.add hf', d.add o o'⟩

theorem Legal.neg : d.Legal f → d.Legal (-f)
  | ⟨_,hf,o⟩ => ⟨_, hf.neg, d.neg o⟩

theorem Legal.regrade (hf : d.Legal f) (e : g = h) :
    d.Legal (f.regrade e) := by
  subst h
  exact hf

theorem Legal.whiskL : d.Legal f → ∀ Z, d.Legal (f.whiskL Z)
  | ⟨_,hf,o⟩, Z => ⟨_, hf.whiskL _, d.whiskL o Z⟩

theorem Legal.whiskR : d.Legal f → ∀ Z, d.Legal (f.whiskR Z)
  | ⟨_,hf,o⟩, Z => ⟨_, hf.whiskR _, d.whiskR o Z⟩

theorem Legal.thenTo {f' : Car R a h Y Z}
    (hf : d.Legal f) (hf' : d.Legal f') (e : g + h = k) :
    d.Legal (f.thenTo f' e) := by

  obtain ⟨u, hf, o⟩ := hf
  obtain ⟨u', hf', o'⟩ := hf'
  exact ⟨_, hf.thenTo hf' e, d.thenTo o o' e⟩

end Ink

end Coat

end OAI.NumberTheory.Langlands.LatticeModifications
