module

public import OAI.NumberTheory.Langlands.EmberWindow

/-!
Abstract photograph of the badge and dust-array kernel cuts on a
station. Incidence (for static projections and inclusions) and
cylinder are all one needs from the specialization and assembly here.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open scoped Ac

variable {K : Ac.{0}} [Tensor K]
variable {C : Ac.{0}} [Abel C] [Measured C] {F : AF K C}

structure Layout (m : Mill K Badge) (p : Porthole F) where
  base (a) : Sb (F (m.b.v a))
  col (c) : Sb (F (m.cell c).col)
  row (c) : Sb (F (m.cell c).row)
  col_diag (c) : Sb.Diagonal F (fun _ : Bits c.G => m.term c.A c.G)
    (col c) (fun _ => p.cyl (m.car c.G) (base c.A))
  row_diag (c) : Sb.Diagonal F (fun i : Pair c.G => m.term (c.A ∪ i.j) c.G)
    (row c) (fun i => p.cyl (m.car c.G) (base (c.A ∪ i.j)))

variable {N : Ac.{0}} [Tensor N]
variable {G : TFun K N} {m : Mill K Badge}

def Chart.layout {R : AF N C} (g : Chart m G) (p : Porthole R) :
    Layout m (p.pull G) where
  base a := (g.base a).drop R
  col c := (g.col c).drop R
  row c := (g.row c).drop R
  col_diag c := by simp only [g.cyl_base]; exact g.diagonal ..
  row_diag c := by simp only [g.cyl_base]; exact g.diagonal ..

variable {D : Ac.{0}} [Abel D] [Measured D] {E : AF K D}

/-- Change of station: one or many inputs. -/
structure Pack (J : Type) (q : Porthole E) (p : Porthole F) where
  sp {X : K} (a : J → Sb (E X)) : Sb (F X)
  sends {X Y} (f : Mor X Y) {a b} :
    (∀ j, (E.map f).push (a j) ≤ b j) → (F.map f).push (sp a) ≤ sp b
  cyl {X} (Y) (a : J → Sb (E X)) :
    p.cyl Y (sp a) = sp (fun j => q.cyl Y (a j))

namespace Pack
variable {J : Type} {q : Porthole E} {p : Porthole F} (s : Pack J q p)
variable {ι : Type} [Finite ι]

theorem diagonal {X : ι → K} {a : J → Sb (E (bipro X))} {b : ∀ i, J → Sb (E (X i))}
    (h : ∀ j, Sb.Diagonal E X (a j) (fun i => b i j)) :
    Sb.Diagonal F X (s.sp a) (fun i => s.sp (b i)) where
  incl i := s.sends _ (fun j => (h j).incl i)
  proj i := s.sends _ (fun j => (h j).proj i)

def layout (g : J → Layout m q) : Layout m p where
  base a := s.sp (fun j => (g j).base a)
  col c := s.sp (fun j => (g j).col c)
  row c := s.sp (fun j => (g j).row c)
  col_diag c := by simp only [s.cyl]; exact s.diagonal (fun j => (g j).col_diag c)
  row_diag c := by simp only [s.cyl]; exact s.diagonal (fun j => (g j).row_diag c)

end Pack
end OAI.NumberTheory.Langlands.LatticeModifications.Dust
