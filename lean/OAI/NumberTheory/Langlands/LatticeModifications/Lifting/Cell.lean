module

public import OAI.NumberTheory.Langlands.Law.Basic

/-!
# Kernels-to-cokernels
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lifting

open scoped Ac

variable {C H : Ac.{0}} [Abel H]

/-- A morphism between a kernel and a cokernel, on chosen presentations. -/
structure Cell {X Y X' Y' : H} (f : Mor X Y) (g : Mor X' Y') where
  K : H
  i : Mor K X
  mono : i.Monic
  ker : ExactA i f
  Q : H
  p : Mor Y' Q
  epi : p.Epic
  coker : ExactA g p
  d : Mor K Q

namespace Cell

variable {X Y X' Y' : H} {f : Mor X Y} {g : Mor X' Y'}

def std (d : Mor f.ker.obj g.range.quot) : Cell f g where
  K := _
  i := f.ker.incl
  mono := f.ker.incl_monic
  ker _ := Sb.mem_iff (S := f.ker)
  Q := _
  p := g.range.proj
  epi := g.range.proj_epic
  coker _ := Sb.proj_eq_zero
  d := d

/-- The relation "on kernel x, d(x) = y modulo image"
on generalized elements, used to write naturality conditions. -/
def Spec (c : Cell f g) {P : H} (x : Mor P X) (y : Mor P Y') : Prop :=
  ∃ k, k ≫ₐ c.i = x ∧ k ≫ₐ c.d = y ≫ₐ c.p

end Cell

/-- Family on arrows, natural in commutative squares. -/
structure Differential (F G : AF C H) where
  app : ∀ {X Y : C} (f : Mor X Y), Cell (F.map f) (G.map f)
  natural {X Y X' Y'} {f : Mor X Y} {g : Mor X' Y'}
    {u : Mor X X'} {v : Mor Y Y'} (h : f ≫ₐ v = u ≫ₐ g) :
    ∀ {P : H} {x : Mor P (F X)} {y : Mor P (G Y)},
    (app f).Spec x y → (app g).Spec (x ≫ₐ F.map u) (y ≫ₐ G.map v)

namespace Differential

variable {F G : AF C H}

/-- Rank proposed by the triangular construction. -/
def rank [Measured H] (d : Differential F G) {X Y : C} (f : Mor X Y) : ℝ :=
  (len H).rk (F.map f) + (len H).rk (G.map f) + (len H).rk (d.app f).d

/-- Naturality w.r.t. tensoring by coefficients. No coherence of
the moves at products or unit is assumed. -/
def Respects {A : Ac.{0}} [Tensor A] (d : Differential F G)
    (S : ActionA C A) (T : ActionA H A)
    (m : BiAI (T.pre F (AF.id A)) (S.post F))
    (n : BiAI (T.pre G (AF.id A)) (S.post G)) : Prop :=
  ∀ (a : A) {X Y} (f : Mor X Y) {P : H} {x : Mor P (F X)} {y : Mor P (G Y)},
    (d.app f).Spec x y →
    (d.app (S.map f (aid a))).Spec
      (T.map x (aid a) ≫ₐ (m.app X a).hom)
      (T.map y (aid a) ≫ₐ (n.app Y a).hom)

end Differential
end OAI.NumberTheory.Langlands.LatticeModifications.Lifting
