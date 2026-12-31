module

public import OAI.Probability.Langlands.Amal.IID
public import OAI.Probability.Langlands.Amal.Split
public import OAI.Probability.Langlands.Amal.Grid.Loom
public import OAI.Probability.Langlands.Amal.Cube

/-!
# One pinned row and its replica
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Slots Alg

variable {Λ : Type} {A : Ac.{0}}
local notation "S" => Slots Λ ℕ
local notation "Rtr" => Rotor Λ

variable [Abel A] [Measured A] [Tensor A]

structure HalfPair {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] (pin : Env Rtr B) where
  half : Env Rtr B
  mass : half.mass = 1
  halves : IsoA pin.obj (half.obj ⊗ₒ half.obj)
  even (x) :
    pin.act (Rotor.place evens x) ≫ₐ halves.hom = halves.hom ≫ₐ half.act x ▷ₐ half.obj
  odd (x) :
    pin.act (Rotor.place odds x) ≫ₐ halves.hom = halves.hom ≫ₐ half.obj ◁ₐ half.act x

theorem HalfPair.clean {W : World A} {pin : Env Rtr W.B}
    (h : HalfPair pin) (ht : pin.mass = 1) :
    (pin.pull (Slots.project ())).Clean W :=
  have carries : (pin.pull (Slots.project ())).Carries
      (h.half.pull (Slots.project ())) (h.half.pull (Slots.project ())) ev od h.halves :=
    Env.carries _ (fun _ => h.even _) (fun _ => h.odd _)
  carries.clean h.mass ht

variable [TensorMeasured A]

structure Stock (Λ : Type) (W : World A) where
  pin : Env (Rotor Λ) W.B
  split : HalfPair pin
  pin_mass : pin.mass = 1
  row : Env (Rotor Λ) A
  replica {X Y : A} (f : Arr (Rotor Λ) X Y) : row.rk (.self A) f = pin.rk W f
  col : Env (Slots Λ ℕ) A
  iid : Env.IID row Set.univ col

namespace Stock

variable {W : World A} (s : Stock Λ W) {X Y : A}
open Grid

@[instance_reducible] def rest : Env S A := s.col.pull (read tail)

@[instance_reducible] def fixed : Env S W.B :=
  (s.pin.pull (Slots.project 0)).tensor (s.rest.thru W.j.toAF)

@[instance_reducible] def free : Env S A :=
  (s.row.pull (Slots.project 0)).tensor s.rest

theorem fixed_mass : s.fixed.mass = 1 := by
  rw [fixed, Env.mass_tensor, Env.mass_pull, s.pin_mass, one_mul]
  exact (W.scales.len_eq _).trans s.iid.norm

theorem free_iid : Env.IID s.row Set.univ s.free := by
  rw [← union_range_tail]
  exact (Env.iid_project s.iid.base 0).tensor (s.iid.read tail)
    (Set.disjoint_singleton_left.mpr zero_not_tail)

def paper : Cube S A := s.fixed.law W

theorem rk_fold (f : Arr S X Y) :
    s.row.rk (.self A) (s.rest.fold (Slots.project 0) f) = s.fixed.rk W f := by
  rw [s.replica,s.rest.rk_fold]
  rfl

theorem rk_col (f : Arr S X Y) : s.col.rk (.self A) f = s.fixed.rk W f := by
  rw [s.iid.rk_full s.free_iid (colors_univ _),← s.rk_fold, Env.rk_fold]
  rfl

theorem rk_paper (t : Test S A) : obs t s.paper = s.fixed.rk W t.f :=
  s.fixed.obs_law W s.fixed_mass t

theorem paper_eq : s.paper = s.col.law (.self A) :=
  cube_ext fun t => by rw [s.rk_paper,s.col.obs_law (.self A) s.iid.norm,s.rk_col]

theorem rk_single (c : ℕ) (f : Arr Rtr X Y) :
    s.fixed.rk W (push (single c) f) = s.pin.rk W f := by
  rw [← s.rk_col,s.iid.rk_single,s.replica]

end Stock

end OAI.Probability.Langlands.Amal
