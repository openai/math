module

import OAI.NumberTheory.Langlands.ConcreteBasic
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp
public import OAI.NumberTheory.Langlands.FullSub.AbelFullSub
import OAI.NumberTheory.Langlands.AcBasic

/-!
# Short coefficients of a lamp

A film is a heart with depth and factor (no bench). Its short coefficients
are objects killed by depth. This full subcategory is closed under
subquotients. Use length rescaled by the factor.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open scoped Ac

structure Film where
  H : Heart
  τ : AT (AF.id H.C) (AF.id H.C)
  factor : ℝ
  pos : 0 < factor

namespace Film

variable (p : Film)
abbrev C := p.H.C

abbrev depth (X : p.C) : Mor X X :=
  p.τ.app X

def Clear (X : p.C) :=
  p.depth X = 0

variable {X Y : p.C}

theorem natural (f : Mor X Y) :
    f ≫ₐ p.depth Y = p.depth X ≫ₐ f :=
  p.τ.natural f

@[instance_reducible]
def clear : FullSub p.C where
  mem := p.Clear
  zero := by
    unfold Clear
    rw [← Mor.aid_seq (p.depth 0), Mor.aid_zero, Mor.zero_seq]
  add x y := by
    unfold Clear at *
    apply bip.ext_out
    · rw [p.natural, x, Mor.zero_seq, Mor.seq_zero]
    · rw [p.natural, y, Mor.zero_seq, Mor.seq_zero]

variable {p} in
theorem Clear.sub (h : p.Clear Y) {f : Mor X Y} (i : f.Monic) : p.Clear X := by
  unfold Clear at *
  rw [← i.cancel, ← p.natural, h, Mor.seq_zero, Mor.zero_seq]

variable {p} in
theorem Clear.quot (h : p.Clear X) {f : Mor X Y} (i : f.Epic) : p.Clear Y := by
  unfold Clear at *
  rw [← i.cancel, p.natural, h, Mor.zero_seq, Mor.seq_zero]

instance : p.clear.Stable :=
  p.clear.stable_of_chosen
    (fun _ x _ => Clear.sub x (Sb.incl_monic _))
    (fun _ _ y => Clear.quot y (Sb.proj_epic _))

/-- Short coefficients. -/
@[instance_reducible]
def Short : Heart where
  C := p.clear.cat
  measured := {
    len := {
      toFun B := p.factor * len p.C (p.clear.incl B)
      zero := by change _ * len p.C 0 = _; simp
      add h := by rw [(len p.C).add (p.clear.incl_exact h), mul_add]
      nonneg _ := mul_nonneg p.pos.le ((len p.C).nonneg _)
    }
    faithful B e := len_faithful p.C (p.clear.incl B) ((mul_eq_zero.mp e).resolve_left p.pos.ne')
  }

@[instance_reducible]
def skim (X : p.C) : p.Short.C :=
  ⟨(p.depth X).range.quot, by
    change p.depth _ = _
    rw [← (p.depth X).range.proj_epic.cancel, p.natural, Mor.seq_zero]
    exact (p.depth X).seq_range_proj⟩

def ν (X : p.C) : ℝ := len p.Short.C (p.skim X)

@[instance_reducible]
def incl : AF p.Short.C p.C := p.clear.incl

theorem length (Y : p.Short.C) :
    len p.Short.C Y = p.factor * len p.C (p.incl Y) :=
  rfl

end Film

variable {B : Bench}

@[instance_reducible]
def Lamp.film (p : Lamp B) : Film :=
  ⟨p.H,p.τ,p.factor,p.pos⟩

abbrev Lamp.Short (p : Lamp B) := p.film.Short

theorem Lamp.film_ν (p : Lamp B) (X) : p.film.ν X = p.ν X := rfl

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
