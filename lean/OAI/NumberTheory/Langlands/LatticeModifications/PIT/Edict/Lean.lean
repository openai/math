module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Arrow
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-! # Leaning packets

Shift yaw by some d (`tilt`). We set up a convenient *strict*
packet functor vanishing no information about actual sheets.
Only takes raw Go.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict

open _root_.CategoryTheory

variable {I D ι : Type} [AddCommGroup D] {M : Machine I} (e : Edict M D ι)

@[instance_reducible]
def lean (p : e.Packet) (d : D) : e.Packet where
  val := p.val.tilt d
  ok := by
    obtain ⟨⟨⟨a,b,c⟩,u,v⟩,_⟩ := p.ok
    have w : (p.val.tilt d).tag.width = p.val.tag.width := add_zero _
    have y : (p.val.tilt d).tag.year = p.val.tag.year := add_zero _
    refine ⟨⟨⟨?_,b,?_⟩,u,v⟩,trivial⟩
    · rw [w,y]; exact a
    · rw [y]; exact c

structure Leans : Prop where
  go {p q : e.Packet} {b f} (d : D) :
    e.program.Go b p.val q.val f →
      e.program.Go b (e.lean p d).val (e.lean q d).val f
  slide {p : e.Packet} {d} :
    e.head.eff d → e.program.Go false p.val (e.lean p (-d)).val (MX.id _ _)

variable {e} {p q : e.Packet}

def leaned (d : D) : (p ⟶ q) →ₗ[ℚ] (e.lean p d ⟶ e.lean q d) :=
  (e.program.arrow _ _).comp e.program.rep

theorem Leans.arrow (L : e.Leans) {f} (d) (hf : e.program.Go false p.val q.val f) :
    leaned d (e.program.arrow p q f) = e.program.arrow (e.lean p d) (e.lean q d) f := by
  rw [leaned, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  exact e.program.arrow_zero _ _ (L.go d (e.program.go_rep_arrow_sub p q hf))

@[instance_reducible]
def Leans.wind (L : e.Leans) (d : D) : e.Packet ⥤ e.Packet where
  obj p := e.lean p d
  map f := leaned d f
  map_id p := L.arrow d (.id p.val)
  map_comp {p q r} f g := by
    have a := e.program.go_rep f
    have b := e.program.go_rep g
    let u := (e.program.rep f).seq (e.program.rep g)
    calc
      leaned d (f ≫ g) = e.program.arrow (e.lean p d) (e.lean r d) u :=
        L.arrow d (.seq q.ok a b)
      _ = leaned d f ≫ leaned d g := (e.program.arrow_comp (L.go d a) (L.go d b)).symm

instance (L : e.Leans) (d) : (L.wind d).Additive where
  map_add {_ _ f g} := map_add (leaned d) f g

theorem Leans.wind_arrow (L : e.Leans) {f} (d) (hf : e.program.Go false p.val q.val f) :
    (L.wind d).map (e.program.arrow p q f) =
      e.program.arrow ((L.wind d).obj p) ((L.wind d).obj q) f :=
  L.arrow d hf

@[instance_reducible]
def Leans.fly (L : e.Leans) {d} (h : e.head.eff d) :
    𝟭 e.Packet ⟶ L.wind (-d) where
  app p := e.program.arrow _ _ (MX.id _ _)
  naturality p q f := by
    rw [← e.program.arrow_rep f, Functor.id_map]
    have a := e.program.go_rep f
    rw [L.wind_arrow _ a]
    refine (e.program.arrow_comp a (L.slide h)).trans (Eq.trans ?_
      (e.program.arrow_comp (L.slide h) (L.go _ a)).symm)
    congr 1
    exact (MX.seq_id _).trans (MX.id_seq _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict
