module

public import OAI.NumberTheory.Langlands.Transverse.Echo

/-!
# Saturating echoes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse.Echo

open scoped Ac


open Filter

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} (E : Echo r)

def Sat {X X' Y Y'} (x : E.Frame X X') (y : E.Frame Y Y')
    (f : ∀ n, Mor (X n) (Y n)) (f' : ∀ i, Mor (X' i) (Y' i)) : Prop :=
  ∃ g', E.Link x y f g' ∧ ∀ᶠ i in E.u, g' i = f' i

theorem toSat {X X' Y Y'} {x : E.Frame X X'} {y : E.Frame Y Y'} {f f'}
    (h : E.Link x y f f') : E.Sat x y f f' :=
  ⟨_, h, Eventually.of_forall fun _ => rfl⟩

def thicken : Echo r where
  I := E.I
  u := E.u
  proper := E.proper
  countable := E.countable
  Frame := E.Frame
  diag := E.diag
  mul := E.mul
  Link := E.Sat
  battery := E.battery
  arrow x y f := by
    obtain ⟨_,h⟩ := E.arrow x y f
    exact ⟨_,E.toSat h⟩
  equal := by
    rintro X X' Y Y' x y f f' g g' ⟨_, hf, qf⟩ ⟨_, hg, qg⟩ h
    filter_upwards [E.equal hf hg h,qf,qg] with i hi qi si
    exact qi.symm.trans (hi.trans si)
  ident x := E.toSat (E.ident x)
  zero x y := E.toSat (E.zero x y)
  seq := by
    rintro X X' Y Y' Z Z' x y z f f' g g' ⟨_,hf,qf⟩ ⟨_,hg,qg⟩
    refine ⟨_,E.seq hf hg,?_⟩
    filter_upwards [qf,qg] with i qi si
    exact congrArg₂ _ qi si
  tensor := by
    rintro X X' Y Y' Z Z' W W' x y z w f f' g g' ⟨_,hf,qf⟩ ⟨_,hg,qg⟩
    refine ⟨_,E.tensor hf hg,?_⟩
    filter_upwards [qf,qg] with i qi si
    exact congrArg₂ _ qi si
  assoc x y z := E.toSat (E.assoc x y z)
  pair f := E.toSat (E.pair f)

theorem sat_inv {X X' Y Y'} {x : E.Frame X X'} {y : E.Frame Y Y'}
    (f : ∀ n, IsoA (X n) (Y n)) (f' : ∀ i, IsoA (X' i) (Y' i))
    (h : E.Link x y (fun n => (f n).hom) (fun i => (f' i).hom)) :
    E.Sat y x (fun n => (f n).inv) (fun i => (f' i).inv) := by
  obtain ⟨g,hg⟩ := E.arrow y x (fun n => (f n).inv)
  refine ⟨g,hg,?_⟩
  filter_upwards [E.equal (E.seq h hg) (E.ident x)
    (Eventually.of_forall fun n => (f n).hom_inv)] with i hi
  calc g i = (f' i).inv ≫ₐ (f' i).hom ≫ₐ g i := (IsoA.inv_hom_seq ..).symm
    _ = _ := by rw [hi, Mor.seq_aid]

end OAI.NumberTheory.Langlands.Transverse.Echo
