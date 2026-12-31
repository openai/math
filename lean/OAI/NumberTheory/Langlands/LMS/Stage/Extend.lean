module

public import OAI.NumberTheory.Langlands.LMS.Stage.Tests
public import OAI.NumberTheory.Langlands.LMS.Stage.ExtensionJump
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Transfer the test hull through an admissible jump
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN

variable {V : Type} {n : V → ℝ}
  {C D : Ac.{0}} [Tensor C] [Rows C] [Tensor D] [Rows D]
  {S : Stage C n} {T : Stage D n}

namespace Candidate

variable {k : Candidate S} (j : Jump k.T T) (h : j.Admissible)

@[instance_reducible]
def extendPad (x : k.TestPad) : (k.extend j h).TestPad where
  pt b p A := j.map p (x.pt b p A)
  centered b p A := j.centered p (x.centered b p A)

theorem preserves_see (q : Query S) (x : ℕ → k.TestPad) (y : k.TestPad)
    (hq : k.see q x y) :
    (k.extend j h).see q (fun i => extendPad j h (x i)) (extendPad j h y) := by
  cases q with
  | @seed p A z hz d =>
    exact (j.dist_map p (y.centered false p A) (k.j.centered p hz)).trans hq
  | @act p A B e i d =>
    have hu := (x i.1).centered i.2 p A
    have hd := (j.dist_map p (y.centered false p B) (hu.act (k.reg.iso e))).trans hq
    rw [j.map_act p _ hu] at hd
    exact hd
  | sun p A i =>
    rw [see] at hq
    exact (congrArg (j.map p) hq).trans
      (j.map_sun p ((x i.1).centered i.2 .gen A))
  | mul p A B i i' =>
    rw [see] at hq
    exact (congrArg (j.map p) hq).trans
      (j.map_regMul p k.reg ((x i.1).centered ..) ((x i'.1).centered ..))
  | J p A i r =>
    exact (j.J_map p (y.centered false .gen A)
      ((x i.1).centered i.2 p A)).trans hq
  | height A _ =>
    exact (j.h_le (y.centered false .gen A)).trans hq
  | split p A B i d =>
    have h1 := y.centered false p A
    have h2 := y.centered true p B
    have hp : (k.sys p).Centered
        ((k.sys p).regMul k.reg (y.pt false p A) (y.pt true p B)) :=
      (h1.mul h2).act _
    have hd := (j.dist_map p ((x i.1).centered i.2 p (A * B)) hp).trans hq
    rw [j.map_regMul p k.reg h1 h2] at hd
    exact hd

theorem preserves_extend : S.tests.Preserves (extendPad j h) where
  fit t x hx := by
    show ∀ b p A, (t b p A).Fits (j.map p (x.pt b p A))
    exact fun b p A => h.fits p (x.centered b p A) (hx b p A)
  see := preserves_see j h

end Candidate

namespace Hull

open Topology.Langlands

open Candidate

variable {k : Candidate S} (H : Hull k) (j : Jump k.T T) (h : j.Admissible)

def extend : Hull (k.extend j h) where
  names := extendPad j h '' H.names
  nonempty := H.nonempty.image _
  reflects := TestFamily.Reflects.image H.reflects (preserves_extend j h)

theorem extend_named (p : RefSite V) {A} (x : (k.extend j h).Pt p A) :
    (H.extend j h).Named p x ↔ ∃ y : k.Pt p A, H.Named p y ∧ j.map p y = x :=
  ⟨by
    rintro ⟨_, ⟨u, hu, rfl⟩, b, rfl⟩
    exact ⟨_, ⟨u, hu, b, rfl⟩, rfl⟩,
   by
    rintro ⟨_, ⟨u, hu, b, rfl⟩, rfl⟩
    exact ⟨_, ⟨u, hu, rfl⟩, b, rfl⟩⟩

theorem pull (x : ℕ → k.TestPad) (hx : ∀ i, x i ∈ H.names)
    (y : (k.extend j h).TestPad) :
    ∃ z ∈ H.names, ∀ q, (k.extend j h).see q (fun i => extendPad j h (x i)) y →
      k.see q x z :=
  H.reflects _ (preserves_extend j h) x hx y

end Hull
end OAI.NumberTheory.Langlands.LMS.Stage
