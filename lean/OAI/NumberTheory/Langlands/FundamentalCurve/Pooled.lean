module

public import OAI.NumberTheory.Langlands.FundamentalCurve.GameBasic

/-!
# Finite-support arguments

Background operators and observables supported on some finite
word. Factored commutation criteria.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Shadow

variable {k : Type} [Field k]

namespace Shadow.Stage

variable {X W : Type} {P : Pool W} {m : Model k P}
  (B : Stage (fun _ : X => m)) {f g : X → m.R}

/-- Pool background (on some word). -/
def Pooled (f : X → m.R) : Prop := ∃ I, f ∈ B.bg I

/-- Observable (on some word). -/
def Seen (f : X → m.R) : Prop := ∃ I, B.Obs I f

/-- Passes commutator tests (on some word), background not required. -/
def Accepted (f : X → m.R) : Prop := ∃ I, ∀ x, B.Accept I x (f x)

theorem seen (a : B.Chart) : B.Seen (fun x => B.read x a) := a.property

variable {B}

theorem Seen.chart (h : B.Seen f) : ∃ a : B.Chart, ∀ x, B.read x a = f x :=
  ⟨⟨f, h⟩, fun _ => rfl⟩

theorem Seen.pooled (h : B.Seen f) : B.Pooled f :=
  let ⟨_, a⟩ := h; ⟨_, a.bg⟩

theorem Seen.accepted (h : B.Seen f) : B.Accepted f :=
  let ⟨_, a⟩ := h; ⟨_, a.accept⟩

open scoped Classical

theorem Pooled.seen (h : B.Pooled f) (k : B.Accepted f) : B.Seen f :=
  let ⟨I, a⟩ := h
  let ⟨J, b⟩ := k
  ⟨I ∪ J, B.mono Finset.subset_union_left a, fun _ => (b _).mono Finset.subset_union_right⟩

theorem Pooled.mul (hf : B.Pooled f) (hg : B.Pooled g) : B.Pooled (f * g) :=
  let ⟨I, a⟩ := hf
  let ⟨J, b⟩ := hg
  ⟨_, (B.bg (I ∪ J)).mul_mem (B.mono Finset.subset_union_left a)
    (B.mono Finset.subset_union_right b)⟩

theorem Pooled.move (hf : B.Pooled f) (p : P.Move) :
    B.Pooled (fun x => m.move p (f x)) :=
  let ⟨_, a⟩ := hf; ⟨_, B.move p a⟩

theorem Accepted.of_two {q}
    (hf : B.Accepted f) (hg : B.Accepted g)
    (h : ∀ x y, Commute (f x) y → Commute (g x) y → Commute (q x) y) :
    B.Accepted q :=
  let ⟨I, a⟩ := hf
  let ⟨J, b⟩ := hg
  ⟨I ∪ J, fun x _ _ k => h x _ (a x _ _ (k.mono Finset.subset_union_left))
    (b x _ _ (k.mono Finset.subset_union_right))⟩

theorem Accepted.mul (hf : B.Accepted f) (hg : B.Accepted g) :
    B.Accepted (f * g) :=
  hf.of_two hg fun _ _ a b => a.mul_left b

theorem Accepted.sub (hf : B.Accepted f) (hg : B.Accepted g) :
    B.Accepted (f - g) :=
  hf.of_two hg fun _ _ a b => a.sub_left b

end Shadow.Stage

/-- A division with compatibility through singularities. -/
structure Pays {R : Type*} [Ring R] (d f q : R) : Prop where
  mul : d * q = f
  unit : q = 0 ∨ IsUnit d

namespace Pays

variable {R : Type*} [Ring R] {d f q : R}

theorem zero (h : Pays d f q) (hz : f = 0) : q = 0 := by
  rcases h.unit with e|u
  · exact e
  · exact u.mul_left_cancel (by rw [h.mul, hz, mul_zero])

theorem right (h : Pays d f q) (a) : Pays d (f * a) (q * a) :=
  ⟨by rw [← mul_assoc, h.mul], h.unit.imp_left (fun e => by rw [e, zero_mul])⟩

theorem commute (h : Pays d f q) {x} (a : Commute d x) (b : Commute f x) : Commute q x := by
  rcases h.unit with e|u
  · rw [e]; exact Commute.zero_left _
  · show q * x = x * q
    apply u.mul_left_cancel
    rw [← mul_assoc, h.mul, b.eq, ← h.mul, ← mul_assoc, ← a.eq, mul_assoc]

end Pays

namespace Shadow.Stage

variable {X W : Type} {P : Pool W} {m : Model k P}
  {B : Stage (fun _ : X => m)}

theorem Pooled.divide {q : X → m.R} (hq : B.Pooled q) {f d : B.Chart}
    (h : ∀ x, Pays (B.read x d) (B.read x f) (q x)) :
    ∃ g : B.Chart, d * g = f ∧ ∀ x, B.read x g = q x := by
  obtain ⟨g, e⟩ := (hq.seen ((B.seen d).accepted.of_two (B.seen f).accepted
    (fun x _ => (h x).commute))).chart
  exact ⟨_, Chart.ext (fun x => by rw [map_mul, e, (h x).mul]), e⟩

end Shadow.Stage

namespace Game

open CategoryTheory

variable {G : Ground} (g : Game G k)

theorem pooled_subst {c d} {f} (h : (g.stage d).Pooled f) (u : c ⟶ d) :
    (g.stage c).Pooled (fun x => f (u.act x)) :=
  let ⟨_, a⟩ := h; ⟨_, g.bg_subst u a⟩

end Game
end OAI.NumberTheory.Langlands.FundamentalCurve
