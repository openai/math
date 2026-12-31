module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Flux
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.GridLaw

/-!
# Offset payment
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open Supply PIT Emission Probe _root_.CategoryTheory

def initial (y : ℚ) {I : Type} : Entry I ℚ :=
  ⟨0,0,y⟩

lemma licit_offset {I ι σ : Type} {M : Machine I} {d : σ → ℕ} {A : Atlas M d}
    {e : Edict M ℚ ι} {θ r} (h : A.Licit e 0 θ r) (y : ℚ) :
    A.Licit e (initial y) θ r :=
  { h with
    origin :=
      ⟨⟨h.origin.approaches, h.origin.allowed, h.origin.term⟩,
        h.origin.usage, h.origin.bound⟩ }

variable {K : Ac.{0}} [Tensor K] {I : Type} {U : UFrame I}
  {T : Theme I} {x : Years K T} {p : ∀ i, Lamp (x i).bench}
  {F G : Face} {a : ℚ} {m n : T.Records} {b : x.Buttons} {s : ℕ → ℕ}
  {t : Torches x p} {d : Deck U}

variable {σ : Type} [Finite σ] {f : σ → Fee} {A : σ → Forge (x.machine m)}

def offset (y : ℚ) (f : σ → Fee) (z : Forge.Wheel A) (c : Stamp (x.machine m)) :
    Abacus (x.machine m) ℚ (Line ℚ (Forge.dims A)) where
  stamp := c
  ruler :=
    { reel := z.reel
      tag := fun l => Atlas.tag (initial y) (dial f) l.level }

def Fee.shifted (F : Face) (y : ℚ) (f : σ → Fee) : Lab.Stencil σ (Option F) where
  origin := Fee.label F ⟨0,y⟩
  dir i := (f i).label F

namespace Torches

omit [Finite σ] in
lemma stencil_offset {y : ℚ} :
    (t.decree U F a m).stencil (initial y) (dial f) = Fee.shifted F y f := by
  unfold Edict.stencil Fee.shifted
  exact congrArg (Lab.Stencil.mk _) (funext fun _ => Fee.lab _)

variable {z : Forge.Wheel A} {c : Stamp (x.machine m)}

variable [Forge.WheelLaw] [GridLaw]

lemma Paid.offset_calibrated
    (ok : t.Paid U F a f z) (g : t.Backed U F a m b s) (y : ℚ) :
    (offset y f z c).ruler.Calibrated (t.decree U F a m) (Fee.shifted F y f) := by
  have h := (licit_offset (Forge.WheelLaw.licit g.basic ok) y).ready g.basic
  rw [← stencil_offset (t := t) (U := U) (a := a) (m := m)]
  -- as Forge.dialLaw
  exact {
    accepts := fun l => h.ok l.level
    go := fun {l k} f => h.go (x := l.level) (y := k.level) f
    id := h.line.map_id
    comp := h.line.map_comp
    add := h.toLive.lineAdd
    rank := h.rank
    label := h.label
    koszul := h.koszul
  }

variable [Serre.Available.{0}]

lemma Paid.offset_valid_at {r}
    (ok : t.Paid U F a f z) (g : t.Backed U F a m b s) (hk : x.AtMark U m F r c) (y : ℚ) :
    (offset y f z c).Valid (t.bill U F a m) (Fee.shifted F y f) r (.id _) :=
  let h := ok.offset_calibrated (c := c) g y
  ⟨g.placed hk h.accepts,h⟩

lemma Paid.offset_valid
    (ok : t.Paid U F a f z) (g : t.Backed U F a m b s) (y : ℚ) :
    (offset y f z (x.scenery.stamp m F)).Valid (t.bill U F a m) (Fee.shifted F y f) 1 (.id _) :=
  ok.offset_valid_at g g.choose_spec.age.atMark y

end Torches
end OAI.NumberTheory.Langlands.LatticeModifications.XP
