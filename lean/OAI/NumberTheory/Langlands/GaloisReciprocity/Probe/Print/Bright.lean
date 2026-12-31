module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print.Capture
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Lamp

/-!
# The criterion at each width: a bright script
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print

open Probability.Langlands

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)} {d : ProbeData ι S} {D : Hub}
    {X : Print K d D} {P : d.I ⊕ d.J → Param (galMask K S)} {w : d.Wire D.K}
    {m : Modulation S}

open BlochKato Cal Cov EN Vent LinearAlgebra.Langlands.MatrixTape Assay _root_.Filter TimeGroup
open scoped Topology RealInnerProductSpace

structure Bright (X : Print K d D) (w : d.Wire D.K) (m : Modulation S)
    {k} {B : Surface (X.C.G k)} (E : Engine B)
    (s : Script B.D (Strip (D.W k) (Shape d.size))) : Prop where
  valid : s.Valid
  only : s.relOnly = s
  dark y : X.lit m (X.C.blur k y) = 0 → s.rel y = 0
  trans y : X.Transmission w m E.X y (s.rel y)

variable {hd : d.Basic}
    {k : ℕ} {B : Surface (X.C.G k)} (E : Engine B)

def lamp [DecidableEq (Shape d.size)] (m : Modulation S)
    (s : Script B.D (Strip (D.W k) (Shape d.size)))
    (c : Shuttle (X.pack hd).shape (D.W k) E.X) :
    Lamp E (Strip (D.W k) (Shape d.size)) (Herm (Shape d.size)) where
  script := s
  glow y := X.lit m (X.C.blur k y)
  point x := c (X.stack hd) (exp (-x))

def fixture (m : Modulation S) : Scene := ⟨0,m.D,∅⟩

variable {E} {s : Script B.D (Strip (D.W k) (Shape d.size))}

lemma Bright.sat (hb : X.Bright w m E s) (h : X.Sound P w m)
    (hd : d.Basic) (hm : m.Basic) (y) :
    dist ((s.rel y).state E.X) 0 = ‖X.lit m (X.C.blur k y)‖ := by
  by_cases hy : X.lit m (X.C.blur k y) = 0
  · simp [hb.dark y hy, hy]
  · have hp := (h.lit_mem hm hy).2
    obtain ⟨g, hg, _⟩ := h.record_color y hp
    rw [h.lit_norm hd hm hp]
    exact (hb.trans y hy g hg 1 isUnit_one).cost

lemma Bright.lamp_valid [DecidableEq (Shape d.size)]
    (hb : X.Bright w m E s) (h : X.Sound P w m) (hm : m.Basic)
    (he : E.Sound) (c : Shuttle (X.pack hd).shape (D.W k) E.X)
    {r} (hr : ∀ z, ‖X.lit m z‖ ≤ r) :
    (lamp E m s c).Valid (fixture m) r where
  sound := he
  valid := hb.valid
  only := hb.only
  band y hy := by
    have e : X.lit m (X.C.blur k y) = 0 := by
      by_contra ne
      exact hy (h.lit_mem hm ne).1
    exact ⟨hb.dark y e, e⟩
  sat := hb.sat h hd hm
  bound _ := hr _

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Print
