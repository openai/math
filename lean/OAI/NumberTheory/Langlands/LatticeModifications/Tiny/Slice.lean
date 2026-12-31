module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus

/-!
# Restricting a calibrated ruler to some axes
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open PIT Probe _root_.CategoryTheory
set_option autoImplicit false

variable {I : Type} {M : Machine I} {D ι : Type} [AddCommGroup D] {e : Edict M D ι}

section
variable {A T : Type} [SmallCategory A] [SmallCategory T]

def reelSlice (f : A ⥤ T) (t : Emission.Reel M T) : Emission.Reel M A where
  packet x := t.packet (f.obj x)
  map g := t.map (f.map g)

def rulerSlice (f : A ⥤ T) (t : Ruler M D T) : Ruler M D A where
  reel := reelSlice f t.reel
  tag x := t.tag (f.obj x)

variable {t : Ruler M D T}

theorem runs_slice (f : A ⥤ T) (h : t.Runs e) : (rulerSlice f t).Runs e where
  accepts x := h.accepts (f.obj x)
  go g := h.go (f.map g)
  id := (f ⋙ t.pipe e h).map_id
  comp := (f ⋙ t.pipe e h).map_comp

def slice (f : A ⥤ T) (a : Abacus M D T) : Abacus M D A where
  stamp := a.stamp
  ruler := rulerSlice f a.ruler

end

variable {τ σ : Type} [Finite τ] [Finite σ] {d : τ → ℕ} {d' : σ → ℕ}
  {s : Lab.Stencil σ ι}

open DG

structure Slicing (s : Lab.Stencil σ ι) (g : Lab.Stencil τ ι)
    (f : Line ℚ d ⥤ Line ℚ d') [f.Additive] : Prop where
  label (x) : s.label (f.obj (bundle d x)).level = g.label x
  koszul (x i) {h : ℚ} (hh : 0 ≤ h) :
    ∃ y j, (cpx.map f).obj (ks d x i hh) = ks d' y j hh

variable {g : Lab.Stencil τ ι} {f : Line ℚ d ⥤ Line ℚ d'} [f.Additive]

theorem calibrated_slice {t : Ruler M D (Line ℚ d')}
    (c : Slicing s g f) (h : t.Calibrated e s) :
    (rulerSlice f t).Calibrated e g where
  toRuns := runs_slice f h.toRuns
  add := by
    change (f ⋙ t.pipe e h.toRuns).Additive
    have := h.add
    infer_instance
  rank x := h.rank _
  label x := (h.label _).trans (c.label x)
  koszul x i _ hh := by
    obtain ⟨y,j,r⟩ := c.koszul x i hh
    rw [ks, Cube.map_tot] at r
    have := h.add
    let z := t.pipe e h.toRuns
    change e.program.test.null (Cube.tot ((koszul d x i hh ⋙ f) ⋙ z))
    rw [← Cube.map_tot, r, ks, Cube.map_tot]
    exact h.koszul y j hh

theorem valid_slice {a : Abacus M D (Line ℚ d')} {B : Playbill M D ι}
    {G : Graph} {k : G.Map B.seeds} {r : ℝ}
    (c : Slicing s g f) (h : a.Valid B s r k) :
    (slice f a).Valid B g r k where
  pos := h.pos
  scaled := h.scaled
  packet t := h.packet (f.obj t)
  seed := h.seed
  calibrated := calibrated_slice c h.calibrated

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
