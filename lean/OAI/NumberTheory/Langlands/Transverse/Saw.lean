module

public import OAI.NumberTheory.Langlands.Transverse.Flag
public import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.WireSys.Estimates
import OAI.NumberTheory.Langlands.TensorPP.PPBasic

/-!
# Choosing transverse charts from a flag
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse

open scoped Ac

variable {C : Ac.{0}} [Tensor C] {r : C → ℝ} {P : PP C}

variable {X Y Z A B : C}

/-- A rank-indexed family of arrows projecting every flat cylinder
of the corresponding rank on the nose. -/
structure Saw (X Y : C) where
  target (t : ℝ) : C
  row (t : ℝ) : Mor (X ⊗ₒ Y) (target t)
  fac {s t : ℝ} : s ≤ t → ∃ a, row t ≫ₐ a = row s

namespace Saw

def Good (r : C → ℝ) (s : Saw X Y) : Prop :=
  ∀ T : WireSys C, T.mass = r → ∀ (p : T.pred X), T.Flat p →
    T.map (s.row (rk p)) (T.ten.cyl Y p) = ⊤ ∧
    T.mass (s.target (rk p)) = rk (T.ten.cyl Y p)

instance : Nonempty (Saw X Y) :=
  ⟨.mk (fun _ => _) (fun _ => aid _) (fun _ => ⟨_, Mor.seq_aid _⟩)⟩

variable {s : Saw X Y}

def wide (s : Saw X Y) (Z : C) : Saw X (Y ⊗ₒ Z) where
  target t := s.target t ⊗ₒ Z
  row t := (tAssoc ..).inv ≫ₐ s.row t ▷ₐ Z
  fac h := by
    obtain ⟨a,ha⟩ := s.fac h
    refine ⟨a ▷ₐ Z, ?_⟩
    rw [Mor.seq_assoc, ← wr_seq, ha]

theorem Good.wide (h : s.Good r) (Z : C) : (s.wide Z).Good r := by
  intro T hT p hp
  obtain ⟨a,b⟩ := h T hT p hp
  simp only [Saw.wide]
  constructor
  · rw [← T.ten.cyl_assoc, T.map_seq, ← T.map_seq (tAssoc ..).hom, IsoA.hom_inv, T.map_aid,
      ← T.ten.cyl_map, a, T.ten.cyl_top]
    rfl
  · rw [T.mass_tensor, b, T.rk_cyl, T.rk_cyl, T.mass_tensor, mul_assoc]

def move (s : Saw X Y) (i : IsoA Z Y) : Saw X Z where
  target := s.target
  row t := X ◁ₐ i.hom ≫ₐ s.row t
  fac h := by
    obtain ⟨a,ha⟩ := s.fac h
    exact ⟨a, by rw [Mor.seq_assoc, ha]⟩

theorem Good.move (h : s.Good r) (i : IsoA Z Y) : (s.move i).Good r := by
  intro T hT p hp
  obtain ⟨a,b⟩ := h T hT p hp
  simp only [Saw.move]
  constructor
  · rw [T.map_seq, T.ten.cyl_iso, a]
    rfl
  · rw [b, T.rk_cyl, T.rk_cyl, T.mass_iso i]

theorem Good.fits (h : s.Good r) (hz : FitsIn Y Z) : ∃ t : Saw X Z, t.Good r := by
  obtain ⟨A,⟨i⟩⟩ := hz
  exact ⟨_, (h.wide A).move i.symm⟩

end Saw

open Filter

/-- Canonical choice. Good whenever any good saw exists. -/
def ruler (r : C → ℝ) (X Y : C) : Saw X Y :=
  Classical.epsilon (Saw.Good r)

theorem ruler_good (h : ∃ s : Saw X Y, s.Good r) : (ruler r X Y).Good r :=
  Classical.epsilon_spec h

theorem Flagged.ruler (h : Flagged r) (X : C) :
    ∀ᶠ B in batteryFilter r, ∀ Y, FitsIn B Y → (ruler r X Y).Good r := by
  filter_upwards [h X] with B hB
  obtain ⟨s,hs⟩ := hB
  have hg : Saw.Good r ⟨s.target, s.proj, hs.fac⟩ := by
    intro T hT p hp
    dsimp
    subst r
    have size : T.mass (s.target (rk p)) = rk p := by
      rw [hs.size, max_eq_left (show 0 ≤ rk p from T.eval_mass.nonneg p), min_eq_right (T.rk_le_mass p)]
    constructor
    · refine eq_of_le_of_rk_ge le_top ?_
      have hit := (hs.projects (rk p)).image_flat rfl hp
      rw [size, min_self, sub_zero, hs.battery, mul_one] at hit
      exact size.le.trans hit
    · rw [size, T.rk_cyl, hs.battery, mul_one]
  exact fun _ b => ruler_good (hg.fits b)

end OAI.NumberTheory.Langlands.Transverse
