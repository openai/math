module

public import OAI.NumberTheory.Langlands.Probe.StepLadder
import OAI.NumberTheory.Langlands.PriceCuts

/-!
# Gluing ascents and limiting orthogonality
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Probe

open CategoryTheory Limits TriCat Splinter

variable {C : TriCat.{0}} {T : Tower C}

namespace Tower

def project (T : Tower C) (i : ℕ) {X : C} (s : Splinter X) :
    Splinter (T.atObj i X) where
  A := T.atObj i s.A
  B := T.atObj i s.B
  i := (T.r i).map s.i
  q := (T.r i).map s.q
  tri := T.r_exact i s.tri

end Tower

namespace Splinter.Ascent

lemma transport {X : C} {P : Price C} {s : ℕ → Splinter X} {u v : Splinter X}
    {a b : ℝ} (h : Ascent P a b s v) (e : u.A ≅ v.A) (he : e.hom ≫ v.i = u.i) :
    Ascent P a b s u := by
  have tv := v.tri
  have tv' : C.tri u.i v.q :=
    tv.of_iso e.symm (.refl _) (.refl _) (by simp [← he]) (by simp)
  obtain ⟨d, _⟩ := tv'.cone_iso u.tri
  have le : v ≤ u := ⟨e.inv, by simp [← he]⟩
  exact ⟨h.seq, ⟨P.high_iso h.band.1 e.symm, P.low_iso h.band.2 d⟩,
    fun n => (h.le n).trans le, by rw [P.Z_iso e]; exact h.lim⟩

end Splinter.Ascent

namespace Steps

variable (s : Steps T)

/-- Splinter projecting to peaks. -/
def Cut (p : ℝ) {X : C} (w : Splinter X) : Prop :=
  ∀ i, s.Peak p X i (T.project i w)

lemma glue (a : AscentAPI) (m : T.Milnor) (p : ℝ) (X : C) :
    ∃ w : Splinter X, s.Cut p w := by
  choose v hv using fun i => s.peak p X i a
  choose e he using fun i => s.compat p X i (hv i) (hv (i+1))
  obtain ⟨A, d, hd⟩ := m.glue (fun i => (v i).A) e
  obtain ⟨f, hf⟩ := m.lift (fun i => (d i).hom ≫ (v i).i) fun i => by
    rw [Functor.map_comp, Category.assoc, ← he,
      ← Category.assoc, hd, Category.assoc]
  obtain ⟨B, q, tq⟩ := C.cone f
  exact ⟨⟨A, B, f, q, tq⟩, fun i => (hv i).transport (d i) (hf i).symm⟩

def Low (p : ℝ) (Y : C) : Prop :=
  ∀ i, (s.P i).Low (p + s.ε i) (T.atObj i Y)

/-- Candidate high condition: left orthogonal to the proposed lows. -/
def High (p : ℝ) (A : C) : Prop :=
  ∀ ⦃Y⦄, s.Low p Y → ∀ f : A ⟶ Y, f = 0

namespace Cut

variable {s} {p : ℝ} {X : C} {w : Splinter X}

lemma phase (h : s.Cut p w) (i : ℕ) :
    (s.P i).High (p - s.ε i) (T.atObj i w.A) := (h i).band.1

lemma low (h : s.Cut p w) : s.Low p w.B := fun i => (h i).band.2

private lemma killed (h : s.Cut p w) {Y : C} (hy : s.Low p Y) (f : w.A ⟶ Y)
    (i n : ℕ) :
    ∃ g : (s.rung p X i n).A ⟶ T.atObj i w.A,
      g ≫ (T.r i).map w.i = (s.rung p X i n).i ∧ g ≫ (T.r i).map f = 0 := by
  induction n generalizing i with
  | zero =>
    obtain ⟨g, hg⟩ := (h i).le 0
    exact ⟨g, hg, (s.P i).orth (s.rung0_band p X i).1 (hy i) _⟩
  | succ n ih =>
    obtain ⟨g, hg, hz⟩ := ih (i+1)
    rw [rung_succ]
    change ∃ g : (T.f i).obj (s.rung p X (i+1) n).A ⟶ T.atObj i w.A,
      g ≫ (T.r i).map w.i = (T.f i).map (s.rung p X (i+1) n).i ≫ (T.conn i X).hom ∧
      g ≫ (T.r i).map f = 0
    refine ⟨(T.f i).map g ≫ (T.conn i w.A).hom, ?_, ?_⟩
    · rw [Category.assoc, ← T.natural, ← Category.assoc, ← Functor.map_comp, hg]
    · rw [Category.assoc, ← T.natural, ← Category.assoc, ← Functor.map_comp, hz,
        (T.f_exact i).map_zero, zero_comp]

lemma high (h : s.Cut p w) (m : T.Milnor) : s.High p w.A := by
  intro Y hy f
  refine m.detect ?_ f ?_
  · intro i W hw
    exact (s.P i).orth ((s.P i).high_shift hw (h.phase i)
      (by linarith [s.small i])) (hy i)
  · intro i
    exact (h i).vanish (by linarith [s.pos i]) (by linarith [s.small i])
      _ (hy i) (h.killed hy f i)

end Cut
end Steps
end OAI.NumberTheory.Langlands.Probe
