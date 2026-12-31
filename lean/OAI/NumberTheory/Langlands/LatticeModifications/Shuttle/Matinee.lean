module

public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Pane
public import OAI.NumberTheory.Langlands.LatticeModifications.Shuttle.Toe

/-!
# Comparison in the probe using monotonicity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open _root_.CategoryTheory DG


open Probe DGCat

variable {ι : Type}

structure ShowTimes (s : Set (ι → ℚ)) where
  l : ι → ℚ
  c : ℕ → ι → ℚ
  lt (n i) : l i < c n i
  sub (n) : Set.Icc l (c n) ⊆ s
  mono : Monotone c
  θ : ℕ → ℝ
  anti : Antitone θ

variable {s : Set (ι → ℚ)}

namespace ShowTimes

variable (r : ShowTimes s) (d : ι → ℕ)

abbrev last (n) : SubLine d (Set.Icc r.l (r.c n)) :=
  SubLine.mk d _ ⟨fun i => (r.lt n i).le,le_rfl⟩

abbrev spot (n : ℕ) : SubLine d s :=
  SubLine.mk d _ (r.sub n (r.last d n).2)

end ShowTimes

namespace Film

open Pane

variable {A B V : DGCat.{0}} {J : Enh A B} {F : Enh V B} [Stable V]
variable {d : ι → ℕ}
variable {Y Z K : ℕ ⥤ (Probe.cat ℚ d A).Obj} {i : Z ⟶ Y} {k : K ⟶ Y}
variable (p : Film (F.post (SubLine.shape d s)).h (view d s J) i k)

structure Plays (r : ShowTimes s) (P : (ι → ℚ) → Cuts V.triCat) : Prop where
  mono {x y} : x ≤ y → ∀ {t X}, (P x).Low t X → (P y).Low t X
  early (n : ℕ) (x : SubLine d s) :
    Leg (P (r.c n)) (r.θ n) ((vert V x).h.map (p.u.app n))
  real (n : ℕ) (x : SubLine d s) :
    Leg (P x.level) (r.θ n) ((vert V x).h.map (p.v.app n))
  sunny (n : ℕ) : Sunny (r.c n) (p.bet n)

namespace Plays

variable {p} {r : ShowTimes s} {P : (ι → ℚ) → Cuts V.triCat}
variable (h : p.Plays r P)

include h

-- Speeds defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma focus (n : ℕ) :
    p.Focus (Glass.part F (SubLine.widenMap d (r.sub n))) n := by
  intro t le
  let a := SubLine.widenMap d (r.sub n)
  apply toes_lift (P := P (r.c n)) (p := r.θ n) (lin.nonpos _)
  · exact fun x => (h.early n (a.obj x)).high
  · intro (x : SubLine d _) W g tri
    have leg := (h.real t (a.obj x)).echo (Echo.route (pullVert a x V).symm _)
    exact (P _).low_mono (h.mono x.2.2 (leg.low tri)) (r.anti le)

-- Speeds defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma show_point {n : ℕ} {f : K.obj n ⟶ Z.obj n}
    (w : p.Seen (Glass.atPoint F (r.spot d n)) n f) :
    Echo (J.h.map ((Probe.eval ℚ d A (r.c n)).map f))
      ((vert B (r.spot d n)).h.map (p.stamp n)) :=
  (Echo.route (view_vert J (r.spot d n)).symm _).trans
    (w.echo ((h.sunny n).iso _ le_rfl)
      ((h.early n (r.spot d n)).unique (h.real n (r.spot d n))))

-- Speeds defeq through nested categories.
set_option backward.isDefEq.lazyProjDelta false in
lemma matinee (sun : SunLaw d s J) :
    ∃ f : K ⟶ Z, f ≫ i = k ∧ ∀ n,
      Echo (J.h.map ((Probe.eval ℚ d A (r.c n)).map (f.app n)))
        ((vert B (r.spot d n)).h.map (p.stamp n)) := by
  obtain ⟨f,e,w⟩ := p.compare (fun n => Glass.part F (SubLine.widenMap d (r.sub n)))
    (fun n => Glass.partZoom F _ (SubLine.widenMap_trans d
      (Set.Icc_subset_Icc le_rfl (r.mono (Nat.le_succ n))) _).symm)
    (fun n Z => sun _ _ (r.lt n) (r.sub n) _ Z _ _ (h.sunny n))
    h.focus
  exact ⟨f,e,fun n => h.show_point ((w n).zoom (Glass.pointZoom F (SubLine.widenMap d (r.sub n)) (r.last d n)))⟩

end Plays

end Film

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
