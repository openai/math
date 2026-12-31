module

public import OAI.NumberTheory.Langlands.Probe.SubLine.Patch
public import OAI.NumberTheory.Langlands.Probe.Dyadic.Criterion
public import OAI.NumberTheory.Langlands.Price.PhaseDef
public import OAI.NumberTheory.Langlands.Probe.Pencil.Generation
import OAI.NumberTheory.Langlands.Price.Comparison
import OAI.NumberTheory.Langlands.Price.Sends.Supports
import OAI.NumberTheory.Langlands.PhaseLaw.PhaseLimit

/-!
# Weak phase convergence through dyadic mesh restriction

An extra check on identification. Our finite price isn't
the MS finite price; it's constructed by Euler polynomial.
Here we give the refinement comparison and phase measure statement
of MS `windows:mesh` with that method change.

Then `Lucent` recognition of prices via actual dyadic probe display.
-/

@[expose] public section

noncomputable section


namespace OAI.NumberTheory.Langlands.Probe

open Filter Topology _root_.CategoryTheory MeasureTheory
open scoped Real

section

variable {C D : TriCat.{0}} {P : Price C} {Q : Price D} {F : C ⥤ D} {δ : ℝ}

lemma MeshMatch.upper_r (m : MeshMatch P Q F δ) (pos : 0 ≤ δ) (p X) :
    Q.r p (F.obj X) ≤ P.r p X + π * (2*δ) * (2 * P.mass X) := by
  let Good X := Q.r p (F.obj X) ≤ P.r p X + π * (2*δ) * (2 * P.mass X)
  have edge {X} {q : ℝ} (dist : |p-q| = 2*δ) (tiny : Q.r q (F.obj X) = 0) : Good X := by
    have u := le_trans (le_abs_self _) (Q.abs_r_sub_le p q (F.obj X))
    rw [tiny, sub_zero,dist] at u
    exact (u.trans (mul_le_mul_of_nonneg_left (m.cost X) (by positivity))).trans
      (le_add_of_nonneg_left (P.r_nonneg ..))
  have split {a Y X Z} (t : P.IsCut a Y X Z) (g : Good Y) (h : Good Z) : Good X := by
    obtain ⟨_,_,e⟩ := t.ext
    refine (Q.r_triangle p ⟨_,_,m.exact e⟩).trans ((add_le_add g h).trans_eq ?_)
    rw [P.r_split p t,P.mass_split t]
    ring
  have center {X} (a : P.Ge (p+δ) X) (b : P.Low (p+1-δ) X) : Good X := by
    unfold Good
    rw [Q.r_of_icc ⟨by simpa using m.sends.ge a, by simpa using m.sends.low b⟩,
      P.r_of_icc ⟨Thread.ge_mono P a (by linarith), P.low_mono b (by linarith)⟩, m.charge]
    have := P.mass_nonneg X
    exact le_add_of_nonneg_right (by positivity)
  have t := P.cut (p+δ) X
  have u := P.cut (p+1-δ) (P.upper (p+δ) X)
  refine split t (split u ?_ (center (u.ge_of_ge (P.high_ge t.high)).2 u.low))
    (edge ?_ (Q.r_low (m.sends.low t.low)))
  · refine edge (q := p-2*δ) ?_ (Q.r_ge ?_)
    · rw [sub_sub_cancel, abs_of_nonneg (by positivity)]
    · exact Thread.ge_mono Q (m.sends.ge (P.high_ge u.high)) (by linarith)
  · rw [abs_of_nonpos (by linarith)]; ring

/-- Reflection and mass bounds accompanying `Link` (which already
includes the forward phase estimates). -/
lemma Link.bounds (l : Link P Q F δ) (pos : 0 ≤ δ) (small : δ ≤ 1/4) (X) :
    (∀ p, Q.Ge p (F.obj X) → P.Ge p X) ∧ (∀ p, Q.Low p (F.obj X) → P.Low p X) ∧
    P.mass X ≤ Q.mass (F.obj X) ∧ Real.cos (π*δ) * Q.mass (F.obj X) ≤ P.mass X := by
  have m := l.matching pos (le_min le_rfl small)
  have b : δ ≤ 1 := by linarith
  refine ⟨fun _ => m.of_ge b,fun _ => m.of_low b,m.sends.mass_le b m.exact m.charge _,?_⟩
  simpa using m.sends.mass_upper m.exact pos (by linarith) (K := 1)
    (fun Y => by rw [m.charge,one_mul]; exact P.norm_Z_le_mass Y) X

lemma Link.limit {Q : ℕ → Price D} {F : ℕ → C ⥤ D} {δ : ℕ → ℝ}
    (l : ∀ n, Link P (Q n) (F n) (δ n)) (pos : ∀ n, 0 ≤ δ n)
    (small : Tendsto δ atTop (𝓝 0)) (X : C) :
    Tendsto (fun n => (Q n).phase ((F n).obj X)) atTop (𝓝 (P.phase X)) := by
  obtain ⟨a,b,_,h,w⟩ := P.bounded_lt X
  have e : ∀ᶠ n in atTop, δ n ≤ 1/4 := small.eventually (ge_mem_nhds (by norm_num))
  have u : ∀ᶠ n in atTop, δ n ≤ 1 := e.mono fun _ h => by linarith
  refine PhaseLaw.tendsto (a := a-1) (b := b+1) (P.phaseLaw X)
    (Eventually.of_forall fun n => (Q n).phaseLaw _) ?_ (fun p => ?_)
  · filter_upwards [u] with n d
    have s := (l n).strict.sends.mono d
    exact (Q n).ae_Icc ⟨s.ge (P.high_ge h), s.low w⟩
  · have t : Tendsto (fun n => P.r p X + π * (2*δ n) * (2 * P.mass X)) atTop (𝓝 (P.r p X)) := by
      simpa using (((small.const_mul 2).const_mul π).mul_const (2 * P.mass X)).const_add (P.r p X)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds t ?_ ?_
    · exact u.mono fun n d => (l n).strict.sends.r_le d (l n).exact (l n).charge p X
    · exact e.mono fun n d =>
        ((l n).matching (pos n) (le_min le_rfl d)).upper_r (pos n) p X

end

namespace Dyadic

open DG

set_option backward.isDefEq.lazyProjDelta false

section

variable {C D : TriCat.{0}}

structure Comparison (P : Price C) (Q : Price D) (F : C ⥤ D) (δ : ℝ) : Prop where
  pos : 0 ≤ δ
  charge (X) : Q.Z (F.obj X) = P.Z X
  sends : P.Sends Q F δ
  sharp : δ ≤ 1/4 → ∀ X,
    (∀ p, Q.Ge p (F.obj X) → P.Ge p X) ∧ (∀ p, Q.Low p (F.obj X) → P.Low p X) ∧
    P.mass X ≤ Q.mass (F.obj X) ∧ Real.cos (π*δ) * Q.mass (F.obj X) ≤ P.mass X

lemma comparison {P : Price C} {Q : Price D} {F : C ⥤ D} {δ : ℝ}
    (l : Link P Q F δ) (pos : 0 ≤ δ) : Comparison P Q F δ :=
  ⟨pos,l.charge,l.strict.sends,l.bounds pos⟩

end

variable {ι : Type} [Fintype ι] {d : ι → ℕ}
    {A : DGCat.{0}} [Stable A]

/-- Refinement package, finite price understood as our Euler-charge one.
`loss` is a sum of (1/(normalized imaginary height of z in mesh units))
times constants depending only on `d`. -/
structure Refinement (P : Price A.triCat)
    (V : (ι → ℂ) → Price (cat 𝔻 d A).triCat)
    (W : (ι → ℂ) → Price (cat ℤ d A).triCat) : Prop where
  preview : Preview (.id _) P V
  forecast : ∃ r, Forecast d (tests ℤ d A) P W r
  infinite {z} (hz : z ∈ upper) (n) :
    Comparison (V z) (W ((zoom ι n).param z)) (mesh d n A).h (loss d z n)
  finite {z} (hz : z ∈ upper) {m n} (le : m ≤ n) :
    Comparison (W ((zoom ι n).param z)) (W ((zoom ι m).param z))
      ((sub ι le).res d A).h (loss d z m)
  limit {z} (hz : z ∈ upper) (X) :
    Tendsto (fun n => (W ((zoom ι n).param z)).phase ((mesh d n A).obj X))
      atTop (𝓝 ((V z).phase X))

theorem refinement [Price.RelationAPI] [Price.Brody] [Price.DiagPeakAPI] [ForecastAPI]
    (t : TowerAPI) (d : ι → ℕ) {P : Price A.triCat} (pc : P.Complete) :
    ∃ V W, Refinement (d := d) P V W := by
  obtain ⟨V,h⟩ := existence (d := d) t pc
  have w := meshForecast d ⟨P,pc⟩
  have pos {z} (hz : z ∈ upper) (n) : 0 ≤ loss d z n := slippage_nonneg d (Zoom.param_mem _ hz)
  refine ⟨_,_,h,⟨_,w⟩,?_,?_,?_⟩
  · exact fun hz n => comparison (h.link w hz n) (pos hz n)
  · intro z hz m n le
    exact comparison (w.link (sub ι le) hz) (pos hz m)
  · intro z hz X
    exact Link.limit (h.link w hz) (pos hz) (tends d hz) X

end Dyadic
end OAI.NumberTheory.Langlands.Probe

/-!
### Recognition at rational pencils
-/

namespace OAI.NumberTheory.Langlands.Probe.Dyadic

open _root_.CategoryTheory DG

set_option backward.isDefEq.lazyProjDelta false

variable {ι : Type} {d : ι → ℕ} {T : DGCat.{0}}

/-- View any rational pencil as giving a dyadic one. -/
abbrev slice (α : Pencil d T) : Diag (shape 𝔻 d) T := ((inc ι).res d T).obj α

abbrev beam (α : Pencil d T) (x : ι → 𝔻) : T.Obj := (slice α).ob (corner d x)

/-- Dyadic pencil restriction. -/
abbrev restrict (α : Pencil d T) (A : DGCat.{0}) :
    Strict (T ⇉ A) (cat 𝔻 d A) :=
  (slice α).pre A

lemma beam_eq (α : Pencil d T) (x) :
    beam α x = α.beam ((inc ι).level x) :=
  congrArg (fun G => Functor.obj G α) ((inc ι).eval_res d T x)

lemma line_eq (α : Pencil d T) (A : DGCat.{0}) [Stable A] (x X) :
    (line (restrict α A) x).obj X = (α.eyes A ((inc ι).level x)).obj X :=
  congrArg (fun a => (show Enh T A from X).ob a) (beam_eq α x)

variable [Fintype ι] [Stable T] {A : DGCat.{0}} [Stable A]

/-- Recognition of a price family. Intended for a pencil with positive
Ext vanishing on interior increments as in P5 (not required in this prop). -/
structure Lucent (α : Pencil d T) (P : Price A.triCat)
    (V : (ι → ℂ) → Price (T ⇉ A).triCat) : Prop where
  generates (S : T.Obj → Prop) : T.triCat.Thick S → (∀ x, S (beam α x)) → ∀ X, S X
  /-- preview = complete continuous family, Euler charge,
  phase bounds on evaluations, mass boundedness there -/
  preview : Preview (restrict α A) P V
  unique (U) : Preview (restrict α A) P U → Set.EqOn V U upper
  probe : ∃ B W, Refinement (d := d) P B W
  /-- Display via restriction, with the uniquely characterized price
  on the dyadic probe. -/
  display (B) (h : Preview (.id (cat 𝔻 d A)) P B) (z) (hz : z ∈ upper) :
    (V z).Display (B z) (restrict α A).h ∧
      (∀ B', Preview (.id _) P B' → B z = B' z)

variable {α : Pencil d T} {P : Price A.triCat} {V : (ι → ℂ) → Price (T ⇉ A).triCat}

private lemma preview_of_view {C : DGCat.{0}} [Stable C]
    {eyes : (ι → ℚ) → C.triCat ⥤ A.triCat} {V : (ι → ℂ) → Price C.triCat}
    {F : Strict C (cat 𝔻 d A)} (h : View d eyes P V)
    (line_eq : ∀ x X, (line F x).obj X = (eyes ((inc ι).level x)).obj X) :
    Preview F P V where
  complete := h.complete
  continuousOn := h.continuousOn
  charge X := by
    obtain ⟨p,b,f,g⟩ := h.charge X
    refine ⟨p,b,fun x => ?_,g⟩
    dsimp only
    rw [line_eq, emb_level]
    exact f _
  ge hz x := by rw [line_eq]; exact h.eval_ge hz _
  low hz x := by rw [line_eq]; exact h.eval_low hz _
  bounded hz x := by simp only [line_eq]; exact h.eval_mass hz _

omit [Stable T] in
lemma preview (h : View d (α.eyes A) P V) : Preview (restrict α A) P V :=
  preview_of_view h (line_eq α A)

/-- The rational prices meet the dyadic probe criterion by restriction.
Thus e.g. display to any dyadic probe prices, by `Radiance.display`. -/
lemma preview_res {V} (h : View d (tests ℚ d A) P V) :
    Preview ((inc ι).res d A) P V :=
  preview_of_view h (fun x X => by rw [line,tests,Affine.eval_res])

theorem lucent [Price.RelationAPI] [Price.Brody] [Price.DiagPeakAPI] [ForecastAPI]
    (t : TowerAPI) (g : α.Generates) (pc : P.Complete) (h : View d (α.eyes A) P V) :
    Lucent α P V where
  generates _ s b := g.integers s (fun y => by
    have k := b ((grid ι 0).level y)
    rw [beam_eq, grid_level,zoom_zero,Zoom.index,Zoom.refl_level] at k
    exact k)
  preview := preview h
  unique _ k := fun _ => (preview h).unique k pc
  probe := refinement t d pc
  display _ k _ hz :=
    ⟨(preview h).display k pc hz _ rfl,fun _ k' => k.unique k' pc hz⟩

end OAI.NumberTheory.Langlands.Probe.Dyadic

namespace OAI.NumberTheory.Langlands.Probe.Dyadic

open _root_.CategoryTheory DG

variable {ι : Type} [Fintype ι]

/-- Generic price recognition checkpoint along with probe presentation. -/
structure Radiance (d : ι → ℕ) : Prop where
  squaring : Squaring d
  box (x : ι → ℤ) (T : DGCat.{0}) [Stable T] :
    (SubLine.restrict d (box d x) T).h.IsEquivalence
  refinement {A : DGCat.{0}} [Stable A] {P : Price A.triCat} (pc : P.Complete) :
    ∃ V W, Refinement (d := d) P V W
  unique {C A : DGCat.{0}} [Stable C] [Stable A] {F : Strict C (cat 𝔻 d A)}
    {P} {V U} : Preview F P V → Preview F P U → P.Complete → Set.EqOn V U upper
  display {C A : DGCat.{0}} [Stable C] [Stable A] {F : Strict C (cat 𝔻 d A)}
    {P} {V U} :
    Preview F P V → Preview (.id (cat 𝔻 d A)) P U → P.Complete →
      ∀ z ∈ upper, (V z).Display (U z) F.h
  lucent {T A : DGCat.{0}} [Stable T] [Stable A] {α : Pencil d T} {P : Price A.triCat} {V} :
    α.Generates → P.Complete → View d (α.eyes A) P V → Lucent α P V

lemma Radiance.preview {d : ι → ℕ} (r : Radiance d) {A : DGCat.{0}} [Stable A]
    {P : Price A.triCat} (pc : P.Complete) : ∃ V, Preview (.id (cat 𝔻 d A)) P V :=
  let ⟨_,_,h⟩ := r.refinement pc
  ⟨_,h.preview⟩

end OAI.NumberTheory.Langlands.Probe.Dyadic
