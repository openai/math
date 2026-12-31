module

public import OAI.NumberTheory.Langlands.LatticeModifications.Replay.State
import OAI.NumberTheory.Langlands.Price.SplitCells
import OAI.NumberTheory.Langlands.Price.Mass

/-! # Planning regular edges and attachment budget -/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Replay

open CategoryTheory UpperHalfPlane Filter
open ArithmeticGeometry.Langlands.Slot Sweep

variable {R : Route} {i : ℕ} {C ε e h δ : ℝ}

abbrev Route.EdgeAt (R : Route) (i : ℕ) := Edge R.G (R.X (i+1)) (R.X i) i

variable {E : R.EdgeAt i}

/-- Attaching a cell stays within budgets. The work budget also
bounds masses of the new coefficient and of the cell. -/
structure Fits (R : Route) (i : ℕ) (E : R.EdgeAt i) (δ e h ε H : ℝ) : Prop where
  pos : 0 < δ
  cost : e + 10*δ ≤ ε
  work : 0 < H
  attach {k D} : OnTrack R.G (R.port (i+1)) (i+1) k e h D →
    ∃ A, ∃ q : A ⟶ (lens R.G _ i).obj D,
      (R.X (i+1)).Q.Icc (-k) (-k) A ∧
      (R.X (i+1)).Q.mass A ≤ H ∧ (R.Q i).mass (E.L.obj A) ≤ H ∧
      ∃ D', ∃ g : E.S.obj D ⟶ D',
        (R.X i).Act.tri (E.L.map q ≫ E.β.app D) g ∧
        OnTrack R.G (R.port i) i (k-1) ε H D'

/-- Choose sweep error, then choose aperture request after work
budget known. -/
lemma fits_planned (large : 16 ≤ C) (sm : Small ε)
    (law : LensLaw R.G (R.X (i+1))) :
    ∃ e, Small e ∧ ∀ h, 0 < h → ∃ δ, 0 < δ ∧
      ∀ E, Runs R i E C δ → ∃ H, Fits R i E δ e h ε H := by
  obtain ⟨ep,es⟩ := sm
  obtain ⟨e,pe,w⟩ : ∃ e, 0 < e ∧ 2*C*e ≤ ε :=
    ⟨ε / (2*C), div_pos ep (by linarith), (mul_div_cancel₀ _ (by linarith)).le⟩
  have : 11*e ≤ ε := (mul_le_mul_of_nonneg_right (by linarith) pe.le).trans w
  refine ⟨e, ⟨pe, by linarith⟩, ?_⟩
  intro h ph
  obtain ⟨δ,d,j⟩ : ∃ δ, 0 < δ ∧ δ*(h+1) ≤ e :=
    ⟨e/(h+1), by positivity, (div_mul_cancel₀ _ (by positivity)).le⟩
  have dh := mul_pos d ph
  refine ⟨δ,d,?_⟩
  intro E run
  obtain ⟨K,p,adv,m⟩ := run.cost
  obtain ⟨B,b,lensCost⟩ := law.mass i 0
  obtain ⟨H,z₁,z₂⟩ : ∃ H, K*(h+B*h) ≤ H ∧ B*h ≤ H :=
    ⟨_,le_max_left ..,le_max_right ..⟩
  refine ⟨H,d,by linarith,lt_of_lt_of_le (by positivity) z₂, ?_⟩
  intro k D t
  obtain ⟨A,q,a,r,v⟩ := Price.OrthoSplit.cell (fun _ _ _ => law.split) law.integral (-k)
    ((lens R.G _ i).obj D)
  rw [Int.cast_neg] at a r
  have y := v.trans ((lensCost D).trans (mul_le_mul_of_nonneg_left t.mass_le b.le))
  obtain ⟨D',g,u⟩ := (R.X i).Act.cone (E.L.map q ≫ E.β.app D)
  refine ⟨A,q,a,y.trans z₂,?_,D',g,u, (adv t q ⟨a,r⟩ u).mono ?_ ?_⟩
  · exact (m A).trans ((mul_le_mul_of_nonneg_left (y.trans (le_add_of_nonneg_left ph.le))
      p.le).trans z₁)
  · exact (mul_le_mul_of_nonneg_left (show e+δ*h ≤ 2*e by linarith)
      (by linarith : 0 ≤ C)).trans (by linarith)
  · exact (mul_le_mul_of_nonneg_left (by linarith only [y]) p.le).trans z₁

variable {s : Show R}

lemma Program.fits (p : Program s C) (lo : 0 < i) (hi : i < dawn R.G)
    (sm : Small ε) :
    ∃ e, Small e ∧ ∀ h, 0 < h → ∃ E δ H, Runs R i E C δ ∧ Fits R i E δ e h ε H ∧
      ∀ᶠ t in atTop, ∃ T : Tags E.S, Released s i T δ t := by
  obtain ⟨e,x,f⟩ := fits_planned p.large sm (p.law _ hi)
  refine ⟨e,x,fun h ph => ?_⟩
  obtain ⟨δ,d,g⟩ := f h ph
  obtain ⟨E,r,u⟩ := p.run i lo hi δ d
  obtain ⟨H,w⟩ := g E r
  exact ⟨_,_,_,r,w,u⟩

@[expose] def stock (R : Route) (i : ℕ) (E : R.EdgeAt i) (H : ℝ) : Set (R.X i).Act :=
  E.L.obj '' Coals _ H

lemma Runs.stocked (r : Runs R i E C δ) {n} (l : n ≤ i) (H : ℝ)
    (ep : 0 ≤ ε) : Shelf R i n ε (stock R i E H) where
  carry := r.carry H
  phase j k := by
    rintro _ ⟨A,⟨⟨a,b⟩,_⟩,rfl⟩
    have s := r.seed _ (k.trans l)
    exact ⟨fun _ p => s.ge a (by unfold wid at p; linarith),
      Cuts.low_mono _ (s.low b) (by unfold wid; linarith)⟩

lemma band_susp {D : TriCat.{0}} (P : Price D) {X Y} (s : D.susp X Y) (a b : ℝ) :
    P.Icc (a+1) (b+1) Y ↔ P.Icc a b X := by
  constructor
  · rintro ⟨x,y⟩
    exact ⟨fun _ e => (P.high_susp s).mp (x (by linarith)), (P.low_susp s).mp y⟩
  · rintro ⟨x,y⟩
    exact ⟨fun p e => P.high_shift s (x (show p-1<a by linarith)) (by linarith),
      (P.low_susp s).mpr y⟩

lemma Resid.next {k L X D} {u : X ⟶ D} {H : ℝ} (t : Resid R (i+1) k e h L u)
    (r : Runs R i E C δ) (fit : Fits R i E δ e h ε H)
    (pos : 0 < i) (ep : 0 ≤ ε)
    {A} (a : (R.X (i+1)).Q.Icc (-k) (-k) A) (m : (R.X (i+1)).Q.mass A ≤ H)
    {D'} {f : E.L.obj A ⟶ E.S.obj D} {g : E.S.obj D ⟶ D'}
    (att : (R.X i).Act.tri f g)
    (bud : OnTrack R.G (R.port i) i (k-1) ε H D') :
    Resid R i (k-1) ε H (stock R i E H) (E.S.map u ≫ g) := by
  obtain ⟨F,_,v,l,_⟩ := t.bound
  obtain ⟨B,s⟩ := (R.X (i+1)).Coef.exists_susp A
  obtain ⟨_,b⟩ := att.rot (s.map r.exactL)
  obtain ⟨_,_,cone⟩ := (R.X i).Act.cone (E.S.map u ≫ g)
  have ext := (r.exactS v).oct_ext b cone
  have a' := (band_susp _ s _ _).mpr a
  have l' := (r.glove.phase 0 (Nat.zero_le _)).low l
  have wl : wid e + δ ≤ wid ε := by unfold wid; linarith [fit.pos, fit.cost]
  refine ⟨bud, _,_,cone, ?_, ?_⟩
  · have j := (r.seed 0 (Nat.zero_le _)).low a'.2
    apply (R.Q i).low_ext ext
    · exact (R.Q i).low_mono l' (by push_cast; linarith)
    · exact (R.Q i).low_mono j (by unfold wid; push_cast; linarith)
  · intro h
    have : k = 1 := by omega
    subst k
    rw [Int.cast_one, neg_add_cancel] at a'
    have n := ((R.X (i+1)).Q.mass_susp s).le.trans m
    exact ⟨r.stocked pos H ep, _, ⟨_,⟨a', n⟩,rfl⟩, _, ext,
      (R.Q i).low_mono l' (by push_cast; linarith)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Replay
