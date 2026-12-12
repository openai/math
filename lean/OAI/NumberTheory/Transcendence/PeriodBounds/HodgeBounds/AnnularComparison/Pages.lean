module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.RectCore
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.ThermalParameters
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.RegionOp


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison

open Equiv

variable {X Y : Type}

section Site
variable [Digit] {A I : Type} [Fintype I]

/-- Same as `Region.op` with constant type. -/
abbrev stamp (K : Region) (M : Matrix I I ℤ) :
    (I → Word K) →+ (I → Word K) := K.op M

/-- Cold version of the rank predicate (matrix supplied, bounds separate).

Vary the main digits, holding external and any extra main coordinates fixed.
Then the change in the external output is `-M` times the change in the main
input. -/
def CrossCold (K : Region) (m : X ≃ (I → Word K) × A)
    (e : Y ≃ (I → Word K)) (σ : Perm (X × Y)) (M : Matrix I I ℤ) : Prop :=
  ∀ x x' y, (m x).2 = (m x').2 →
    e (σ (x, y)).2 - e (σ (x', y)).2 = -(stamp K M ((m x).1 - (m x').1))

/-- Hot version of the rank predicate. -/
def CrossHot (K : Region) (m : X ≃ (I → Word K) × A)
    (e : Y ≃ (I → Word K)) (σ : Perm (X × Y)) (M : Matrix I I ℤ) : Prop :=
  ∀ x y y', (m (σ (x, y)).1).1 - (m (σ (x, y')).1).1 = -(stamp K M (e y - e y'))

/-- Exact shear form. -/
def IsShear (K : Region) (m : X ≃ (I → Word K) × A)
    (e : Y ≃ (I → Word K)) (σ : Perm (X × Y)) (M : Matrix I I ℤ) : Prop :=
  ∀ x y, (σ (x, y)).1 = x ∧ e (σ (x, y)).2 = e y - stamp K M (m x).1

variable [DecidableEq I]

/-- Full rank cross action; the determinant bound is on a chosen integral
lift of the cross block. -/
def Made (hot : Bool) (K : Region) (m : X ≃ (I → Word K) × A)
    (e : Y ≃ (I → Word K)) (σ : Perm (X × Y)) (N : ℕ) : Prop :=
  ∃ M : Matrix I I ℤ, M.det ≠ 0 ∧ M.det.natAbs ≤ N ∧
    cond hot (CrossHot K m e σ M) (CrossCold K m e σ M)

/-- Bounded full rank shear. -/
def Ready (K : Region) (m : X ≃ (I → Word K) × A)
    (e : Y ≃ (I → Word K)) (σ : Perm (X × Y)) (N : ℕ) : Prop :=
  ∃ M : Matrix I I ℤ, M.det ≠ 0 ∧ M.det.natAbs ≤ N ∧ (∀ i j, (M i j).natAbs ≤ N) ∧
    IsShear K m e σ M

variable {K : Region} {m : X ≃ (I → Word K) × A}
  {e : Y ≃ (I → Word K)} {σ : Perm (X × Y)} {N N' : ℕ}

lemma Ready.mono (h : Ready K m e σ N) (hle : N ≤ N') : Ready K m e σ N' := by
  obtain ⟨M, hn, hd, hM, hs⟩ := h
  exact ⟨M, hn, hd.trans hle, fun i j => (hM i j).trans hle, hs⟩

lemma Made.mono {hot} (h : Made hot K m e σ N) (hle : N ≤ N') : Made hot K m e σ N' := by
  obtain ⟨M, hn, hd, hc⟩ := h
  exact ⟨M, hn, hd.trans hle, hc⟩

omit [DecidableEq I] in
lemma IsShear.crossCold {M} (h : IsShear K m e σ M) : CrossCold K m e σ M := by
  intro x x' y _
  rw [(h x y).2, (h x' y).2, map_sub]
  abel

lemma Ready.made (h : Ready K m e σ N) : Made false K m e σ N := by
  obtain ⟨M, hn, hd, _, hs⟩ := h
  exact ⟨M, hn, hd, hs.crossCold⟩

end Site

section Pages
variable {ι : Type} (l : ι → ℕ) [Finite X] [Nonempty X] [Finite Y] [Nonempty Y]

/-- Apply on both main and external, site by site. -/
def pageBoth (σ : Perm (X × Y)) (i : ι) : Perm (rowReg l X i × rowReg l Y i) :=
  (rowZip l X Y i).trans ((rowMap l σ i).trans (rowZip l X Y i).symm)

lemma pageBoth_fst (σ : Perm (X × Y)) (i : ι)
    (z : rowReg l X i × rowReg l Y i) (j : Fin (l i)) :
    (pageBoth l σ i z).1 j = (σ (z.1 j, z.2 j)).1 :=
  rfl

lemma pageBoth_snd (σ : Perm (X × Y)) (i : ι)
    (z : rowReg l X i × rowReg l Y i) (j : Fin (l i)) :
    (pageBoth l σ i z).2 j = (σ (z.1 j, z.2 j)).2 :=
  rfl

lemma pageBoth_one (i : ι) : pageBoth l (1 : Perm (X × Y)) i = 1 :=
  rfl

lemma pageBoth_mul (σ τ : Perm (X × Y)) (i : ι) :
    pageBoth l (σ * τ) i = pageBoth l σ i * pageBoth l τ i :=
  rfl

lemma pageBoth_inv (σ : Perm (X × Y)) (i : ι) :
    pageBoth l σ⁻¹ i = (pageBoth l σ i)⁻¹ :=
  rfl

lemma pageBoth_prod (σ : Perm X) (τ : Perm Y) (i : ι) :
    pageBoth l (σ.prodCongr τ) i = (rowMap l σ i).prodCongr (rowMap l τ i) :=
  rfl

variable {S : Type}

/-- Arbitrary sector dependence; here `S` can itself include mode
registers. -/
def pagePanel (σ : S → Perm (X × Y)) (i : ι) :
    Perm (Rect.Ax (rowReg l X i) (rowReg l Y i) S) :=
  prodCongrLeft (fun s => pageBoth l (σ s) i)

lemma pagePanel_apply (σ : S → Perm (X × Y)) (i : ι)
    (z : Rect.Ax (rowReg l X i) (rowReg l Y i) S) :
    pagePanel l σ i z = (pageBoth l (σ z.2) i z.1, z.2) :=
  rfl

lemma pagePanel_const (σ : Perm (X × Y)) (i : ι) :
    pagePanel l (fun _ : S => σ) i = (pageBoth l σ i).prodCongr (.refl _) :=
  rfl

lemma pagePanel_one (i : ι) :
    pagePanel l (fun _ : S => (1 : Perm (X × Y))) i = 1 :=
  rfl

lemma pagePanel_mul (σ τ : S → Perm (X × Y)) (i : ι) :
    pagePanel l (fun s => σ s * τ s) i = pagePanel l σ i * pagePanel l τ i :=
  rfl

lemma pagePanel_inv (σ : S → Perm (X × Y)) (i : ι) :
    pagePanel l (fun s => (σ s)⁻¹) i = (pagePanel l σ i)⁻¹ :=
  rfl

lemma pagePanel_turn (p : Perm X) (i : ι) :
    pagePanel l (fun _ : S => p.prodCongr (.refl Y)) i =
    Rect.turn (rowMap l p i) :=
  rfl

variable (d : Type)

/-- Paired sectors (and modes). -/
abbrev pageSector (σ : Bool → Perm (X × Y)) (i : ι) :=
  sector d (fun b => pageBoth l (σ b) i)

lemma pageSector_eq_panel (σ : Bool → Perm (X × Y)) (i : ι) :
    pageSector l d σ i = pagePanel l (fun s => σ s.1) i :=
  rfl

end Pages

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison
