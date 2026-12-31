module

public import OAI.NumberTheory.Langlands.FundamentalCurve.OrdersCurve
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Board

/-! # Visibility after deletion -/

@[expose] public section

noncomputable section

open CategoryTheory PrimeSpectrum OAI.NumberTheory.Langlands.FundamentalCurve.Sites

variable {k : Type} [Field k]

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

namespace Orders

variable {D : Display k} {P : Type}
variable (L : Orders D P)
variable {ι κ R T : Type} [Ring R] [Ring T] [Algebra k R] [Algebra k T]

/-- A support can be deleted while evaluating at this pose. -/
def Visible (X : D.Test) (ρ : X.base.unop →ₐ[k] R) (s : L.S) : Prop :=
  ∃ b, basicOpen b ≤ (L.patch s).on X ∧ IsUnit (ρ b)

/-- A denominator zero on the unsafe poses. -/
def VisCut (X : D.Test) (φ : ι → X.base.unop →ₐ[k] R) : Prop :=
  ∀ s, ∃ (a : X.base.unop) (t : L.S), (L.patch t).on X ≤ basicOpen a ∧
    ∀ i, L.Visible X (φ i) s ∨ φ i a = 0

variable {L} {X Y : D.Test}

theorem Visible.pull {ρ : Y.base.unop →ₐ[k] R} {ρ' : X.base.unop →ₐ[k] T} {s}
    (h : L.Visible Y ρ s) (f : X ⟶ Y) (σ : R →ₐ[k] T)
    (he : ∀ b, ρ' (coeff (baseMap f) b) = σ (ρ b)) : L.Visible X ρ' s := by
  obtain ⟨b, hb, hu⟩ := h
  refine ⟨coeff (baseMap f) b, ?_, (he b).symm ▸ hu.map σ⟩
  rw [← preimage_basicOpen, ← (L.patch s).map f]
  exact fun _ hx => hb hx

theorem VisCut.pull {φ : ι → Y.base.unop →ₐ[k] R} {ψ : κ → X.base.unop →ₐ[k] T}
    (h : L.VisCut Y φ) (f : X ⟶ Y)
    (he : ∀ j, ∃ i, ∃ σ : R →ₐ[k] T, ∀ b, ψ j (coeff (baseMap f) b) = σ (φ i b)) :
    L.VisCut X ψ := by
  intro s
  obtain ⟨a, t, ha, hw⟩ := h s
  refine ⟨coeff (baseMap f) a, t, ?_, fun j => ?_⟩
  · rw [← preimage_basicOpen, ← (L.patch t).map f]
    exact fun _ hx => ha hx
  obtain ⟨i, σ, hs⟩ := he j
  rcases hw i with hv | h0
  · exact .inl (hv.pull f σ hs)
  · right; rw [hs, h0, map_zero]

theorem visCut_of_visible {φ : ι → X.base.unop →ₐ[k] R}
    (h : ∀ i s, L.Visible X (φ i) s) :
    L.VisCut X φ :=
  fun s => ⟨1, s, by simp, fun i => .inl (h i s)⟩

theorem Visible.unit {ρ : X.base.unop →ₐ[k] R} {s} (h : L.Visible X ρ s)
    {a : X.base.unop} (ha : (L.patch s).on X ≤ basicOpen a) : IsUnit (ρ a) := by
  obtain ⟨b, hb, hu⟩ := h
  obtain ⟨n, hn⟩ := (basicOpen_le_basicOpen_iff _ _).mp (hb.trans ha)
  obtain ⟨c, hc⟩ := Ideal.mem_span_singleton.mp hn
  exact (((Commute.all a c).map ρ).isUnit_mul_iff.mp (by
    rw [← map_mul, ← hc, map_pow]
    exact hu.pow _)).1

theorem VisCut.denom {φ : ι → X.base.unop →ₐ[k] R} (h : L.VisCut X φ)
    {s} {a : X.base.unop} (ha : (L.patch s).on X ≤ basicOpen a) :
    ∃ (b : X.base.unop) (t : L.S), (L.patch t).on X ≤ basicOpen b ∧
      ∀ i, IsUnit (φ i a) ∨ φ i b = 0 := by
  obtain ⟨b, t, ht, hw⟩ := h s
  exact ⟨b, t, ht, fun i => (hw i).imp_left fun hv => hv.unit ha⟩

end Orders

/-- The relative poses avoid the deletion support. -/
def Permission.Safe {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [Group Z]
    {P : Permission Z} (s : P.Support Y) (p : P.ctx.Pose) : Prop :=
  ∀ q : PairIdx P.n, p q.i / p q.j ∉ (s (.graph q)).val

end OAI.NumberTheory.Langlands.HeckeLFunctions

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Game

open HeckeLFunctions

variable {G : Ground} (g : Game G k) {A : Arena G} (s : Scores A g.R)

/-- Visibility rules on X. -/
structure Sees : Prop where
  xVisible (p t) : (g.xOrders s).Visible (g.origin _) (g.read p) t

/-- Visibility rules on the curve. -/
structure SeesCurve : Prop extends g.Sees s where
  yVisible (res sep p t) :
    (g.yOrders res s sep).Visible (g.board res sep _) (g.read p) t
  powerVisible (res sep P) {p t} : Permission.Safe t p →
    (g.powerOrders res s sep P).Visible (g.board res sep _) (g.read p) t
  powerSafe (res sep P) {p t} :
    (g.powerOrders res s sep P).Visible (g.board res sep _) (g.read p) t →
      Permission.Safe t p
  powerVisCut (res sep P) :
    (g.powerOrders res s sep P).VisCut (g.board res sep _) g.read

end OAI.NumberTheory.Langlands.FundamentalCurve.Game
