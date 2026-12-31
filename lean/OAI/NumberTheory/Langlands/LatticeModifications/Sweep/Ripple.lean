module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.ScoreBase
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Drizzle
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Spire.SpirePanel

/-!
# Graphs with aperture law
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

open Filter Topology Peak

/-- A complex reading as a function (or relation) of aperture
and static width. -/
def Ripple := ℚ → ℚ → ℂ → Prop

namespace Ripple

def Fits (f : Ripple) (p : Bivar) : Prop :=
  ∀ ⦃a b v⦄, f a b v → v = ev p a b

variable {M G : Type*}

def Pools (f : M → Ripple) (m : M) (c : ℚ) (r : Rain M G) : Prop :=
  ∀ᶠ a in 𝓝[>] (0:ℚ), ∃ u : r.part → ℂ,
    f m a (c*a) (r.read u) ∧ ∀ i, f (r.mask i) a (c*a) (u i)

def Wet (f : Ripple) (c : ℚ) (q : ℂ → Prop) : Prop :=
  ∀ᶠ a in 𝓝[>] (0:ℚ), ∃ v, f a (c*a) v ∧ q v

def Flow (f : Ripple) (d : ℕ) (x : ℂ) : Prop :=
  ∃ p : Bivar, p.totalDegree ≤ d ∧ f.Fits p ∧ ev p 0 0 = x

variable {f : Ripple} {d : ℕ} {x : ℂ} {p : Bivar}

lemma Fits.flow (h : f.Fits p) (d : ℕ) (le : p.totalDegree ≤ d) :
    f.Flow d (ev p 0 0) :=
  ⟨p,le,h,rfl⟩


lemma Flow.spire (h : f.Flow d x) (c : ℚ) (π : ℂ →ₗ[ℝ] ℝ) :
    Spire d (π x) (fun a y => ∃ v, f a (c*a) v ∧ π v = y) := by
  obtain ⟨P,L,F,rfl⟩ := h
  refine (Spire.panel P L (c:ℝ) π).restrict ?_
  rintro a _ ⟨v,h,rfl⟩
  rw [F h]
  push_cast
  rfl

lemma fit_eventually (hp : f.Fits p) (c : ℚ)
    {q} (w : f.Wet c q) :
    ∀ᶠ a : ℚ in 𝓝[>] 0, q (ev p a ((c:ℂ) * a)) := by
  filter_upwards [w] with a ⟨v,hv,h⟩
  rw [hp hv] at h
  simpa using h

lemma pools_origin {g : M → Ripple} {m} {c} {r : Rain M G}
    {q : r.part → Bivar} (pool : Pools g m c r)
    (hp : (g m).Fits p) (hq : ∀ i, (g (r.mask i)).Fits (q i)) :
    ev p 0 0 = r.read (fun i => ev (q i) 0 0) := by
  have T := r.lim_read (fun i => panel_zero (q i) (c:ℂ))
  apply tendsto_nhds_unique (panel_zero p (c:ℂ))
  apply T.congr'
  filter_upwards [pool] with a ⟨u,h,t⟩
  have e : u = fun i => ev (q i) a ((c:ℂ) * a) := by
    funext i
    simpa using hq i (t i)
  simpa [e] using hp h

end Ripple
end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
