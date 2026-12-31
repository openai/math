module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sconce.Hall.Oil

/-!
# Radius test

A station test on a particular family of physical windows.
Crown-independent; require lower-bound income when any constant price
is successfully covered on the room footprints. The energy here
uses the tray area and aperture slope.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sconce


open Wall Ordnance AG Filter _root_.Topology

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {f : Fleet R p} {u : Fixture f} {l : S.Scope p}

namespace Hall
variable {h : Hall u l}

structure Radial (h : Hall u l) where
  n : ℕ
  y : Fin n → h.shape.Coast
  r : h.tray

namespace Radial

variable (m : Radial h)

open Classical in
def roots := Finset.univ.image m.y

lemma mem_roots {z} : z ∈ m.roots ↔ ∃ i, m.y i = z := by
  simp [roots]

structure Clean : Prop where
  sep : Pairwise (fun i j => (m.y i).Apart (m.y j))
  tray : ∃ V, m.r.Spaced m.roots V

variable (w : h.shape.Depths) (C : ℝ)

def basin (i : Fin m.n) : Basin (l.setting Unit) h.shape where
  y := m.y i
  w := w
  cap := C
  U := m.r.labels (m.y i)

def reach : Set h.sky :=
  {s ∈ h.home | ∀ᶠ x in s.f, ∀ p, NearPair p x.2 →
    ∃ i, (m.basin w C i).Hit (Day.wires p) (Day.label p) C}

abbrev area := ∑ i, (m.r.foot i).area

def energy (t : ℝ) :=
  m.area * C * t^(h.shape.dim+1) / (h.shape.dim+1).factorial / w.jacobian

variable {m}

lemma Clean.inj (g : m.Clean) : Function.Injective m.y := by
  intro i j e
  by_contra ne
  exact g.sep ne 1 (((m.y i).mem_stab 1).mp (one_mem _)|>.trans e)

lemma Clean.apart (g : m.Clean) :
    (m.roots : Set h.shape.Coast).Pairwise Shape.Coast.Apart := by
  intro _ h1 _ h2 ne
  obtain ⟨i,rfl⟩ := m.mem_roots.mp h1
  obtain ⟨j,rfl⟩ := m.mem_roots.mp h2
  exact g.sep (ne ∘ congrArg _)

open FieldSetup in
lemma Clean.energy [HaveLocale] (g : m.Clean) (t : ℝ) :
    ∑ i, (m.basin w C i).energy (l.setting Unit).crownMass (l.roster Unit).wellVol t =
      m.energy w C t := by
  classical
  obtain ⟨_,s⟩ := g.tray
  have e : m.area =
      ∑ i, (m.basin w C i).mass (l.setting Unit).crownMass (l.roster Unit).wellVol := by
    rw [area,s.area_sum,roots,Finset.sum_image g.inj.injOn]
    rfl
  rw [Radial.energy,e]
  simp only [Finset.sum_mul,Finset.sum_div]
  rfl

end Radial

structure Speed (w : h.shape.Depths) : Prop where
  native : w.Native
  rat (i j) : ∃ q : ℚ, w i j = q
  slow : w ≤ .const 1

variable [Serre.Available.{0}]

def Radial.Gain (m : Radial h) (Q : Reserve) (w : h.shape.Depths) (t C : ℝ) : Prop :=
  ∀ a, (h.tone Q).Covers a (m.reach w C) (fun _ => C*t) →
    h.σ * m.energy w C t ≤ rk a

def Radius (h : Hall u l) : Prop :=
  ∀ Q, h.Flash Q → ∀ m : Radial h, m.Clean →
    ∃ w, Speed (h := h) w ∧
      ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ᶠ C in 𝓝[>] (0:ℝ), m.Gain Q w t C

end Hall
end OAI.NumberTheory.Langlands.LatticeModifications.Sconce
