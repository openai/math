module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Axis
public import OAI.NumberTheory.Langlands.LatticeModifications.Staff
public import OAI.NumberTheory.Langlands.LatticeModifications.Plinth.Germs

/-!
# Single-slot price advice

At any finite test ceiling H the box gauge sees heights via lower bounds
on a family of nonnegative prices, up to arbitrarily small errors.
These prices also have exact arc comparisons; they needn't agree when
changing H.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Chisel
open FieldSetup FieldSetup.Scope.Quake Filter _root_.Topology
set_option autoImplicit false

universe u

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {q : l.Quake} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {v : I → Venue l y} {k : ℕ} {X : Plinth v k}

/-- Good geometry at the toll. -/
structure Sound (q : l.Quake) (c : ℝ) : Prop where
  axis : q.Axis
  toll : q.Toll c

abbrev lot (q : l.Quake) (r : S.Reading) (c : ℝ) := q.pit r (p * c)

/-- A nonnegative price with star comparisons. -/
structure Priced (r : S.Reading) (c : ℝ) (f : q.Pair → ℝ) : Prop where
  nonneg (x) : 0 ≤ f x
  compare (W : (lot q r c).Window (Grain p)) : Chart W 0 →
    W.lo ∈ (lot q r c).D → W.Compared f

/-- Prices may have a second, slower convergence parameter. -/
noncomputable def drizzle : UFrame ℝ := ⟨Ultrafilter.of (𝓝[>] 0)⟩

lemma drizzle_le : drizzle.f ≤ 𝓝[>] 0 := Ultrafilter.of_le _

abbrev mist (U : UFrame I) := drizzle.prod U

lemma mist_snd : Tendsto Prod.snd (mist U).f U.f := (drizzle.prodSnd U).tendsto

def dye (x : q.Pair) (a : MGL.AutoSpace S.n F) : q.Pair := {x with label := a}

structure Permit (U : UFrame I) (X : Plinth v k) (β : I → ℝ) (R : X.Regions) : Prop where
  subset : ∃ z ∈ X.cone, ∀ᶠ i in U.f, R i ⊆ X.tower β z i
  dye (i) {x} : x ∈ R i → ∀ a, dye x a ∈ R i

abbrev Prices (v : I → Venue l y) (k : ℕ) :=
  ∀ t : ℝ × I, ((v t.2).quake k).Pair → ℝ

/-- Lower bound at a region. -/
def Bid (U : UFrame I) (f : Prices v k) (R : ∀ i, Set ((v i).quake k).Pair)
    (h : ℝ) : Prop :=
  ∀ b < h, ∀ᶠ t in (mist U).f, ∀ x ∈ R (Prod.snd t), b ≤ f t x

structure Oracle (U : UFrame I) (X : Plinth v k) (β : I → ℝ) (c : ℝ)
    (D : X.Regions → ℝ → Prop) (f : Prices v k) (H : ℝ) : Prop where
  priced : ∀ᶠ t in (mist U).f, Priced X.reading c (f t)
  truth {R} : Permit U X β R → ∀ {h}, h ≤ H → (D R h ↔ Bid U f R h)

def Advised (U : UFrame I) (X : Plinth v k) (β : I → ℝ) (c : ℝ)
    (D : X.Regions → ℝ → Prop) : Prop :=
  ∀ H, ∃ f, Oracle U X β c D f H

variable {β : I → ℝ} {z : S.clock.Osc → ℝ}

lemma permit_tower (hz : z ∈ X.cone) :
    Permit U X β (X.tower β z) where
  subset := ⟨z,hz,Eventually.of_forall fun _ => Set.Subset.rfl⟩
  dye := by
    rintro i x ⟨r,hr,hx⟩ a
    exact ⟨r,hr,hx⟩

lemma permit_germs (hz : z ∈ X.cone) (radius) :
    Permit U X β (X.germs β z radius) where
  subset := ⟨z,hz,Eventually.of_forall (X.germs_subset β z radius)⟩
  dye := by
    rintro i x ⟨r,hr,d,hd,hrat,hx⟩ a
    exact ⟨r,hr,d,hd,hrat,hx.mem,hx.upper⟩

variable {G : X.Grille} (hg : G.Rooted U β z) (hz : z ∈ X.cone)
  {w : I → S.clock.Osc → ℝ} (hw : ∀ᶠ i in U.f, w i ∈ X.cone) {r : ℝ}

include hg hz hw

lemma permit_arm (n) (hr : 0 ≤ r) :
    Permit U X β (G.arm w n r) where
  subset := by
    refine ⟨z,hz,?_⟩
    have hw' : ∀ᶠ i in U.f, 0 ≤ w i :=
      hw.mono fun _ hi j => (X.goodCone.pos hi j).le
    filter_upwards [Plinth.Grille.rooted_ray hg hw'] with i hi using hi _ hr _
  dye := by
    rintro i x ⟨s,hs,hx⟩ a
    exact ⟨s,hs,hx⟩

lemma permit_teeth (a) (hr : 0 ≤ r) :
    Permit U X β (G.teeth w a r) where
  subset := by
    refine ⟨z,hz,?_⟩
    have hw' : ∀ᶠ i in U.f, 0 ≤ w i :=
      hw.mono fun _ hi j => (X.goodCone.pos hi j).le
    filter_upwards [Plinth.Grille.rooted_ray hg hw'] with i hi
    rintro x ⟨n,_,hx⟩
    exact hi _ hr n hx
  dye := by
    rintro i x ⟨n,hn,s,hs,hx⟩ t
    exact ⟨n,hn,s,hs,hx⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Chisel
