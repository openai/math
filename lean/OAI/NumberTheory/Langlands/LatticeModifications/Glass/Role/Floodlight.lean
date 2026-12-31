module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Lamp
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Kiosk
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Sextant

/-!
# Flaring along a subgrid in each arch cube
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Plinth Station

variable {X : Role U r} {b : Audio f C P v}
  {G : N.Grille} {z : Dance S} {w : I → Dance S} {s : Tint} {j : ArchFiber S I}
  {B E H T : ℝ}

lemma Lamp.widen {i} {e : Plays X.A k} {m : Pass N i}
    {x x' : X.Tile b i} {far} {δ}
    (hx : Nonempty (Lamp e a s H E i m x far δ)) (h : x ≤ x') :
    Nonempty (Lamp e a s H E i m x' far δ) :=
  hx.map fun l => { l with high := l.high.trans h }

omit [GenericKit] [VelocityKit] in
private lemma constant [Finite J] {p : I → J → Prop}
    (h : ∀ᶠ i in U.f, ∃ j, p i j) : ∃ j, ∀ᶠ i in U.f, p i j := by
  by_contra! hn
  obtain ⟨i, ⟨j, hj⟩, h'⟩ := (h.and (eventually_all.mpr hn)).exists
  exact h' j hj

/-- A finite menu entry for flaring. -/
structure Spacing (U : UFrame I) (β : I → ℝ) (w : I → Dance S) where
  count : I → Ax S → ℕ
  ratio : ℝ
  size (u) : Tendsto (fun i => (count i u : ℝ) * β i / w i u) U.f (𝓝 ratio)

variable {η : ℝ}

def Spacing.admits {β} (d : Spacing U β w) (i) (q : Ax S → Finset ℕ) :=
  ∀ u, (q u).card = d.count i u

omit [GenericKit] [VelocityKit] in
lemma Spacing.ready {β} (d : Spacing U β w) (q)
    (h : ∀ᶠ i in U.f, d.admits i (q i)) :
    Grille.Size U β w q d.ratio := fun u =>
  (d.size u).congr' (h.mono fun i hi => by dsimp; rw [hi u])

/-- Using lattice grids selected per label in a branch; branch number and grid
may depend on the sample, with grid spacing chosen from finitely many options. -/
lemma floodlight {A : Badges} {lattice : Badge} (K : Kiosk U A lattice G v.width z)
    (e : Plays X.A k) (sub : X.A ⊆ A) (fast : r.Fast U X.A k a)
    [Finite J] (d : J → Spacing U v.width w) (far : J → ℝ)
    {δ : I → ℝ} (err : Tendsto δ U.f (𝓝 0))
    {c : Course (Ax S) η B T H E}
    (ok : ∀ j, c.Enough (d j).ratio (far j))
    {x : (X.aerial b).Frames v}
    (lit : ∀ᶠ i in U.f, ∃ branch, ∀ l, K.net.branch i a l = branch →
      ∃ j q, (d j).admits i q ∧ ∀ n, (∀ u, n u ∈ q u) →
        Nonempty (Lamp e a s H E i (K.pass i l n) (x i) (far j • w i) (δ i))) :
    Flares c G w s x := by
  classical
  intro v' hv
  let T (i : I) (j : J) (n : Index S) (top : X.Tile b i) :=
    crop (v.width i * H) top ≤ x i ∧
      ∀ p, (⟨i, p⟩ : Σ i, X.sites i) ∈ v'.restrict r X.A k (G.arm w (fun _ => n) (far j)) →
        gap ((X.play b s).item v i p E) top ≤ δ i * (v.width i * X.cent b i)
  have light : ∀ᶠ i in U.f, ∃ j q, (d j).admits i q ∧
      ∀ n, (∀ u, n u ∈ q u) → ∃ top, T i j n top := by
    filter_upwards [hv, lit, K.net.recenter X.A sub X.valid.flight a fast]
    rintro i ⟨hl, hc⟩ ⟨branch, br⟩ center
    rw [e.atSlot] at center
    obtain ⟨l, el, reach⟩ := center _ hl _ hc branch
    choose! sh h using reach
    obtain ⟨j, q, eq, lamp⟩ := br l el
    refine ⟨j, q, eq, fun n hn => ?_⟩
    obtain ⟨L⟩ := lamp n hn
    refine ⟨L.top, L.high, ?_⟩
    rintro p ⟨hk, e₁, e₂, ray⟩
    change _ ∈ G.ray w i n _ at ray
    rw [K.ray i l] at ray
    have retune : Retune X.A p ((K.pass i l n).sock e (p.pair ⟨_, hk⟩) sh) :=
      Plays.retune e p _ sh (fun a ha => by rw [e₁, e₂, K.lab]; exact (h _ ha).2.2)
    rw [retune.ring b s E]
    exact L.covers _ ray _ ⟨fun a ha => (h a ha).1, (h a (e.atSlot ▸ fast.1)).2.1 rfl⟩
  obtain ⟨j, hj⟩ := constant light
  obtain ⟨q, hq⟩ := U.eventually_exists.mp hj
  refine ⟨q, _, _, (d j).ready q (hq.mono fun _ h => h.1), ok j, fun n hn => ?_⟩
  obtain ⟨top, ht⟩ := U.eventually_exists.mp ((hq.and hn).mono fun i hi => hi.1.2 _ hi.2)
  refine ⟨top, ?_, ht.mono (fun _ h => h.1)⟩
  intro ε he
  filter_upwards [ht, err.eventually (ge_mem_nhds (mul_pos he (X.factor_pos s)))] with i hi e p hp
  rw [X.mass_eq, ← cent, mul_comm _ (X.factor s), mul_left_comm _ (X.factor s), ← mul_assoc]
  exact (hi.2 p hp).trans (mul_le_mul_of_nonneg_right e
    (mul_nonneg (v.width_pos i).le (X.cent_pos b i).le))

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
