module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.SongLine

/-!
# Recording on a pass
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

open Crystal.Singer

variable [Serre.Available.{u}]

/-- A recording on one pass, with tolerance δ. -/
structure Take (M : Mirror X b N z) (e : Plays X.A k) (a : Badge)
    (D : Program) (δ : ℝ) (i : I) (m : Pass N i)
    (p : Badge → Pitch) (T : X.ReelCell b i) : Prop where
  quotes : X.Quotes b D.pad D.H i p T
  book : p a ∈ D.scale.book
  low (t) : t ∈ D.launches → ∀ g ∈ D.keys.notes,
    M.Seen (cheap a t) D.H i m (T (cheap a t) (cheap a g)) δ
  high (t) : t ∈ D.launches → ∀ g ∈ D.keys.notes,
    M.Seen (hot a t g) D.P i m (T (cheap a t) (cheap a g)) δ
  lamp (t) : t ∈ D.launches → ∀ g ∈ D.keys.notes, 0 < g →
    Nonempty (Lamp e a (hot a t g) D.H D.E i m (T (cheap a t) (cheap a g))
      (strip r v a (D.far g) i) δ)

def TakeAt (M : Mirror X b N z) (e : Plays X.A k) (a : Badge)
    (D : Program) (n : ℕ) (p : BandPitch N) (T : X.Line b N)
    (i : I) (δ : ℝ) :=
  ∀ m : Pass N i, m.Tier n →
    Take M e a D δ i m (p i m) (fun t g => T t g i m)

variable {D : Program} {n : ℕ} {e : Plays X.A k}
  {pitch : ℕ → BandPitch N} {T : ℕ → X.Line b N}

lemma SongLine.take (song : SongLine e a D n pitch T)
    (M : Mirror X b N z) (pace : Tempo r U N X.A a) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in atTop, ∀ᶠ i in U.f, TakeAt M e a D n (pitch j) (T j) i ε := by
  let G := {g : D.Key // 0 < g.val}
  filter_upwards [eventually_all.mpr fun t : D.Launch => eventually_all.mpr fun g : G =>
    song.lamp _ t.2 _ g.1.2 g.2 ε he] with j hj
  have rp : 0 ≤ strip r v a D.pay :=
    fun _ => pace.ray_nonneg (v.width_pos _) D.pay_pos.le
  filter_upwards [song.well j, song.book j,
    eventually_all.mpr fun t => eventually_all.mpr (hj t),
    eventually_all.mpr fun t : D.Launch => eventually_all.mpr fun g : D.Key =>
      ((song.low j _ t.2 _ g.2).seen rp M he).and ((song.high j _ t.2 _ g.2).seen rp M he)]
      with i well book lamp use m hm
  exact ⟨well _ hm, book _ hm,
    fun _ ht _ hg => (use ⟨_, ht⟩ ⟨_, hg⟩).1 _ hm,
    fun _ ht _ hg => (use ⟨_, ht⟩ ⟨_, hg⟩).2 _ hm,
    fun _ ht _ hg gp => lamp ⟨_, ht⟩ ⟨⟨_, hg⟩, gp⟩ _ hm⟩

/-- A completed recording. -/
def Recording (z : Dance S) (e : Plays X.A k) (a : Badge)
    (D : Program) (n : ℕ) (pitch : BandPitch N) (T : X.Line b N) :=
  ∃ M : Mirror X b N z, ∃ δ, Tendsto δ U.f (𝓝 0) ∧
    ∀ᶠ i in U.f, TakeAt M e a D n pitch T i (δ i)

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Role
