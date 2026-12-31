module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rect
public import OAI.NumberTheory.Langlands.LatticeModifications.Anchor.Banner
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Fleck

/-!
# Stages for printing

An epoch operates at a station on a fixed word of badges.
Inputs are compressed into a `Stage`: the vox data and the
normalization gears. Here is basic terminology.

A `Printer` supplies unary recipes throughout the two slots
and combines them by raw rectangle. We deliberately ask for
entire flecks as input, and don't require each year of the recipe
to depend on only that year's data.

-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {y : ℕ → S.QuakeShape} {I : Type}

open scoped Ac

namespace Lease

variable [GenericKit.{0}] {C : I → Ac.{0}}
  [∀ i, Abel (C i)] [∀ i, TauDepth (C i)] [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [Serre.Available.{0}]
variable {sites : I → Type} {c : Capsule C sites}

/-- Output of the point service, for a fleck in either slot:
box recovery and order cuts `u`. -/
structure Issues (L : Lease c) (U : UFrame I) (j : ℝ)
    (u : ℝ → ∀ i, Sb (gen _ (c.bundle i))) : Prop where
  valid : c.Valid U
  settled : L.Settled valid j
  jet {a : ℝ} : a ∈ Set.Ioo 0 j → L.job.JetCert U a (u a)

lemma issues_of_settled {L : Lease c} {U : UFrame I} {h : c.Valid U} {j} (s : L.Settled h j) :
    ∃ u, L.Issues U j u := by
  classical
  choose! u hu using fun a ha => (s.witness (j := a) ha).imp (fun _ h => h.1)
  exact ⟨u,h,s,hu _⟩

end Lease

variable [GenericKit.{0}] {K : LabelKit} {R : RateAtlas K}

namespace Anchor

open CategoryTheory.Langlands

structure Stage (R : RateAtlas K) (p : Nat.Primes) (I : Type) where
  C : I → Ac.{0}
  [abel : ∀ i, Abel (C i)]
  [tau : ∀ i, TauDepth (C i)]
  [measured : ∀ i, Measured (C i)]
  [complete : ∀ i, LengthComplete (C i)]
  [loc : ∀ i, LocalCore (C i)]
  [sem : ∀ i, SemTensor (C i)]
  [tail : ∀ i, TailTensor (C i)]
  D : ∀ i, Vox R p (C i)
  gears : Gears

attribute [instance] Stage.abel Stage.tau Stage.measured Stage.complete
  Stage.loc Stage.sem Stage.tail

namespace Stage

variable (g : Stage R p I) (r : Station I l y) {X Y A : Badges}

abbrev cap (A : Badges) := r.capsule g.D g.gears ⊤ A

abbrev Valid (U : UFrame I) (A : Badges) := (g.cap r A).Valid U

abbrev Slices (A : Badges) :=
  ∀ i, Sb (gen _ ((g.cap r A).bundle i))

abbrev lease (A : Badges) {x} (f : Fleck r.v x) :=
  r.lease A f (g.cap r A)

def rect (h : CatWords X Y A) (u : g.Slices r X) (v : g.Slices r Y) : g.Slices r A :=
  fun i => r.rect (g.D i) ⊤ h i (u i) (v i)

end Stage

variable {a : S.QuakeShape}

structure Printer (b : Banner l a) (g : Stage R p I)
    (r : Station I l (fun _ => a)) (X Y : Badges) where
  x : Fleck r.v b.x → ℝ → g.Slices r X
  z : Fleck r.v b.z → ℝ → g.Slices r Y


namespace Printer
open Filter

variable {b : Banner l a} {g : Stage R p I} {r : Station I l (fun _ => a)}
  {X Y A : Badges}
variable (P : Printer b g r X Y)

def receipt (h : Partition b.x b.z X Y A)
    (p : Portico S) (q : Fare) (c : b.Centers r.v) : g.Slices r A :=
  g.rect r h.cat (P.x (b.left p c) q.1) (P.z (b.right p c) q.2)

abbrev sale (h : Partition b.x b.z X Y A) (d : b.Plaint r.v) : g.Slices r A :=
  P.receipt h d.port d.q d.c

variable [Serre.Available.{0}]

structure Issues (U : UFrame I) : Prop where
  same : ∀ᶠ i in U.f, b.Same (r.v i)
  left (f : Fleck r.v b.x) :
    f.FirstLight U b.root → f.blot.w = b.w → (g.lease r X f).Issues U b.j (P.x f)
  right (f : Fleck r.v b.z) :
    f.FirstLight U b.root → f.blot.w = b.w → (g.lease r Y f).Issues U b.j (P.z f)

variable {P} {U : UFrame I} {p₀ : Portico S} {c : b.Centers r.v}

lemma Issues.x (s : P.Issues U) (read : b.Reads p₀) (near : b.Nears U c) :
    (g.lease r X (b.left p₀ c)).Issues U b.j (P.x (b.left p₀ c)) :=
  s.left _ (read.left near) rfl

lemma Issues.z (s : P.Issues U) (read : b.Reads p₀) (near : b.Nears U c) :
    (g.lease r Y (b.right p₀ c)).Issues U b.j (P.z (b.right p₀ c)) :=
  s.right _ (read.right s.same near) rfl

lemma issues_of_settled (same : ∀ᶠ i in U.f, b.Same (r.v i))
    (hl : ∀ f : Fleck r.v b.x, f.FirstLight U b.root → f.blot.w = b.w →
      ∃ h : g.Valid r U X, (g.lease r X f).Settled h b.j)
    (hr : ∀ f : Fleck r.v b.z, f.FirstLight U b.root → f.blot.w = b.w →
      ∃ h : g.Valid r U Y, (g.lease r Y f).Settled h b.j) :
    ∃ P : Printer b g r X Y, P.Issues U := by
  classical
  choose! x hx using fun f f₁ f₂ => (hl f f₁ f₂).elim (fun _ s => Lease.issues_of_settled s)
  choose! z hz using fun f f₁ f₂ => (hr f f₁ f₂).elim (fun _ s => Lease.issues_of_settled s)
  exact ⟨⟨x,z⟩,same,hx,hz⟩

end Printer
end Anchor

abbrev Fleet.Round.stage (S : FieldSetup F) {f : Fleet R p} (T : f.Round I) :
    Anchor.Stage R p I where
  C := T.C
  D := T.D
  gears := f.gears S.chassis

end OAI.NumberTheory.Langlands.LatticeModifications
