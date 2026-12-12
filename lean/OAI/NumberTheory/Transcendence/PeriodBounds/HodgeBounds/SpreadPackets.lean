module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.BlockData
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.EmbeddingPackets
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticMotion


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open MarkedSystems

/-- A choice of embedding in a packet, including extension. -/
structure Pick {I : Type} (L : Leaf I) (i : I) where
  aut : ℂ ≃+* ℂ
  has : L.Has i aut

namespace Pick

variable {I : Type} {L : Leaf I} {i : I}

instance : Nonempty (Pick L i) := (L.exists_has i).elim fun σ h => ⟨⟨σ, h⟩⟩

def σ (p : Pick L i) : qbar →+* ℂ := p.aut.toRingHom.comp qbar.val.toRingHom
def site (p : Pick L i) : L.P i := ⟨_, p.has⟩

lemma site_apply (p : Pick L i) (x : L.D) : p.site.val x = p.aut x := rfl
lemma σ_apply (p : Pick L i) (x : qbar) : p.σ x = p.aut x := rfl

theorem site_surjective : Function.Surjective (site (L := L) (i := i)) := by
  rintro ⟨s, hs⟩
  obtain ⟨σ, h⟩ := Leaf.realization _ s
  exact ⟨⟨σ, by rwa [Leaf.Has, h]⟩, Subtype.ext h⟩

lemma agree {p q : Pick L i} (h : p.site = q.site) (x : qbar) (hx : (x : ℂ) ∈ L.D) :
    p.σ x = q.σ x :=
  congrArg (fun s : L.P i => s.val ⟨x, hx⟩) h

end Pick

variable [Digit]

/-- Fixed bases and blocks. -/
structure Chapel where
  A : Type
  [ring : CommRing A]
  [rat : Algebra ℚ A]
  [smooth : Algebra.Smooth ℚ A]
  sheet : Option (Sheet A)
  T : Type
  [top : TopologicalSpace T]
  flow : T → ℂ → T
  J : Type
  [eqJ : DecidableEq J]
  [finiteJ : Fintype J]
  f : J → UnmarkedBlock A T

attribute [instance] Chapel.ring Chapel.rat Chapel.smooth Chapel.top Chapel.eqJ Chapel.finiteJ

/-- A chart choice, including the marked-space comparison, at an embedding. -/
structure BlockArcs (V : Chapel) where
  t : V.T
  fr (j : V.J) : (V.f j).Frames

/-- Algebraic point, embeddings, arcs and comparisons. -/
structure Hour (V : Chapel) (I : Type) where
  leaf : Leaf I
  b : V.A →+* qbar
  /-- Arcs in the centered coordinate. -/
  u : V.J → Polynomial qbar
  visit (i : I) : leaf.P i → BlockArcs V

namespace Hour
variable {V : Chapel} {I : Type} (a : Hour V I) {i : I}

abbrev Choice (i : I) := Pick a.leaf i

def stop (p : a.Choice i) : BlockArcs V := a.visit i p.site

def arg (p : a.Choice i) (j : V.J) (w : ℂ) : ℂ := (a.u j).eval₂ p.σ w

/-- Evaluation base at parameter s. -/
def place (p : a.Choice i) (s : ℂ) : V.T := V.flow (a.stop p).t s

/-- A marking over the arc. -/
def At (p : a.Choice i) (j : V.J) (s w : ℂ) (y : (V.f j).P.Y) : Prop :=
  (V.f j).P.co y = (a.place p s, a.arg p j w)

def Sounds (j : V.J) (v : (V.f j).Notes) : Prop :=
  ∀ ⦃i⦄ (p : a.Choice i),
    (V.f j).MatchesFrame v a.b p.σ (a.stop p).t ((a.stop p).fr j)

structure Arithmetic : Prop where
  mem (x) : (a.b x : ℂ) ∈ a.leaf.D
  coeff (j m) : ((a.u j).coeff m : ℂ) ∈ a.leaf.D
  zero (j) : (a.u j).coeff 0 = 0
  first (j) (h : (V.f j).C.cusp) : (a.u j).coeff 1 = 1
  notes (j) : ∃ v, a.Sounds j v

/-- The archimedean coefficient bounds for a packet family. -/
def Bounded (C : ℝ) : Prop :=
  ∀ ⦃i⦄ (p : a.Choice i) j m, ‖p.σ ((a.u j).coeff m)‖ ≤ C ^ m

/-- Archimedean comparison on the individual fibers (H). -/
def Solo : Prop :=
  ∀ ⦃i⦄ (p : a.Choice i) j, (V.f j).ShownOn {(a.stop p).t}
    (fun _ => p.σ.comp a.b) ((a.stop p).fr j)

/-- Archimedean comparison on a common region (§10). -/
def Joint (g : V.T → V.A →+* ℂ) (s : Set V.T) : Prop :=
  ∀ ⦃i⦄ (p : a.Choice i), (a.stop p).t ∈ s ∧ g (a.stop p).t = p.σ.comp a.b ∧
    ∀ j, (V.f j).ShownOn s g ((a.stop p).fr j)

def Gathered (s : Set V.T) : Prop :=
  ∀ ⦃i⦄ (p : a.Choice i), (a.stop p).t ∈ s

end Hour

open Filter _root_.Topology

variable {V : Chapel} {I ι : Type}

/-- Geometric and archimedean packet hypotheses for H (and algebraic data;
not including height estimates, Hodge data). -/
structure HodgeSpread (L : Filter ι) (a : ι → Hour V I) : Prop where
  sqrt : ∃ x : V.A, x^2 = -1
  sheet : V.sheet = none
  flow (t z) : V.flow t z = t
  compact : ∃ s, IsCompact s ∧ ∀ᶠ n in L, (a n).Gathered s
  bounded : ∃ C, 0 < C ∧ ∀ᶠ n in L, (a n).Bounded C
  arithmetic : ∀ᶠ n in L, (a n).Arithmetic
  solo : ∀ᶠ n in L, (a n).Solo

/-- Geometric and archimedean packet hypotheses for §10 (and algebraic data;
not including height estimates, Hodge data). Cusp not necessary here. -/
structure HeightSpread (L : Filter ι) (a : ι → Hour V I) : Prop where
  sqrt : ∃ x : V.A, x^2 = -1
  chart :
    ∃ (t : V.T) (g : V.T → V.A →+* ℂ),
      (∃ s ∈ 𝓝 t, IsCompact s) ∧
      (∀ x, ContinuousAt (fun y => g y x) t) ∧
      Sheet.Walk V.sheet g t V.flow ∧
      (∀ s ∈ 𝓝 t, ∀ᶠ n in L, (a n).Gathered s) ∧
      ∃ s ∈ 𝓝 t, ∀ᶠ n in L, (a n).Joint g s
  straight : ∀ᶠ n in L, ∀ j, (a n).u j = Polynomial.X
  arithmetic : ∀ᶠ n in L, (a n).Arithmetic

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
