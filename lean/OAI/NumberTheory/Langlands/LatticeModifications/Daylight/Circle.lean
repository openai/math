module

public import OAI.NumberTheory.Langlands.LatticeModifications.PointDawn
public import OAI.NumberTheory.Langlands.LatticeModifications.Schedule

/-!
# Aperture parameters

Positive lower bound on price range as a function of dawn string, compact
palette (strict folded) and positive lower bound on the displacement weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

variable {F : Type} [Field F] [NumberField F]

structure Daylight (S : FieldSetup F) where
  rate {p : Nat.Primes} (l : S.Scope p) {a : S.QuakeShape} :
    l.RootDay a → Set S.clock.Color → ℝ
  pos {p : Nat.Primes} (l : S.Scope p) {a : S.QuakeShape} (x : l.RootDay a) (s : Set S.clock.Color) :
    0 < rate l x s

namespace Daylight

variable {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} (D : Daylight S)

def Compact (p : Nat.Primes) (a : S.QuakeShape) (s : Set S.clock.Color) : Prop :=
  IsCompact s ∧ ∀ c ∈ s,
    S.clock.Strict (a.order false) c ∧ S.clock.Spread (Real.log p) c

def aperture {a : S.QuakeShape} (x : l.RootDay a) (s : Set S.clock.Color) (R : ℝ)
    (A : Badges) : ℝ :=
  D.rate l x s * R * ∑ b ∈ A, (b.q : ℝ)

lemma aperture_pos {a : S.QuakeShape} (x : l.RootDay a) (s : Set S.clock.Color)
    {R} (hR : 0 < R) {A : Badges} (hA : A.Nonempty) : 0 < D.aperture x s R A :=
  mul_pos (mul_pos (D.pos ..) hR) (Finset.sum_pos (fun b _ => by exact_mod_cast b.pos) hA)

variable {I J : Type*} {y : ℕ → S.QuakeShape} {j : ℕ} {v : I → Venue l y}

def Lets (U : UFrame I) (s : Schedule S.clock) (A : Badges) (f : Fleck v j) (u : ℝ) : Prop :=
  ∃ x K R, f.FirstLight U x ∧ Compact p (y j) K ∧ (∀ b ∈ A, s.color b.col ∈ K) ∧
    0 < R ∧ (∀ i, R ≤ f.blot.w i) ∧ u ≤ D.aperture x K R A

lemma Lets.reindex {D : Daylight S} {U s A} {f : Fleck v j} {u}
    (h : D.Lets U s A f u) {V : UFrame J} (r : V.Reindex U) :
    D.Lets V s A (f.reindex r) u :=
  let ⟨_,_,_,hx,h⟩ := h; ⟨_,_,_,hx.reindex r,h⟩

lemma Lets.down {D : Daylight S} {U s A} {f : Fleck v j} {u}
    (h : D.Lets U s A f u) {u'} (le : u' ≤ u) :
    D.Lets U s A f u' :=
  let ⟨_,_,_,hx,hK,ha,pr,lb,e⟩ := h; ⟨_,_,_,hx,hK,ha,pr,lb,le.trans e⟩
