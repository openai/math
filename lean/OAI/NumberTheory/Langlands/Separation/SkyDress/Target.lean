module

public import OAI.NumberTheory.Langlands.Separation.SkyDress.Dress
public import OAI.NumberTheory.Langlands.Separation.FlagSky.SkyExact
public import OAI.NumberTheory.Langlands.ULPlan.Complete

/-!
# Exact Gaussian flags in tensor slots

Statement definitions. Tensor powers built concretely at representatives:
auxiliary first; append slots at right; adjacent swaps from usual tensor
braiding; repeated scores by tensoring cuts with whole slot.

We state placement rules via the generators (append and adjacent swap).
For an arbitrary labeling: append to ambient size, then express an extending
permutation by adjacent swaps. This gives specified flags at every placement,
invariant even under re-enumerating the source, so the choices don't matter.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Separation.SkyDress

open scoped Ac IsoA

open FlagSky

universe u


/-- Possible slot summand. Labels at L bits. -/
structure Beam (a : Stage) where
  Y : a.C
  len_Y : len a.C Y = (2 ^ a.L : ℝ)⁻¹

abbrev Beam.W {a : Stage} (b : Beam a) := slot a.L b.Y

theorem Beam.len_W {a : Stage} (b : Beam a) : len a.C b.W = 1 := by
  rw [W, slot, copies.len_eq, b.len_Y, Nat.card_eq_fintype_card, card_bits]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- Reindexing with auxiliary. -/
structure Point (A : ℕ → Stage) (V : UFrame ℕ) (_Z : ∀ k, Beam (A k)) where
  I : Type
  [weather : Weather I]
  j : (skyU I).Reindex V
  E : ∀ i, (A (j i)).C
  unit : ∀ i, len (A (j i)).C (E i) = 1

attribute [instance] Point.weather

namespace Point

variable {A : ℕ → Stage.{u}} {V : UFrame ℕ} {Z : ∀ k, Beam (A k)}
variable (p : Point A V Z)

abbrev C (i : p.I) := (A (p.j i)).C
abbrev plan := (skyU p.I).ranked p.C

variable [Serre.Available.{u}]

/-- Slot object in reindexed category. -/
@[implicit_reducible] def w : p.plan.cat :=
  p.plan.obj (fun i => (Z (p.j i)).W)
    ⟨1, Filter.Eventually.of_forall fun i => (Z (p.j i)).len_W.le⟩

theorem len_w : len p.plan.cat p.w = 1 :=
  tendsto_nhds_unique ((skyU p.I).ranked_transfers p.C p.w)
    (tendsto_const_nhds.congr fun i => (Z (p.j i)).len_W.symm)

variable [∀ k, Tensor (A k).C] [∀ k, TensorMeasured (A k).C]

abbrev atLot (n) (i : p.I) := lot (A (p.j i)).L (Z (p.j i)).Y (p.E i) n

omit [Serre.Available] in
theorem len_at (n) (i : p.I) : len (p.C i) (p.atLot n i) = 1 := by
  rw [(slots_scales (Z (p.j i)).W n).len_mul, Beam.len_W, one_pow, one_mul, p.unit]

/-- n slots with the common auxiliary (at n = 0, the auxiliary itself). -/
@[implicit_reducible] def rack (n : ℕ) : p.plan.cat :=
  p.plan.obj (p.atLot n) ⟨1, Filter.Eventually.of_forall fun i => (p.len_at n i).le⟩

theorem len_rack (n) : len p.plan.cat (p.rack n) = 1 :=
  tendsto_nhds_unique ((skyU p.I).ranked_transfers p.C (p.rack n))
    (tendsto_const_nhds.congr fun i => (p.len_at n i).symm)

variable {n : ℕ}

/-- Adjacent slot exchange. -/
def braid (t : Turn n) : IsoA (p.rack n) (p.rack n) :=
  p.plan.iso _ _ (fun i => t.braid (Z (p.j i)).W (p.E i))

/-- Action of original-index rational matrix sequences. -/
def gate (g : ∀ k, Gate (A k).L n) : IsoA (p.rack n) (p.rack n) :=
  p.plan.iso _ _ (fun i => SkyDress.gate (Z (p.j i)).Y (p.E i) (g (p.j i)))

/-- Repetition by slot tensor. -/
def Appends (S : Sb (p.rack n)) (T : Sb (p.rack (n+1))) : Prop :=
  ∃ s, p.plan.sub _ s = S ∧ p.plan.sub _ (fun i => (s i).tensor ⊤) = T

/-- Placed flags, indexed by labelings. -/
abbrev Layout :=
  ∀ {n k : ℕ}, (Fin n ↪ Fin k) → Score (Sb (p.rack k))

end Point

variable (A : ℕ → Stage.{u}) (V : UFrame ℕ) (Z : ∀ k, Beam (A k))
variable [Serre.Available.{u}] [∀ k, Tensor (A k).C] [∀ k, TensorMeasured (A k).C]

variable {A V Z} in
structure Gaussian (p : Point A V Z) (F : p.Layout) : Prop where
  l2 {n k} (e : Fin n ↪ Fin k) : (F e).L2
  law {n k} (e : Fin n ↪ Fin k) : (F e).law = ProbabilityTheory.gaussianReal 0 n
  fixed {n} (g : ∀ k, Gate (A k).L n) (x : ℝ) :
    (p.gate g).hom.push ((F (.refl _)).ge x) = (F (.refl _)).ge x
  reorder {n k} (q : Equiv.Perm (Fin n)) (e : Fin n ↪ Fin k) :
    F (q.toEmbedding.trans e) = F e
  turn {n k} (e : Fin n ↪ Fin k) (t : Turn k) (x : ℝ) :
    (F (e.trans t.perm.toEmbedding)).ge x = (p.braid t).hom.push ((F e).ge x)
  append {n k} (e : Fin n ↪ Fin k) (x : ℝ) :
    p.Appends ((F e).ge x) ((F (e.trans Fin.castSuccEmb)).ge x)
  disjoint (n m k) (e : Fin (n+m) ↪ Fin k) :
    let B := F ((Fin.castAddEmb m).trans e)
    let D := F ((Fin.natAddEmb n).trans e)
    B + D = F e ∧ B.pairLaw D = B.law.prod D.law

/-- Exact Gaussian flags in tensor slots: the flags on all slot counts
are the identity placements. -/
def Found : Prop := ∃ (p : Point A V Z) (F : p.Layout), Gaussian p F

end OAI.NumberTheory.Langlands.Separation.SkyDress
