module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Loss
public import OAI.NumberTheory.Langlands.LatticeModifications.Tier
public import OAI.NumberTheory.Langlands.UFrame.NSABasic

/-!
# Thin assay plinths

For generating seeds we will control lattice tiers and limit the mask
size locally per address. This allows arch tiers to be chosen only after
the addresses of the particular assay.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
set_option autoImplicit false
open FieldSetup MGL Filter
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p}

namespace FieldSetup.Scope.Quake
variable {q : l.Quake} {r : S.Reading} {X : q.Loupe r} {c : ℝ} {z : S.clock.Osc → ℝ}
  {y : q.Pair}

lemma Ahead.small (ha : q.Ahead) (hc : q.Toll c) (hz : q.shape.Clear r p ((p:ℝ)*c) z)
    (hy : y ∈ X.shell z) : ∃ t > 0, ∀ s, ReadThrough s X.center y t := by
  obtain ⟨g,hg,h⟩ := hz.exists_gt
  have hpc : c ≤ (p:ℝ)*c :=
    le_mul_of_one_le_left hc.1 (Nat.one_le_cast.mpr p.property.one_lt.le)
  have ht := sub_pos.mpr (hpc.trans_lt hg)
  exact ⟨_,ht, fun s => ha.coarse hc hz hy s ht
    (fun i => by simpa using (h.pos i).le)⟩

abbrev Pair.Tether (x : q.Pair) (n : ℕ) := ∀ s, (x.string s).Bounded n

lemma Ahead.bound_iff (ha : q.Ahead) (hc : q.Toll c) (hz : q.shape.Clear r p ((p:ℝ)*c) z)
    (hy : y ∈ X.shell z) {n : ℤ} (s) :

    (X.center.string s).Bounded n ↔ (y.string s).Bounded n := by
  obtain ⟨_,ht,h⟩ := ha.small hc hz hy
  exact (h s).bounded_iff (.const (Nat.one_le_cast.mpr p.property.one_lt.le) ht)

lemma Ahead.tether (ha : q.Ahead) (hc : q.Toll c) (hz : q.shape.Clear r p ((p:ℝ)*c) z)
    (hy : y ∈ X.shell z) {n} (h : X.center.Tether n) : y.Tether n :=
  fun s => (ha.bound_iff hc hz hy s).mp (h s)

end FieldSetup.Scope.Quake

namespace Plinth
variable {I : Type*} {U : UFrame I} {y : ℕ → S.QuakeShape} {v : I → Venue l y} {k : ℕ}

/-- Footed at label x, tethered on tier n. -/
def Anchored (X : Plinth v k) (U : UFrame I) (n : ℕ) (x : AutoSpace S.n F) :=
  ∀ᶠ i in U.f, ∃ w ∈ X.root i, w.center.label = x ∧ w.center.Tether n

/-- A mask constraint, dependent on a foot but with no overall compactness. -/
def Faint (X : Plinth v k) (U : UFrame I) (n : ℕ)
    (Ω : AutoSpace S.n F → Set (Offset S.n F)) :=
  ∃ x, X.Anchored U n x ∧ ↑X.mask ⊆ Ω x

variable {X : Plinth v k} {n : ℕ} {Ω : AutoSpace S.n F → Set (Offset S.n F)}


lemma Anchored.mono {x} (h : X.Anchored U n x) {m} (hle : n ≤ m) : X.Anchored U m x := by
  filter_upwards [h]
  rintro i ⟨w, hw, hx, ht⟩
  exact ⟨w,hw,hx,fun s => (ht s).weaken (by exact_mod_cast hle)⟩

lemma Faint.mono (h : X.Faint U n Ω) {m Ω'} (hle : n ≤ m) (hle' : Ω ≤ Ω') :
    X.Faint U m Ω' := by
  obtain ⟨x,hx,hΩ⟩ := h
  exact ⟨x,hx.mono hle,hΩ.trans (hle' x)⟩

lemma Anchored.root {x} (h : X.Anchored U n x) :
    ∃ m, ∀ᶠ i in U.f, ∃ w ∈ X.root i, w.center.Tier m := by
  obtain ⟨m,hm⟩ := S.levels.exists_mem x
  refine ⟨max n m, ?_⟩
  filter_upwards [h.mono (le_max_left n m)]
  rintro i ⟨w, hw, hx, ht⟩
  exact ⟨w,hw,hx.symm ▸ S.levels.subset (le_max_right n m) hm, ht⟩

lemma Faint.root (h : X.Faint U n Ω) :
    ∃ m, ∀ᶠ i in U.f, ∃ w ∈ X.root i, w.center.Tier m :=
  h.choose_spec.1.root

end Plinth

namespace Mold
variable {I : Type*} {U : UFrame I} {y : ℕ → S.QuakeShape} {v : I → Venue l y} {k : ℕ}
  (M : Mold (y k))
  (x : ∀ i, Option ((v i).quake k).Pair) (B : Jordan (Offset.Haar S.n F S.b))

lemma anchored {n f}
    (h : ∀ᶠ i in U.f, ∃ z ∈ x i, z.label = f ∧ z.Tether n) :
    (M.plinth x B).Anchored U n f := by
  filter_upwards [h]
  rintro i ⟨z,hz,h⟩
  exact ⟨_, M.plinth_root x B i hz, h⟩

lemma faint {n f} {Ω : AutoSpace S.n F → Set (Offset S.n F)}
    (h : ∀ᶠ i in U.f, ∃ z ∈ x i, z.label = f ∧ z.Tether n) (hΩ : ↑B ⊆ Ω f) :
    (M.plinth x B).Faint U n Ω :=
  ⟨_, M.anchored x B h, hΩ⟩

end Mold
end OAI.NumberTheory.Langlands.LatticeModifications

