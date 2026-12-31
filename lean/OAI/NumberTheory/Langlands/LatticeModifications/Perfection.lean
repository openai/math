module

public import OAI.NumberTheory.Langlands.LatticeModifications.JetLift
public import OAI.NumberTheory.Langlands.AG.Gr.Perfection
import OAI.NumberTheory.Langlands.AG.Equiv

/-! # The perfected group of jets -/

public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG Space

variable {p : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
    {n : ℕ} {E : Type}
     {l u : ℕ∞}
    {A B : CommAlgCat.{0} k}

variable (p k n E l) in
/-- Group of truncated changes of basis as a perfected space. -/
abbrev jetPerf : Space k := (jet p k n E l).perfection p

namespace jetPerf

abbrev lower (h : l ≤ u) : jetPerf p k n E u ⟶ jetPerf p k n E l :=
  (jet.lower h).perfection p

lemma lower_isHom (h : l ≤ u) :
    Gr.IsHom (lower (p := p) (k := k) (n := n) (E := E) h) :=
  (jet.lower_isHom h).perfection p

@[simp] lemma lower_refl : lower le_rfl = 𝟙 (jetPerf p k n E l) := by
  simp [lower, jet.lower_refl]

@[reassoc (attr := simp)]
lemma lower_lower {v : ℕ∞} (h : l ≤ u) (h' : u ≤ v) :
    lower h' ≫ lower h = (lower (h.trans h') : jetPerf p k n E v ⟶ _) := by
  rw [lower,lower,← Hom.perfection_comp,jet.lower_comp]

variable [PerfectRing A p]

/-- Points in perfect rings are simply truncated Witt matrices. -/
def raw : jetPerf p k n E l A ≃* Gauge n E (JetRing p l A) where
  toEquiv := Equiv.ofBijective (perfection.proj ..).app (PerfectEquiv.proj ..)
  map_mul' _ _ := rfl

lemma raw_def (g : jetPerf p k n E l A) :
    raw g = (perfection.proj ..).app g := by exact Eq.refl _

lemma raw_map [PerfectRing B p] (φ : A ⟶ B) (g : jetPerf p k n E l A) :
    raw ((jetPerf ..).map φ g) = Gauge.map (JetRing.map φ.hom.toRingHom) (raw g) := by exact Eq.refl _

lemma raw_lower (h : l ≤ u) (g : jetPerf p k n E u A) :
    raw ((lower h).app g) = Gauge.map (JetRing.lower h) (raw g) := by exact Eq.refl _

variable (l)

/-- Truncation. -/
def trunc : Gauge n E (WittVector p A) →* jetPerf p k n E l A :=
  raw.symm.toMonoidHom.comp (Gauge.trunc l)

@[simp] lemma raw_trunc (g : Gauge n E (WittVector p A)) :
    raw (trunc l g) = Gauge.trunc l g :=
  raw.apply_symm_apply _

lemma map_trunc [PerfectRing B p] (φ : A ⟶ B) (g : Gauge n E (WittVector p A)) :
    (jetPerf ..).map φ (trunc l g) = trunc l (Gauge.map (WittVector.map φ.hom.toRingHom) g) := by
  apply raw.injective; rw [raw_map,raw_trunc,raw_trunc,Gauge.trunc_map]

variable {l}

lemma lower_trunc (h : l ≤ u) (g : Gauge n E (WittVector p A)) :
    (lower h).app (trunc u g) = trunc l g := by
  apply raw.injective; rw [raw_lower, raw_trunc, raw_trunc, Gauge.lower_trunc]

lemma trunc_surj (hl : 0 < l) (g : jetPerf p k n E l A) :
    ∃ a, trunc l a = g :=
  ⟨Gauge.out hl (raw g), raw.injective (by simp)⟩

end jetPerf
end OAI.NumberTheory.Langlands.LatticeModifications
