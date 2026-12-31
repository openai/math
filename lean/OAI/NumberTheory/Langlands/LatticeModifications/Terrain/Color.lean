module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Season
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Local palette control, independent of tag compactness
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Terrain
open Supply Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I J : Type} {U : UFrame I} {V : UFrame J}

variable {f : Face} {t : Terrain l y}

def NearFit (f : Face) (t : Terrain l y) (K : Set (Terrain l y)) : Prop :=
  ∀ {I : Type} {U : UFrame I} {T : I → Terrain l y},
    (∀ᶠ i in U.f, Fits f (T i)) → Climate U f T t → ∀ᶠ i in U.f, T i ∈ K

lemma NearFit.and {K L} (h : NearFit f t K) (g : NearFit f t L) : NearFit f t (K ∩ L) :=
  fun _ e => (h ‹_› e).and (g ‹_› e)

/-- Near t, colors range within those of a compact belt. -/
lemma near_colors (h : Fits f t) :
    ∃ D, FitBelt f D ∧ NearFit f t {x | {x with venue := t.venue} ∈ D} := by
  classical
  let q c z := S.clock.Strict ((y (c : Col).1).order (t.side c)) z ∧
    S.clock.Spread (Real.log p) z
  have qe c (w : c ∈ f) : ∀ᶠ z in 𝓝 (t.colors c), q c z := by
    have h := h.legal.chamber c w
    exact h.1.eventually.and h.2.eventually
  choose! K mem good hk using fun c w => LocallyCompactSpace.local_compact_nhds _ _
    (show {z | q c z} ∈ 𝓝 (t.colors c) from qe c w)
  let D := {x : Terrain l y | x.venue = t.venue ∧
    ∀ c ∈ f, x.side c = t.side c ∧ x.colors c ∈ K c}
  have g {x} (d : x ∈ D) : Fits f x := {
    legal := {
      legal := d.1.symm ▸ h.legal.legal
      standard := d.1.symm ▸ h.legal.standard
      chamber c w := (d.2 c w).1.symm ▸ good c w (d.2 c w).2
    }
    openQ := d.1.symm ▸ h.openQ
    dividedQ := d.1.symm ▸ h.dividedQ
  }
  refine ⟨D, ⟨g, ?_⟩, ?_⟩
  · intro I U T e
    choose! colors hm ht using fun c w => (hk c w).ultrafilter_le_nhds'
      (U.ultra.map (fun i => (T i).colors c)) (e.mono fun _ d => (d.2 c w).2)
    have d : {t with colors} ∈ D := ⟨rfl, fun c w => ⟨rfl, hm c w⟩⟩
    exact ⟨_, d, {
      toLegal := (g d).legal
      side c w := e.mono fun _ d => (d.2 c w).1
      colors := ht
      venue s w a b := e.mono fun i d => by simp [d.1]
    }⟩
  · intro I U T _ e
    have w := (eventually_all_finset f).mpr fun c w =>
      (e.side c w).and ((e.colors c w).eventually (eventually_mem_set.mpr (mem c w)))
    exact w.mono fun _ e => ⟨rfl, e⟩

/-- Near t means for every climatic family with almost all entries eligible.
After dividing an era into epochs where climate limits exist, we can require
the inner limits to lie near the global limit. -/
lemma NearFit.after {b : U.Branch V} {E : U.Epoch}
    {T : J → Terrain l y} {K}
    (h : NearFit f t K)
    (c : Climate V f T t) (e : Season.After f b T E) :
    ∀ᶠ i in U.f, ∃ u ∈ K, Fits f u ∧ Climate (b.after (E.inn i)) f T u := by
  let W := U.bind (fun i => b.after (E.inn i))
  have q : Tendsto (fun ij => ij.2) W.f V.f :=
    fun _ hw => E.eventually_iff.mp (b.eventually_iff.mp hw)
  have c' : Climate W f (fun ij => T ij.2) t := c.pullFamily q
  exact Season.persists (V := fun i => b.after (E.inn i)) (R := fun ij => T ij.2) e c' K h

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
