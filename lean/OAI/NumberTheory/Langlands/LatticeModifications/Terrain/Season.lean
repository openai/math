module

public import OAI.NumberTheory.Langlands.LatticeModifications.Fitting
public import OAI.NumberTheory.Langlands.UFrame.Branch

/-!
# Seasonal terrain families

For charging waves it is enough to have suitable climates globally and
at the inner epochs where tiers are examined (not arbitrary epochs).
This allows noncompact sets of tags. A seasonal family is index-sensitive:
charge climates need not exist at skipped epochs, but the relevant
(Near lag or fresh regime) card epochs must have one.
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

structure Season (U : UFrame I) (f : Face) (T : I → Terrain l y) : Prop where
  fits : ∀ᶠ i in U.f, Fits f (T i)
  limit : ∃ t, Fits f t ∧ Climate U f T t

def Season.In (f : Face) (T : I → Terrain l y) (E : U.Epoch) : Prop :=
  ∀ᶠ i in U.f, Season (E.inn i) f T

def Season.After (f : Face) (b : U.Branch V) (T : J → Terrain l y) (E : U.Epoch) : Prop :=
  ∀ᶠ i in U.f, Season (b.after (E.inn i)) f T

variable {f g : Face} {T : I → Terrain l y} {T' : J → Terrain l y}

lemma Season.mono (h : Season U f T) (s : g ⊆ f) : Season U g T where
  fits := h.fits.mono fun _ h => h.mono s
  limit := h.limit.imp fun _ h => ⟨h.1.mono s, h.2.mono s⟩

lemma Fitting.season (h : Fitting U f T) : Season U f T := ⟨h.fits, h.limit⟩

lemma Climate.pullFamily {t} (c : Climate U f T t)
    {p : J → I} (q : Tendsto p V.f U.f) : Climate V f (T ∘ p) t where
  toLegal := c.toLegal
  venue s w a d := q.eventually (c.venue s w a d)
  side a w := q.eventually (c.side a w)
  colors a w := (c.colors a w).comp q

lemma Season.reindex (h : Season U f T) (r : V.Reindex U) : Season V f (T ∘ r) where
  fits := r.tendsto.eventually h.fits
  limit := h.limit.imp fun _ => And.imp_right (·.pullFamily r.tendsto)

lemma Fitting.seasonIn (h : Fitting U f T) (E : U.Epoch) : Season.In f T E :=
  (h.epoch E).mono fun _ => Fitting.season

lemma Fitting.seasonAfter (h : Fitting V f T') (b : U.Branch V) (E : U.Epoch) :
    Season.After f b T' E := by
  obtain ⟨_, d, e⟩ := h
  exact (E.eventually_iff.mp (b.eventually_iff.mp e)).mono fun _ w =>
    Fitting.season ⟨_, d, b.eventually_after_iff.2 w⟩

namespace Season

variable {E : U.Epoch}

lemma In.mono (h : In f T E) (s : g ⊆ f) : In g T E :=
  Eventually.mono h fun _ h => h.mono s

lemma In.after (h : In f T E) (b : U.Branch V) : After f b (T ∘ b.base) E :=
  Eventually.mono h fun _ h => h.reindex ⟨_, b.tendsto_after _⟩

lemma In.id (h : In f T E) : After f (.id U) T E := h.after _

lemma seasonIn_frozen (h : Season U f T) (t : E.Frozen T) : In f T E :=
  (h.fits.and t).mono fun _ w => (w.1.fitting w.2).season

end Season

/-- If choices of limits vary, they still converge whenever the flat family does. -/
lemma Season.persists
    {J : I → Type} {V : ∀ i, UFrame (J i)}
    {R : (Σ i, J i) → Terrain l y} {t : Terrain l y}
    (e : ∀ᶠ i in U.f, Season (V i) f (fun j => R ⟨i,j⟩))
    (c : Climate (U.bind V) f R t)
    (K : Set (Terrain l y)) (n : ∀ {P : I → Terrain l y},
      (∀ᶠ i in U.f, Fits f (P i)) → Climate U f P t → ∀ᶠ i in U.f, P i ∈ K) :
    ∀ᶠ i in U.f, ∃ u ∈ K, Fits f u ∧ Climate (V i) f (fun j => R ⟨i,j⟩) u := by
  have e' := e.mono fun _ => Season.limit
  have : Nonempty (Terrain l y) := ⟨t⟩
  obtain ⟨P, h⟩ := eventually_iff_exists_mem.mp e'
  choose! g hg using h.2
  have w := (eventually_mem_set.mpr h.1).mono hg
  have gK := n (w.mono fun _ => And.left) (climate_of_rows (w.mono fun _ => And.right) c)
  exact (gK.and w).mono fun _ z => ⟨_, z⟩

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
