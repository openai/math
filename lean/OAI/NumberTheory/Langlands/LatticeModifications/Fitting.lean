module

public import OAI.NumberTheory.Langlands.LatticeModifications.Terrain.Climate
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Resolution

/-!
# Fitted terrains

A belt with additional slotwise eligibility needed to activate actual
episodes on charged chambers. We ask this on a "compact" belt (climate
limit inside the belt); thus any epoch has a choice of limit where the
criteria hold.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

open Supply Filter
open scoped Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I J : Type}

def FieldSetup.Scope.Quake.Divided (q : l.Quake) : Prop :=
  q.shape.Ordinary ∨ ∃ i j, q.shape.Adjacent i j ∧
    ‖(q.tag (.inl i)).α.coeff 0‖ ≠ ‖(q.tag (.inl j)).α.coeff 0‖

namespace Terrain

structure Fits (f : Face) (t : Terrain l y) : Prop where
  legal : Legal f t
  openQ (s) : s ∈ f.slots → (t.venue.quake s).Open
  dividedQ (s) : s ∈ f.slots → (t.venue.quake s).Divided

structure FitBelt (f : Face) (D : Set (Terrain l y)) : Prop where
  fits {x} : x ∈ D → Fits f x
  limit {I : Type} {U : UFrame I} {T : I → Terrain l y} :
    (∀ᶠ i in U.f, T i ∈ D) → ∃ x ∈ D, Climate U f T x

def Fitting (U : UFrame I) (f : Face) (T : I → Terrain l y) : Prop :=
  ∃ D, FitBelt f D ∧ ∀ᶠ i in U.f, T i ∈ D

variable {f g : Face} {D : Set (Terrain l y)} {t : Terrain l y} {T : I → Terrain l y}
  {U : UFrame I} {V : UFrame J}

lemma Fits.mono (h : Fits f t) (s : g ⊆ f) : Fits g t where
  legal := h.legal.mono s
  openQ _ i := h.openQ _ (Finset.image_subset_image s i)
  dividedQ _ i := h.dividedQ _ (Finset.image_subset_image s i)

lemma FitBelt.belt (h : FitBelt f D) : Belt f D where
  legal _ i := (h.fits i).legal
  limit e := (h.limit e).imp fun _ => And.right

lemma FitBelt.mono (h : FitBelt f D) (s : g ⊆ f) : FitBelt g D where
  fits i := (h.fits i).mono s
  limit e := (h.limit e).imp fun _ => And.imp_right (·.mono s)

lemma Fits.singleton (h : Fits f t) : FitBelt f {t} where
  fits i := (Set.mem_singleton_iff.1 i).symm ▸ h
  limit e := ⟨_, rfl, h.legal.climate e⟩

lemma Fits.fitting (h : Fits f t) (e : ∀ᶠ i in U.f, T i = t) : Fitting U f T :=
  ⟨_, h.singleton, e⟩

lemma Fits.const (h : Fits f t) (U : UFrame I) : Fitting U f (fun _ => t) :=
  h.fitting (.of_forall fun _ => rfl)

namespace Fitting

lemma mono (h : Fitting U f T) (s : g ⊆ f) : Fitting U g T :=
  h.imp fun _ => And.imp_left (·.mono s)

lemma safe (h : Fitting U f T) : Safe U f T :=
  h.imp fun _ => And.imp_left FitBelt.belt

lemma fits (h : Fitting U f T) : ∀ᶠ i in U.f, Fits f (T i) := by
  obtain ⟨_, d, e⟩ := h
  exact e.mono fun _ => d.fits

lemma limit (h : Fitting U f T) : ∃ x, Fits f x ∧ Climate U f T x := by
  obtain ⟨_, d, e⟩ := h
  exact (d.limit e).imp fun _ => And.imp_left d.fits

lemma epoch (h : Fitting U f T) (E : U.Epoch) : ∀ᶠ i in U.f, Fitting (E.inn i) f T := by
  obtain ⟨_, d, e⟩ := h
  exact (E.eventually_iff.mp e).mono fun _ w => ⟨_, d, w⟩

lemma reindex (h : Fitting U f T) (r : V.Reindex U) : Fitting V f (T ∘ r) :=
  h.imp fun _ => And.imp_right r.tendsto.eventually

end Fitting

lemma climate_of_rows {J : I → Type} {V : ∀ i, UFrame (J i)} {R : (Σ i, J i) → Terrain l y}
    (c : ∀ᶠ i in U.f, Climate (V i) f (fun j => R ⟨i,j⟩) (T i))
    (flat : Climate (U.bind V) f R t) : Climate U f T t where
  toLegal := flat.toLegal
  venue s hs a d := by
    have e : ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, ((R ⟨i,j⟩).venue.tag s a).α -
        (t.venue.tag s a).α ∈ Tags.integralDepth p _ d := flat.venue s hs a d
    filter_upwards [c,e] with i ci ei
    obtain ⟨j,hj,gj⟩ := (ei.and (ci.venue s hs a d)).exists
    simpa only [sub_sub_sub_cancel_left] using sub_mem hj gj
  side a ha := by
    have e : ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, (R ⟨i,j⟩).side a = t.side a := flat.side a ha
    filter_upwards [c,e] with i ci ei
    obtain ⟨j,hj,gj⟩ := (ei.and (ci.side a ha)).exists
    exact gj.symm.trans hj
  colors a ha := by
    intro s hs
    obtain ⟨d,mem,cl,sub⟩ := exists_mem_nhds_isClosed_subset hs
    have e : ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, (R ⟨i,j⟩).colors a ∈ d :=
      flat.colors a ha mem
    exact (c.and e).mono fun i h => sub (cl.mem_of_tendsto (h.1.colors a ha) h.2)

private def hull (f : Face) (D : Set (Terrain l y)) : Set (Terrain l y) :=
  {x | Fits f x ∧ ∃ (I : Type) (U : UFrame I) (T : I → Terrain l y),
      (∀ᶠ i in U.f, T i ∈ D) ∧ Climate U f T x}

private lemma hull_good
    (limit : ∀ {I : Type} {U : UFrame I} {T : I → Terrain l y},
      (∀ᶠ i in U.f, T i ∈ D) → ∃ x, Fits f x ∧ Climate U f T x) :
    FitBelt f (hull f D) where
  fits h := h.1
  limit {I U T} e := by
    have picks (i : I) : ∃ (J : Type) (V : UFrame J) (R : J → Terrain l y),
        T i ∈ hull f D → (∀ᶠ j in V.f, R j ∈ D) ∧ Climate V f R (T i) := by
      by_cases h : T i ∈ hull f D
      · obtain ⟨J,V,R,w⟩ := h.2
        exact ⟨J,V,R,fun _ => w⟩
      · exact ⟨I,U,T,fun g => False.elim (h g)⟩
    choose J V R c using picks
    have d : ∀ᶠ ij in (U.bind V).f, R ij.1 ij.2 ∈ D :=
      show ∀ᶠ i in U.f, ∀ᶠ j in (V i).f, R i j ∈ D from
        e.mono fun i h => (c i h).1
    obtain ⟨x,hx,g⟩ := limit (U := U.bind V) (T := fun ij => R ij.1 ij.2) d
    exact ⟨x, ⟨hx, _, _, _, d, g⟩, climate_of_rows (e.mono fun i h => (c i h).2) g⟩

/-- Criterion not requiring the limit itself to belong to the belt. -/
lemma Fitting.of_limit
    (limit : ∀ {I : Type} {U : UFrame I} {T : I → Terrain l y},
      (∀ᶠ i in U.f, T i ∈ D) → ∃ x, Fits f x ∧ Climate U f T x)
    (mem : ∀ᶠ i in U.f, T i ∈ D ∧ Fits f (T i)) : Fitting U f T := by
  refine ⟨_, hull_good limit, mem.mono fun i h => ⟨h.2, _, U, (fun _ => T i),
    .of_forall (fun _ => h.1), h.2.legal.climate (.of_forall fun _ => rfl)⟩⟩

end Terrain
end OAI.NumberTheory.Langlands.LatticeModifications
