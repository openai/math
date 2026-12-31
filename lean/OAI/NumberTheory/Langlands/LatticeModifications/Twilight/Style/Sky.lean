module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Vesper
public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style.Fog
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Coil.Hue

/-!
# Legal and compact Near-Far geometry
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}


namespace Style

open ArithmeticShtukas.Dawnfold Coil

variable {f : Face} {x : Col → S.clock.Color}

lemma wind_eq (s : Style S) (p : Nat.Primes) (k) :
    s.wind p k = s.colors (Tag.F k (beta p)) := by
  by_cases hk : k = 0
  · subst k; funext i; cases i <;> simp [wind, colors]
  exact ite_eq_right hk

lemma synch_atTop (s : Style S) (p : Nat.Primes) (d) :
    ∀ᶠ k : ℤ in atTop, TagSynch d (s.wind p k) (s.fog p) := by
  filter_upwards [hue_tail p d] with k hk
  rintro (i|i)
  · rw [wind_eq, fog, colors, colors]
    split
    · exact hk
    · rw [sub_self]; exact zero_mem _
  · rw [wind_eq, fog, colors, colors, sub_self]; exact zero_mem _

variable {s : Style S}

namespace Ready
variable (h : s.Ready l)
include h

lemma legal (z) : ((s.nest l).cue z).Legal := by
  refine ⟨?_,Or.inl h.ordinary⟩
  have hf := h.neutral
  rintro (_|_)
  · exact hf
  · rw [QuakeShape.profile, s.a.arr_eq h.ordinary] at hf
    exact hf

lemma resolved (z) : ((s.nest l).cue z).Resolved := by
  obtain ⟨m,r⟩ := h.arranged
  exact ⟨_,false,s.J,m,.refl ..,r z⟩

variable (c : s.Clear p f x)
include c


private lemma fits_hue (k) :
    Terrain.Fits f (⟨x,fun _ => false, ⟨fun _ => s.colors (hue p k)⟩⟩ :
      Terrain l (fun _ => s.a)) := by
  refine ⟨⟨fun _ _ => h.legal _, ?_, c⟩,
    fun _ _ => Or.inl h.ordinary, fun _ _ => Or.inl h.ordinary⟩
  intro i _ j
  change ∃ q hq, s.colors (hue p k) j = Tag.standard p q hq
  obtain ⟨q,hq,he,_⟩ := (s.lit l).full
  cases j with
  | inl _ =>
    rw [colors]; split
    · exact hue_standard ..
    · exact ⟨_,hq,he⟩
  | inr _ => exact ⟨_,hq,he⟩

lemma fits_mist : Terrain.Fits f (s.mist l x) := h.fits_hue c none

lemma fits_lag (k) : Terrain.Fits f (s.lag l x k) := by
  unfold lag
  rw [wind_eq]
  exact h.fits_hue c (some k)

private lemma climate_of {I : Type} {U : UFrame I}
    {t : I → Terrain l (fun _ => s.a)}
    (mem : ∀ m, ∀ᶠ i in U.f, ∃ k, m ≤ k ∧ t i = s.lag l x k) :
    Terrain.Climate U f t (s.mist l x) where
  toLegal := (h.fits_mist c).legal
  venue _ _ a d := by
    obtain ⟨m,hm⟩ := eventually_atTop.mp (s.synch_atTop p d)
    filter_upwards [mem m] with i hi
    obtain ⟨k,hk,e⟩ := hi
    rw [e]
    exact hm k hk a
  side _ _ := (mem 0).mono fun _ ⟨_,_,e⟩ => by rw [e]
  colors _ _ := tendsto_const_nhds.congr' <| (mem 0).mono fun _ ⟨_,_,e⟩ => by
    beta_reduce
    rw [e]

lemma climate {I : Type} {U : UFrame I} {k : I → ℤ} (hk : Tendsto k U.f atTop) :
    Terrain.Climate U f (fun i => s.lag l x (k i)) (s.mist l x) :=
  h.climate_of c fun _ => (hk.eventually <| eventually_ge_atTop _).mono fun _ hi => ⟨_,hi,rfl⟩


lemma fitting {I : Type} {U : UFrame I} {k : I → ℤ} (hk : Tendsto k U.f atTop) :
    Terrain.Fitting U f (fun i => s.lag l x (k i)) := by
  refine Terrain.Fitting.of_limit (D := {t | ∃ n : ℤ, 0 ≤ n ∧ t = s.lag l x n}) ?_
    ((hk.eventually <| eventually_ge_atTop 0).mono fun _ hi => ⟨⟨_,hi,rfl⟩,h.fits_lag c _⟩)
  intro I U t mem
  by_cases he : ∃ n, ∀ᶠ i in U.f, t i = s.lag l x n
  · obtain ⟨n,hn⟩ := he
    have fits := h.fits_lag c n
    exact ⟨_, fits, fits.legal.climate hn⟩
  push Not at he
  refine ⟨_,h.fits_mist c,h.climate_of c ?_⟩
  intro m
  have ne (n : Set.Ico 0 m) : ∀ᶠ i in U.f, t i ≠ s.lag l x n :=
    he n
  filter_upwards [mem, eventually_all.mpr ne] with i hi hn
  obtain ⟨n,h0,e⟩ := hi
  exact ⟨n, not_lt.mp (fun lt => hn ⟨n,h0,lt⟩ e), e⟩

lemma sky : s.Sky l f x where
  near := h.fits_lag c 0
  lag := h.fits_lag c
  mist := h.fits_mist c
  climate := h.climate c (tendsto_id'.mpr night_late)
  shines := h.shines
  synch d := night_late (s.synch_atTop p d)

end Ready

end Style

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
