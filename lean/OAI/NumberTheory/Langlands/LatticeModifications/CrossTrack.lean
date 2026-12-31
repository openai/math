module

public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesTrack
public import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.PairCutBack

/-!
# Cross product of tracks
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac Topology
open Filter Depths

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)]
  [∀ i, LocalCore (C i)] {X Y Z : Aerial C} {v : Viewport U}
  {x : ℝ → X.Pic v} {y : ℝ → Y.Pic v}

lemma Track.film (hx : Track x) {p t} (ht : 0 ≤ t) (hp : p ≤ t) :
    X.Film v t (x p) := by
  rw [← hx.down p zero_le_one]
  refine Aerial.film_margin zero_lt_one ?_
  rw [hx.down _ zero_le_one]
  exact hx.trim ht hp

namespace Aerial.Pairing

open CategoryTheory.Langlands

variable [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))] (e : Pairing X Y Z)

def duo (x : ℝ → X.Pic v) (y : ℝ → Y.Pic v) (p) :=
  e.cross v (max p 0) (x p) (y p)

lemma duo_silence (hx : Track x) (hy : Track y) {p} (hp : p ≤ 0) :
    e.duo x y p = ⊥ := by
  rw [duo, hx.silence hp, e.bot_left (hy.film (le_max_right ..) (le_max_left ..))]

omit [∀ i, Subsingleton (Eval (C i))] in
lemma duo_nonneg {p} (hp : 0 ≤ p) : e.duo x y p = e.cross v p (x p) (y p) := by
  rw [duo, max_eq_left hp]

lemma duo_stretch (hx : Track x) (hy : Track y) {p h : ℝ} (hh : 0 ≤ h) (hp : p ≤ h) :
    e.duo x y p = e.cross v h (x p) (y h) := by
  rcases le_total p 0 with h0 | h0
  · rw [e.duo_silence hx hy h0, hx.silence h0, e.bot_left (hy.film hh le_rfl)]
  obtain ⟨d, hd, rfl⟩ := exists_nonneg_add_of_le hp
  rw [e.duo_nonneg h0, e.crop_right (hx.film h0 le_rfl) (hy.film hh le_rfl) h0 hd, hy.down _ hd]

lemma cross_duo (hx : Track x) (hy : Track y) {p q h : ℝ}
    (hh : 0 ≤ h) (hp : p ≤ h) (hq : q ≤ h) :
    e.cross v h (x p) (y q) = e.duo x y (p + q - h) := by
  have ey := hy.slide h (sub_nonneg.mpr hq)
  rw [sub_sub_cancel] at ey
  rw [← ey, e.lower_right (hx.film hh hp) (hy.film hh le_rfl),
    ← e.lower_left (hx.film hh hp) (hy.film hh le_rfl),
    hx.slide p (sub_nonneg.mpr hq), show p-(h-q)=p+q-h by ring,
    e.duo_stretch hx hy hh (show p+q-h ≤ h by linarith)]

lemma track_duo (hx : Track x) (hy : Track y) : Track (e.duo x y) where
  silence := e.duo_silence hx hy
  slide p t ht := by
    let h := max p 0
    have hh : 0 ≤ h := le_max_right ..
    have hp : p ≤ h := le_max_left ..
    rw [e.duo_stretch hx hy hh hp,
      ← e.lower_left (hx.film hh hp) (hy.film hh le_rfl),
      hx.slide p ht, e.duo_stretch hx hy hh ((sub_le_self _ ht).trans hp)]

lemma priced (hx : Track x) (hy : Track y)
    {a b} {p q h : ℝ} (hh : 0 ≤ h) (hp : p ≤ h)
    (ha : a ≤ x p) (hb : b ≤ y q) (fb : Y.Film v h b) :
    e.cross v h a b ≤ e.duo x y (p + q - h) := by
  refine (e.mono (hx.film hh hp) fb ha le_rfl).trans ?_
  rcases le_total q h with hq | hq
  · rw [← e.cross_duo hx hy hh hp hq]
    exact e.mono (hx.film hh hp) (hy.film hh hq) le_rfl hb
  obtain ⟨t, ht, rfl⟩ := exists_nonneg_add_of_le hq
  have lo := add_le_add_left hp t
  have hh' := add_nonneg hh ht
  rw [show p+(h+t)-h=p+t by ring, e.duo_stretch hx hy hh' lo,
    ← hx.down p ht, ← e.crop_left (hx.film hh' lo) fb hh ht]
  exact e.mono (hx.film hh' lo) (hy.film hh' le_rfl) le_rfl hb

end Aerial.Pairing

end OAI.NumberTheory.Langlands.LatticeModifications
