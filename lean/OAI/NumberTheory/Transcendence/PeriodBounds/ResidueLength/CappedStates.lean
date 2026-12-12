module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus

/-!
# Exact recentering on capped states — interface

*Arithmetic estimates* §H2, §K2. At fixed digit and scale. `A` describes old
registers (bottom −∞). `Glow A` describes the *young* registers
(bottom zero) in the mixed system and the exact recentering of
capped states onto young registers (`record`), with the
change-of-law estimate. Here are the laws and some corollaries;
the concrete construction and extension to spectators and to
non-capped states are elsewhere.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

variable [Digit]

structure Glow (A : Arena) where
  S : Type → Type 1
  [metric : ∀ X, MetricSpace (S X)]
  [complete : ∀ X, CompleteSpace (S X)]
  [space : ∀ X, Space (S X)]
  [wSpace : ∀ X, WSpace (S X)]
  [disk : ∀ X, DiskSpace (S X)]
  [wires : Wires S]
  [rig : IsometricGates S]
  [nice : Nice S]
  [wet : PreservesInterpolation S]
  alphabet {X : Type} (x : S X) : Alphabet X

  /-- Young template [0,t]. Specified for nonnegative t. -/
  tile (X : Type) [Alphabet X] (t : ℝ) : S X
  run_tile {X Y : Type} [Alphabet X] [Alphabet Y]
      (e : X ≃ Y) {t : ℝ} (ht : 0 ≤ t) : run e (tile X t) = tile Y t

  /-- Specified on states capped in [0,T] for any T. -/
  record {X : Type} [Alphabet X] [AddCommGroup X] : A X → S X
  dist_record {X : Type} [Alphabet X] [AddCommGroup X]
      {T : ℝ} {x y : A X} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    dist (record x) (record y) = dist x y
  record_pack {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
      {T : ℝ} {x : A X} {y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y) :
    record (x ⊠ y) = record x ⊠ record y
  record_anchor (X : Type) [Alphabet X] [AddCommGroup X] {t : ℝ} (ht : 0 ≤ t) :
    record (A.anchor X t) = tile X t
  record_wCenter {X : Type} [Alphabet X] [AddCommGroup X]
      {T : ℝ} (f : C(Circle, A X)) (hf : ∀ z, Caps 0 T (f z))
      (g : C(Circle, S X)) (hg : ∀ z, record (f z) = g z) :
    record (wCenter f) = wCenter g
  run_estimate {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y]
      {T : ℝ} {x : A X} {y : A Y} (hx : Caps 0 T x) (hy : Caps 0 T y) (f : X ≃ Y) :
    dist (run f (record x)) (record y) ≤
      dist (run f x) y + 2*T*√(width ↥(Set.range fun p : X × X => f (p.1+p.2)-f p.1-f p.2))

variable {A : Arena}

instance : CoeFun (Glow A) (fun _ => Type → Type 1) := ⟨Glow.S⟩

namespace Glow

attribute [instance] Glow.metric Glow.complete Glow.space Glow.wSpace Glow.disk Glow.wires
  Glow.rig Glow.nice Glow.wet

variable (G : Glow A)
  {X Y : Type} [Alphabet X] [Alphabet Y] [AddCommGroup X] [AddCommGroup Y] {T : ℝ}

theorem continuousOn_record (T : ℝ) : ContinuousOn G.record {x : A X | Caps 0 T x} := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  apply Isometry.continuous
  exact Isometry.of_dist_eq fun x y => G.dist_record x.property y.property

theorem record_run [Arena.Facts] {x : A X} (hx : Caps 0 T x) (e : X ≃+ Y) :
    G.record (run e.toEquiv x) = run e.toEquiv (G.record x) := by
  have h := G.run_estimate hx (hx.run e) e.toEquiv
  apply Eq.symm
  simpa [map_add, width, sub_sub, Set.range_const] using h

theorem record_chord [Arena.Facts] {x y : A X} (hx : Caps 0 T x) (hy : Caps 0 T y) (t : I) :
    G.record (chord x y t) = chord (G.record x) (G.record y) t := by
  apply eq_chord
  · rw [G.dist_record hx hy, G.dist_record (hx.chord hy t) hx, dist_chord_left]
  · rw [G.dist_record hx hy, G.dist_record (hx.chord hy t) hy, dist_chord_right]

theorem wholo_record {s : Set ℂ} {f : ℂ → A X} (hf : WHolo f s)
    (hc : ∀ z ∈ s, Caps 0 T (f z)) : WHolo (fun z => G.record (f z)) s where
  continuousOn := (G.continuousOn_record T).comp hf.continuousOn fun z hz => hc z hz
  center φ hφ hs u hu := by
    have hcirc (z : Circle) : (z : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
    let l : C(Circle, A X) := ⟨fun z => f (φ z),
      (hf.continuousOn.comp hφ.1 hs).comp_continuous continuous_subtype_val hcirc⟩
    rw [← hf.center φ hφ hs l (fun _ => rfl),
      G.record_wCenter l (fun z => hc _ (hs (hcirc z))) u (fun z => (hu z).symm)]

variable [Arena.Facts]

theorem record_lower {x : A X} {t : ℝ} (ht : 0 ≤ t) (hx : Caps t T x) :
    run (shear id) (G.record x ⊠ G.tile X t) = G.record x ⊠ G.tile X t := by
  let f : X × X ≃+ X × X := { shear id with
    map_add' := by intros; ext <;> simp [add_sub_add_comm] }
  have hc := hx.mono ht le_rfl
  have ha : Caps 0 T (A.anchor X t) := caps_anchor A ht hx.ordered
  rw [← G.record_anchor X ht, ← G.record_pack hc ha]
  exact (G.record_run (hc.pack ha) f).symm.trans (congrArg _ (hx.lower _))

theorem record_upper {x : A X} (hx : Caps 0 T x) :
    run (shear id) (G.tile X T ⊠ G.record x) = G.tile X T ⊠ G.record x := by
  let f : X × X ≃+ X × X := { shear id with
    map_add' := by intros; ext <;> simp [add_sub_add_comm] }
  have ha : Caps 0 T (A.anchor X T) := caps_anchor A hx.ordered le_rfl
  rw [← G.record_anchor X hx.ordered, ← G.record_pack ha hx]
  exact (G.record_run (ha.pack hx) f).symm.trans (congrArg _ (hx.upper _))

theorem tile_prod (X Y : Type) [Alphabet X] [Alphabet Y] {t : ℝ} (ht : 0 ≤ t) :
    G.tile (X × Y) t = G.tile X t ⊠ G.tile Y t := by
  let := groupFor X
  let := groupFor Y
  rw [← G.record_anchor _ ht, ← G.record_anchor X ht, ← G.record_anchor Y ht, A.anchor_prod]
  exact G.record_pack (caps_anchor A ht le_rfl) (caps_anchor A ht le_rfl)

theorem dist_tile (X : Type) [Alphabet X] {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (G.tile X s) (G.tile X t) = dist s t * √(width X) := by
  let := groupFor X
  rw [← G.record_anchor X hs, ← G.record_anchor X ht,
    G.dist_record (caps_anchor A hs (le_max_left s t)) (caps_anchor A ht (le_max_right s t)),
    A.dist_anchor]

end Glow
end OAI.NumberTheory.Transcendence.PeriodBounds
