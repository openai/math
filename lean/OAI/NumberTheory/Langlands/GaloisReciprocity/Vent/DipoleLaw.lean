module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Dipole
public import OAI.Probability.Langlands.Cov.Secant
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Vent.Pair
import OAI.NumberTheory.Langlands.BlochKato.Cal.Stacking

/-!
# Gradient of a dipole probe, from singleton hot and cold circuits
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Vent

open Probability.Langlands

open BlochKato Probe Cal Cov _root_.Matrix EN Filter
open scoped RealInnerProductSpace

variable {m n : Type} [Fintype m] [Fintype n]

variable {I : Type} {q : Filter I} {G : I → Geo finiteKit}
    {W : I → Type} [∀ i, CommRing (W i)] [∀ i, Finite (W i)]
    {A : ∀ i, Matrix n m (W i)} {B : ∀ i, Matrix m n (W i)}
    {t : Probes (Words W m)} {b : ℝ}

lemma moderate_of_pair (hp : ∀ᶠ i in q, Pair (G i) (A i) (B i) (t i) b) :
    Moderate q G t where
  good := hp.mono fun _ hi => (hi.hot 0 le_rfl).right
  temp := ⟨b, hp.mono fun _ hi => hi.bound⟩
  bdd := ⟨_, hp.mono fun _ hi => hi.cost.le⟩

variable [DecidableEq m] [Unique n]
    {κ : Type} {E : κ → Type} {F : Circuit q W E} {album : Album W E}
    {S : Stack E m} {T U : Stack E n}

theorem dipole_deriv [q.NeBot] (ht : TangentLaw m)
    (hj : JLaw q G 1 (album.j S)) (hr : WordRate q G 1 W)
    (hf : album.Fulfills F)
    {x y : m → ℂ} {c d : ℂ}
    (hc : c ≠ 0) (hd : d ≠ 0)
    (hx : star x ⬝ᵥ x = 1) (hy : star y ⬝ᵥ y = 1) (hxy : star x ⬝ᵥ y = 0)
    (ha : F S T A (replicateRow n (c • star x)))
    (hb : F U S B (replicateCol n (d • y)))
    (hn : 0 ≤ b) (hp : ∀ᶠ i in q, Pair (G i) (A i) (B i) (t i) b)
    {w : Herm m} (hw : w = b • (dyad x - dyad y))
    (hw' : ‖w‖ = b * Real.sqrt 2) (v) :
    HasDerivAt (fun s : ℝ => album.j S t (exp (-(s • v)))) ⟪w,v⟫ 0 := by
  have hm := moderate_of_pair hp
  apply sat_deriv ht (concave_ray (hj.concave hm)) (hj.origin hm)
  · have : Lip ‖w‖ (album.j S t - album.j S 0) := by
      refine hj.lip hm Moderate.zero ?_
      filter_upwards [hp] with i hi
      simpa [hw'] using hi.cost.le
    rwa [hj.zero, sub_zero] at this
  intro s hs
  have hA := hp.mono fun _ hi => hi.onA
  have hB := hp.mono fun _ hi => hi.intoB
  have hM := single_on n (isUnit_iff_ne_zero.mpr hc) hx
  have hN := single_into n (isUnit_iff_ne_zero.mpr hd) hy
  have h := paired_support (hf.hot ha hA hM) (hf.cold hb hB hN)
    hj hr hA hB hM hN (single_zero n _ _ hxy) hm (b := b) (c := b)
    (fun a ha => by rw [mul_one]; exact hp.mono fun _ hi => hi.hot a ha)
    (fun a ha => by rw [mul_one]; exact hp.mono fun _ hi => hi.cold a ha)
    (mul_nonneg hs hn)
  rw [single_proj n hc hx, single_proj_col n hd hy, mul_smul, ← hw] at h
  convert h using 1
  rw [hw', mul_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  ring

end OAI.NumberTheory.Langlands.GaloisReciprocity.Vent
