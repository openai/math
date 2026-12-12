module

public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Criterion
import OAI.NumberTheory.Transcendence.Schanuel.Swap.Quadrilateral

/-!
# Recovery by a short chord

For a fixed tolerance, the same operator and chord parameter `t` apply
to every phase. We scale the temperature of the reference state by `1/t`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

open Circuit Presentation Filter Calibration Pairing
open scoped Topology

private lemma choose_tol {ε : ℝ} (hε : 0 < ε) (C : ℝ) :
    ∃ t : I, 0 < (t : ℝ) ∧
      t + (t : ℝ)^2 * C^2 + 2 * (1 - (t : ℝ)) * (t * C) ≤ ε^2 := by
  let f (t : ℝ) := t + t^2 * C^2 + 2 * (1 - t) * (t * C)
  have f0 : f 0 < ε^2 := by simpa [f] using pow_pos hε 2
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ ε^2 :=
    ((show Continuous f by unfold f; fun_prop).continuousWithinAt).eventually (ge_mem_nhds f0)
  obtain ⟨t,ht,h₁,h₂⟩ := (he.and (Ioc_mem_nhdsGT zero_lt_one)).exists
  exact ⟨⟨t,h₁.le,h₂⟩, h₁, ht⟩

private lemma estimate {X : Type*} [MetricSpace X] [Space X]
    (p o e b : X) (t : I) (g : X → X) {C ε : ℝ} (hε : 0 < ε)
    (ht : (t : ℝ) + (t : ℝ)^2 * C^2 + 2 * (1 - (t : ℝ)) * (t * C) ≤ ε^2)
    (hg : Isometry g) (hgo : g o = o)
    (he : e = chord o b t)
    (prod : dist p b ^ 2 = dist p e ^ 2 + dist e b ^ 2)
    (diag : 2 * dist e o ^ 2 ≤ dist e (g e) ^ 2)
    (lenP : dist p e ^ 2 ≤ dist e o ^ 2 + (t : ℝ)) (lenE : dist e o ≤ C)
    (displ : dist (g p) p ≤ t) :
    dist p (chord (g e) b t) ≤ ε := by
  refine le_of_sq_le_sq ((recover_sq p o e b t g hg hgo he prod diag).trans ?_) hε.le
  refine le_trans ?_ ht
  refine add_le_add (add_le_add (sub_le_iff_le_add'.mpr lenP)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg lenE _) (sq_nonneg _)))
    (mul_le_mul_of_nonneg_left ((cross_le ..).trans ?_)
      (mul_nonneg (by norm_num) (sub_nonneg.mpr t.2.2)))
  have ho : dist o (g e) ≤ C := by rw [← hgo, hg.dist_eq, dist_comm]; exact lenE
  rw [dist_comm p]
  exact mul_le_mul displ ho dist_nonneg t.2.1

section

variable {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w) [E.Buffered]
    (M X H L : ThermalReg w) (e : ∀ i, (H i × L i) ≃ X i)

local notation "O" => StateLimit.cold E
private abbrev read (s : ℝ) := StateLimit.pure E (bulb E X H L e s)
local notation "lamp" => read E X H L e

omit [E.Buffered] in
private lemma pure_dot (s : ℝ) :
    O M ⊠ lamp s ⊠ O X = StateLimit.pure E (dot E M X H L e s) := by
  rw [dot, StateLimit.pure_pack, StateLimit.pure_pack]
  rfl

omit [E.Buffered] in
private lemma len (s : ℝ) :
    dist (O M ⊠ lamp s ⊠ O X) (O _) = dist (lamp s) (O X) := by
  rw [← StateLimit.pack_cold E M, ← StateLimit.pack_cold E X, dist_pack_left, dist_pack_right]

private lemma phase (x : StateLimit E X) (d : M ◇ X ◇ X ⇝ M ◇ X ◇ X)
    {t : I} {C ε : ℝ} (hε : 0 < ε) (ht : 0 < (t : ℝ))
    (tol : (t : ℝ) + (t : ℝ)^2 * C^2 + 2 * (1 - (t : ℝ)) * (t * C) ≤ ε^2)
    (hh : H.Warm) (hl : L.Warm) {s : ℝ} (hs : 0 ≤ s)
    (id : Ideal M X d)
    (lenP : dist x (O X) ^ 2 ≤ dist (lamp s) (O X) ^ 2 + (t : ℝ))
    (lenE : dist (lamp s) (O X) ≤ C)
    (displ : dist (run d (O M ⊠ lamp s ⊠ x)) (O M ⊠ lamp s ⊠ x) ≤ t) :
    dist (O M ⊠ lamp s ⊠ x)
      (chord (run d (O M ⊠ lamp s ⊠ O X)) (O M ⊠ lamp (s/t) ⊠ O X) t) ≤ ε := by
  refine estimate _ (O _) _ _ _ _ hε tol (isometry_run d) ?_ ?_ ?_ ?_ ?_ ?_ displ
  · rw [StateLimit.cold, ← StateLimit.pure_run, run_cold E M X d id]
  · rw [pure_dot, pure_dot, StateLimit.cold, ← (StateLimit.isometry_pure E).map_chord,
      chord_dot E M X H L e hh (div_nonneg hs ht.le), mul_div_cancel₀ _ ht.ne']
  · rw [dist_pack_left, dist_pack_left, dist_pack_left, dist_pack_left, dist_pack_right,
      sq_pack, add_comm]
  · rw [pure_dot, StateLimit.cold, ← StateLimit.pure_run, StateLimit.dist_pure, StateLimit.dist_pure]
    exact displacement_lower E M X H L e d id hh hl hs
  · rw [len, dist_pack_left, dist_pack_left]
    exact lenP
  · rw [len]
    exact lenE

end

variable {p : Plan} {f : SelectedScales p} {w : Waist p} {E : StateFamily f} {X : Rack}

private lemma peel (H : ClosedPairs f w E) (x : Family f E X)
    (h : ∀ ε : ℝ, 0 < ε →
      ∃ (Y : Rack) (y : Family f E Y) (z : Family f E (Y.prod X)),
        H.admissiblePair (Y.prod X) z ∧ Close ε (y.pack x) z) :
    H.admissiblePair X x := by
  apply H.excise
  intro ε hε
  obtain ⟨Y,y,z,hz,c⟩ := h ε hε
  let e : Pairing.Perm (Y.prod X) (X.prod Y) := fun _ _ => Equiv.prodComm _ _
  refine ⟨Y,y,_,H.perm e hz,?_⟩
  filter_upwards [c] with i h s θ
  change dist (x i s θ ⊠ y i s θ) (run swapG (z i s θ)) ≤ ε
  rw [← run_swap, dist_run]
  exact h s θ

private def amplify (L : Lamp X) (t : I) : Lamp X :=
  { L with temp := fun n => L.temp n / t }

private lemma amplify_valid {L : Lamp X} (h : L.Valid p) {t : I} (ht : 0 < (t : ℝ)) :
    (amplify L t).Valid p := by
  obtain ⟨C,b⟩ := h.small
  refine ⟨h.sized, h.dy_hi, h.dy_lo, C/t, b.mono fun n a => ?_⟩
  rw [div_mul_eq_mul_div]
  exact ⟨div_nonneg a.1 ht.le, div_le_div_of_nonneg_right a.2 ht.le⟩

public theorem RecoveryCriterion.of_estimates : RecoveryCriterion where
  recover {p f w E} _ {X L x} h H := by
    let y := L.family f E
    suffices hy : H.admissiblePair _ (y.pack x) from
      peel H x fun _ hε => ⟨X,y,_,hy,(Close.zero _).weaken hε.le⟩
    apply peel
    intro ε hε
    obtain ⟨C,b⟩ := h.valid.bounded
    obtain ⟨t,ht,tol⟩ := choose_tol hε C
    obtain ⟨M,d,m,r,action⟩ := h.swap t ht
    have hm := H.cold m
    have hc := H.cold h.valid.sized
    have h₁ := H.pack hm (H.pack (h.valid.admissiblePair H) hc)
    have h₂ := H.pack hm (H.pack ((amplify_valid h.valid ht).admissiblePair H) hc)
    refine ⟨M, .cold f E M, _, H.chord (H.run r h₁) h₂ t, ?_⟩
    filter_upwards [f.eventually h.valid.ready, f.eventually b, h.length t ht, action]
      with i ready b lenP act s θ
    exact phase (E i s) (M.post p (f.n i)) (X.post p (f.n i))
      (L.hi.post p (f.n i)) (L.lo.post p (f.n i)) (L.perm (f.n i)) (x i s θ) (d i s θ)
      hε ht tol ready.1 ready.2.1 ready.2.2 (act s θ).1 (lenP s θ) (b _) (act s θ).2

end OAI.NumberTheory.Transcendence.Schanuel.Swap
