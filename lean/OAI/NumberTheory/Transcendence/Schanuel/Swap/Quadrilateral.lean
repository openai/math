module

public import OAI.NumberTheory.Transcendence.Schanuel.Swap.Ideal
public import OAI.NumberTheory.Transcendence.Schanuel.StateSpace.TailBounds
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Permutation

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.Swap
open CAT
open scoped unitInterval

section
variable {X : Type*} [MetricSpace X] [Space X]

/-- Recover `p` from the operator `g` and the lamp ray `b`. Here
`o` is the origin, `e` is the external reading (one unit out on that
ray), `t` is small so `b` is far out, and `p` itself includes the
external reading.

Pins the error to (1) any excess of the seed's squared distance over
the lamp's; (2) t² times lamp squared distance; (3) a *polarization*,
ideally tiny by weak calibration of p. -/
theorem recover_sq (p o e b : X) (t : I)
    (g : X → X) (hg : Isometry g) (hgo : g o = o)
    (he : e = chord o b t)
    (prod : dist p b ^ 2 = dist p e ^ 2 + dist e b ^ 2)
    (diag : 2 * dist e o ^ 2 ≤ dist e (g e) ^ 2) :
    dist p (chord (g e) b t) ^ 2 ≤
      (dist p e ^ 2 - dist e o ^ 2) + (t : ℝ)^2 * dist e o ^ 2 +
      2 * (1 - (t : ℝ)) * cross p (g p) o (g e) := by
  refine (cn _ _ _ _).trans ?_
  have aux (z : X) : dist (g z) o = dist z o :=
    (congrArg (dist (g z)) hgo.symm).trans (hg.dist_eq z o)
  have inequality := cn o b t (g e)
  rw [← he, dist_comm _ e, aux] at inequality
  rw [prod, cross, aux, hg.dist_eq]
  subst e
  simp only [dist_chord_left, dist_chord_right] at inequality diag ⊢
  have t' := unitInterval.one_minus_nonneg t
  linear_combination (1 - (t : ℝ)) * (inequality + diag)

end

open Circuit Presentation Filter
open scoped Topology Kronecker Matrix.Norms.L2Operator

variable {ι : Type} {w : ThermalScale ι} (E : ThermalSystem w)
    (M X H L : ThermalReg w) (e : ∀ i, (H i × L i) ≃ X i)

/-- Dot: lamp plus ancillas, principal point to which we apply the
arithmetic operator. -/
def dot (s : ℝ) : E (M ◇ X ◇ X) :=
  E.cold M ⊠ bulb E X H L e s ⊠ E.cold X

lemma dot_zero : dot E M X H L e 0 = E.cold _ := by
  rw [dot, bulb_zero, E.pack_cold, E.pack_cold]

lemma chord_dot (h : H.Warm) {s : ℝ} (hs : 0 ≤ s) (t : I) :
    chord (E.cold _) (dot E M X H L e s) t = dot E M X H L e (t*s) := by
  rw [dot, dot, ← chord_bulb E X H L e h hs]
  symm
  rw [(isometry_pack_right (E.cold X)).map_chord, (isometry_pack_left (E.cold M)).map_chord,
    E.pack_cold, E.pack_cold]

/-- Splitting into two copies of X, a lamp in the first permits
permutations of the second (cold) register controlled on all of
the first, not just the heated part. -/
private lemma bulb_ctrl (h : H.Warm) (l : L.Warm) {s : ℝ} (hs : 0 ≤ s)
    (p : ∀ i, Equiv.Perm (X i × X i)) (hp : ∀ i z, (p i z).1 = z.1) :
    run (MatrixIso.perm p) (bulb E X H L e s ⊠ E.cold X) = bulb E X H L e s ⊠ E.cold X := by
  let d (i) : (X i × X i) ≃ (H i × (L i × X i)) :=
    ((e i).symm.prodCongr (Equiv.refl _)).trans (Equiv.prodAssoc _ _ _)
  let q (i) := ((d i).symm.trans (p i)).trans (d i)
  have hq (i) (z) : (q i z).1 = z.1 := by
    obtain ⟨y,rfl⟩ := (d i).surjective z
    change ((d i) (p i ((d i).symm (d i y)))).1 = (d i y).1
    rw [Equiv.symm_apply_apply]
    exact congrArg (fun x => ((e i).symm x).1) (hp i y)
  let D : X ◇ X ⇝ H ◇ L ◇ X := invG (MatrixIso.perm e) ⨷ idG ⨟ assocG
  have hsq : MatrixIso.perm p ⨟ D = D ⨟ MatrixIso.perm q := by
    dsimp only [D]
    door!
    intro i z
    change d i (p i z) = d i (p i ((d i).symm (d i z)))
    rw [Equiv.symm_apply_apply]
  apply run_injective D
  rw [← run_seq, hsq, run_seq, bulb]
  dsimp only [D]
  rw [run_seq, run_par, run_inv, run_id, run_assoc, E.pack_cold]
  rw [← E.ghz_zero]
  have hX : X.Warm := (h.pair l).equiv e
  exact E.ghz_ctrl (X := H) (Y := L ◇ X) q hq h (l.pair hX) le_rfl le_rfl hs

private lemma diag (h : H.Warm) (l : L.Warm) {s : ℝ} (hs : 0 ≤ s)
    (p : ∀ i, Equiv.Perm (X i × X i))
    (hp : ∀ i, Function.Bijective (fun z => (z.1, (p i z).1))) :
    dist (dot E M X H L e s)
       (run (idG ⨷ MatrixIso.perm p) (dot E M X H L e s)) ^ 2 =
      2 * dist (dot E M X H L e s) (E.cold _) ^ 2 := by
  -- r fixes input and swaps output of p back to RHS lamp.
  let a (i) := Equiv.ofBijective _ (hp i)
  let r (i) := ((p i).symm.trans (a i)).trans (Equiv.prodComm _ _)
  have hr (i) (z) : (r i z).1 = z.1 := by
    change (p i ((p i).symm z)).1 = _
    exact congrArg Prod.fst ((p i).apply_symm_apply z)
  let R : X ◇ X ⇝ X ◇ X := MatrixIso.perm r
  have he : MatrixIso.perm (X := X ◇ X) p ⨟ R = MatrixIso.perm a ⨟ swapG := by
    dsimp only [R]
    door!
    intro i z
    change (a i ((p i).symm (p i z))).swap = (a i z).swap
    rw [Equiv.symm_apply_apply]
  rw [dot, run_par, run_id, ← E.pack_cold M, ← E.pack_cold X X, dist_pack_left, dist_pack_left]
  rw [← dist_run R, ← run_seq, he, run_seq,
    bulb_ctrl E X H L e h l hs a (fun _ _ => rfl),
    run_swap, show run R _ = _ from bulb_ctrl E X H L e h l hs r hr, sq_pack, dist_pack_right]
  rw [two_mul, dist_comm (E.cold X)]

variable [E.Buffered]

private lemma liquid_dot (h : H.Warm) {s : ℝ} (hs : 0 ≤ s) :
    VanishingTail (E.cold _) (dot E M X H L e s) := by
  rw [dot, bulb, ← E.pack_cold M, ← E.pack_cold X X, liquid_pack_iff, liquid_pack_iff]
  refine ⟨.refl _, ?_, .refl _⟩
  rw [← E.run_cold (X := H ◇ L) e, ← E.pack_cold, liquid_run_iff, liquid_pack_iff]
  refine ⟨?_, .refl _⟩
  rw [← E.ghz_zero]
  apply liquid_of_exists
  intro ε hε
  let d := dist (E.ghz H 0 0) (E.ghz H 0 s)
  let r := (100 * d^2 + 1) / ε
  have hr : 0 < r := by unfold r; positivity
  refine ⟨r, le_of_mul_le_mul_left ?_ hr⟩
  refine (ThermalSystem.Buffered.tailNorm_ghz (E := E) h le_rfl hs r).trans ?_
  rw [show r * ε = 100*d^2+1 from div_mul_cancel₀ _ hε.ne']
  exact le_add_of_nonneg_right zero_le_one

private lemma run_near {A : ThermalReg w} (d u : A ⇝ A) {r : ℝ} (hr : 0 < r)
    (hu : ∀ i, ‖u.back i‖ ≤ 1)
    (h : ∀ᶠ i in w.U, ‖d.mat i - u.mat i‖ ≤ Real.exp (-3*r / w.temp i)) (x : E A) :
    dist (run d x) (run u x) ≤ 2 * tailNorm (E.cold _) x r := by
  rw [← dist_run (invG u), run_inv, ← run_seq]
  refine ThermalSystem.Buffered.dist_run_close _ hr ?_ x
  filter_upwards [h] with i hi
  rw [← u.backward i, ← mul_sub]
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) (hu i)).trans hi)

/-- Unpack the ideal permutation comparison on states. -/
private lemma unpack (g : M ◇ X ◇ X ⇝ M ◇ X ◇ X) (hg : Ideal M X g) :
    ∃ r : ℝ, 0 < r ∧ ∃ p : ∀ i, Equiv.Perm (X i × X i),
      (∀ i, Function.Bijective (fun z => (z.1, (p i z).1))) ∧
      ∀ x : E (M ◇ X ◇ X),
        dist (run g x) (run (idG ⨷ MatrixIso.perm p) x) ≤ 2 * tailNorm (E.cold _) x r := by
  obtain ⟨c,hc,h⟩ := hg
  have choice (i : ι) (ok : Equiv.Perm (X i × X i) → Prop) :
      ∃ p : Equiv.Perm (X i × X i), Function.Bijective (fun z => (z.1, (p z).1)) ∧
      ((∃ q : Equiv.Perm (X i × X i), Function.Bijective (fun z => (z.1, (q z).1)) ∧ ok q)
        → ok p) := by
    by_cases h : ∃ q : Equiv.Perm (X i × X i), Function.Bijective (fun z => (z.1, (q z).1)) ∧ ok q
    · obtain ⟨q,hq,eq⟩ := h
      exact ⟨q,hq,fun _ => eq⟩
    · exact ⟨Equiv.prodComm _ _, Function.bijective_id, fun h' => (h h').elim⟩
  choose p hp pe using fun i => choice i (fun p =>
    ‖g.mat i - ((1 : Matrix (M i) (M i) ℂ) ⊗ₖ p.pmat ℂ)‖ ≤ Real.exp (-c / w.temp i))
  refine ⟨c/3, by positivity, p, hp, fun x => run_near E _ _ (by positivity) ?_ ?_ x⟩
  · intro i
    rw [MatrixIso.perm_idG, MatrixIso.perm_par]
    exact Equiv.norm_pmat_le _
  · filter_upwards [h] with i hi
    rw [show -3 * (c/3) = -c by ring]
    exact pe i hi

lemma run_cold (g : M ◇ X ◇ X ⇝ M ◇ X ◇ X) (hg : Ideal M X g) :
    run g (E.cold _) = E.cold _ := by
  obtain ⟨r,_,p,_,h⟩ := unpack E M X g hg
  specialize h (E.cold _)
  rw [tailNorm_self, mul_zero, MatrixIso.perm_idG, MatrixIso.perm_par, E.run_cold] at h
  exact dist_le_zero.mp h

private lemma displacement_aux {A : ThermalReg w} (g u : A ⇝ A) (x : E A) {r : ℝ} (hr : 0 < r)
    (hx : VanishingTail (E.cold A) x)
    (hg : run g (E.cold A) = E.cold A)
    (near : ∀ y : E A, dist (run g y) (run u y) ≤ 2 * tailNorm (E.cold _) y r)
    (dg : ∀ t : I, let y := chord (E.cold A) x t
      dist y (run u y) ^ 2 = 2 * dist y (E.cold A) ^ 2) :
    2 * dist x (E.cold A) ^ 2 ≤ dist x (run g x) ^ 2 := by
  -- Compare germs along the ray to x: the ratio at any radius bounds
  -- the initial ratio, where near and the diagonal give √2.
  rw [dist_comm x]
  unfold VanishingTail at hx
  have lim :
      Tendsto (fun s => (dist x (run g x) + 2 * tailNorm (E.cold _) x s)^2) atTop
        (𝓝 (dist x (run g x) ^ 2)) := by
    simpa using ((hx.const_mul 2).const_add (dist x (run g x))).pow 2
  refine ge_of_tendsto lim ?_
  filter_upwards [eventually_ge_atTop r] with s hs
  have sp : 0 < s := hr.trans_le hs
  let t : I := ⟨r/s, ⟨by positivity, div_le_one_of_le₀ hs sp.le⟩⟩
  have tp : 0 < (t : ℝ) := div_pos hr sp
  let y := chord (E.cold A) x t
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos tp)
  rw [mul_left_comm _ 2, ← mul_pow, ← dist_chord_left, ← dg t, ← mul_pow]
  refine pow_le_pow_left₀ dist_nonneg ?_ _
  rw [mul_add, mul_left_comm (t : ℝ) 2]
  refine (dist_triangle _ (run g y) _).trans (add_le_add ?_ ?_)
  · dsimp only [y]
    rw [(isometry_run g).map_chord, hg]
    exact dist_chord_tip _ _ _ _
  · rw [← tailNorm_chord, show (t : ℝ) * s = r from div_mul_cancel₀ _ sp.ne']
    exact near y

lemma displacement_lower (g : M ◇ X ◇ X ⇝ M ◇ X ◇ X) (hg : Ideal M X g)
    (h : H.Warm) (l : L.Warm) {s : ℝ} (hs : 0 ≤ s) :
    2 * dist (dot E M X H L e s) (E.cold _) ^ 2 ≤
      dist (dot E M X H L e s) (run g (dot E M X H L e s)) ^ 2 := by
  obtain ⟨r,hr,p,hp,near⟩ := unpack E M X g hg
  refine displacement_aux E _ _ _ hr (liquid_dot E M X H L e h hs)
    (run_cold E M X g hg) near ?_
  intro t
  dsimp only
  rw [chord_dot E M X H L e h hs]
  exact diag E M X H L e h l (mul_nonneg t.2.1 hs) p hp

end OAI.NumberTheory.Transcendence.Schanuel.Swap
