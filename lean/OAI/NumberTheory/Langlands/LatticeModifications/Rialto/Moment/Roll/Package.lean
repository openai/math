module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Pattern
public import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Roll.Transfer
public import OAI.NumberTheory.Langlands.LatticeModifications.Ribbon.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment.Diagonal

/-!
# Transfer of packages

An interface between the general geometric two-clip identity and
the desired shape of the moment & WP calculations.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment

open MvPolynomial

variable {ι : Type} [Finite ι]

namespace Roll

variable {I R : Type*} [CommRing R] [Algebra ℝ R] [Fintype I] (c : Roll ι I R)
variable {P : Pattern ι} {n e : ℕ} {t : ℝ} (F : StencilForm n (Width ι))

lemma Bridge.marked_pair (hP : P.Sound n) (h : c.Bridge t P.m 0 P.north P.east)
    (K : ℝ)
    (priced : ∀ ls : List (Width ι), ls.length = n →
      c.total c.u (c.bare (ls.map line).prod) = K * F.table ls)
    {ls : List (Width ι)} (hlen : ls.length = n) :
    c.total c.d (c.mark (ls.map line).prod) = K * (P.form F).table ls := by
  have priced' (p : Plane ι) (hp : IsHomogeneous p n) :
      c.total c.u (c.bare p) = K * pair F p := by
    refine list_induction hp ?_ ?_ ?_ ?_
    · simp
    · intro p q _ _ ih jh; simp [ih, jh, mul_add]
    · intro s p _ ih; simp [ih]; ring
    · intro ls len; rw [pair_axes, ← priced]
      · simp [List.map_map, Function.comp_def, line_axis]
      · simpa
  have hl := homogeneous_lines ls
  rw [hlen] at hl
  rw [Pattern.table_form hP, ← priced' (revolve P.m P.north P.east _)
    (revolve_homogeneous hP.upright_north hP.upright_east hl)]
  simpa using h.transfer id 1 rfl (by simp)
    (show n + 0 = 2 * P.m + 0 from by rw [hP.dim]) hl

variable {κ : Type*} [Fintype κ]
variable (num : κ → ℕ) (speed : κ → ℝ) (dir : κ → Width ι) (j : ℝ)

open Finset

private def lace : (ℕ → Plane ι) →ₗ[ℝ] ℝ := by
  classical
  exact {
    toFun := fun p =>
      Vol.expansion num n speed (fun r a =>
        ((r.factorial : ℝ)⁻¹ * ∏ i, Ribbon.tooth (num i) (a i)) *
        pair F (p r * ((Ribbon.slots dir a).map line).prod)) j
    map_add' := by intros; simp [Vol.expansion, add_mul, mul_add, sum_add_distrib]
    map_smul' := by
      intro s p
      simp [Vol.expansion, mul_sum, mul_left_comm] }

private lemma lace_powers (x : Width ι) :
    lace F num speed dir j (fun k => line x ^ k) =
      Ribbon.charge num speed dir F x j := by
  simp only [lace, LinearMap.coe_mk, AddHom.coe_mk, Ribbon.charge, Vol.expansion, Ribbon.moment,
    ← pair_lines, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate]

private lemma lace_congr {p q} (hp : ∀ k ≤ n, p k = q k) :
    lace F num speed dir j p = lace F num speed dir j q := by
  simp only [lace, Vol.expansion, LinearMap.coe_mk, AddHom.coe_mk, hp _ (Nat.sub_le ..)]

private lemma lace_form (hP : P.Sound n) (hdir : ∀ i, (dir i).2 = 0) (p : ℕ → Plane ι) :
    lace (P.form F) num speed dir j p =
      lace F num speed dir j (fun k => revolve P.m P.north P.east (p k)) := by
  have horiz (i) : line (dir i) = place (leaf (dir i).1) := by simp [line, hdir]
  have slots (a) :
      ((Ribbon.slots dir a).map line).prod = place (∏ i, leaf (dir i).1 ^ a i) := by
    simp [Ribbon.prod_slots, horiz]
  simp only [lace, LinearMap.coe_mk, AddHom.coe_mk, slots, Pattern.pair_form hP, revolve_place]

variable (N : ℕ) (f : I → ℝ) (ev : Plane ι →ₐ[ℝ] R)

private def bunch : (ℕ → Plane ι) →ₗ[ℝ] ℝ where
  toFun p := ∑ k ∈ range (N + 1), ((N.choose k : ℝ) * j ^ (N - k)) *
    c.total f (ev (p k) * c.W ^ (N - k))
  map_add' := by intros; simp [add_mul, mul_add, sum_add_distrib]
  map_smul' := by intros; simp [mul_sum, mul_left_comm]

omit [Finite ι] in
private lemma bunch_congr {p q} (hp : ∀ k ≤ N, p k = q k) :
    c.bunch j N f ev p = c.bunch j N f ev q := by
  simp only [bunch, LinearMap.coe_mk, AddHom.coe_mk]
  apply sum_congr rfl
  intro k hk; simp only [hp k (Nat.lt_succ_iff.mp (mem_range.mp hk))]

private lemma bunch_powers (x : Width ι) :
    c.bunch j N f ev (fun k => line x ^ k) =
      c.total f ((ev (line x) + j • c.W) ^ N) := by
  rw [add_pow, map_sum]
  simp only [bunch, LinearMap.coe_mk, AddHom.coe_mk]
  apply sum_congr rfl
  intro k _
  rw [mul_comm _ (N.choose k : R),
    show (N.choose k : R) = algebraMap ℝ R (N.choose k) from by simp,
    ← Algebra.smul_def, smul_pow, mul_smul_comm]
  simp [mul_assoc]

private lemma priced_family (hn : n ≤ N) (K : ℝ)
    (priced : ∀ x : Width ι, c.total f ((ev (line x) + j • c.W) ^ N) =
      K * Ribbon.charge num speed dir F x j)
    (p : ℕ → Plane ι) (hp : ∀ k, IsHomogeneous (p k) k) :
    c.bunch j N f ev p = K * lace F num speed dir j p := by
  refine diagonal_induction (P := fun q => c.bunch j N f ev q =
    K * lace F num speed dir j q) N line hp homogeneous_line line_onto ?_ ?_ ?_ ?_ ?_
  · simp
  · intro p q ih jh; simp [ih, jh, mul_add]
  · intro s p ih; simp [ih]; ring
  · intro p q eq ih
    rw [← bunch_congr _ _ _ _ _ eq, ih, lace_congr _ _ _ _ _ (fun _ hk => eq _ (hk.trans hn))]
  · intro x; rw [bunch_powers, priced, lace_powers]

lemma Bridge.marked_charge (hP : P.Sound n) (h : c.Bridge t P.m e P.north P.east)
    (hdir : ∀ i, (dir i).2 = 0) (K : ℝ)
    (priced : ∀ x : Width ι, c.total c.u ((c.bare (line x) + j • c.W) ^ (n + e)) =
      K * Ribbon.charge num speed dir F x j)
    (ψ : ℝ → ℝ) (s : ℝ) (h0 : ψ 0 = 0) (ht : ψ t = s * t)
    (x : Width ι) :
    c.total (ψ ∘ c.d) ((c.mark (line x) + j • c.W) ^ (n + e)) =
      s * (K * Ribbon.charge num speed dir (P.form F) x j) := by
  have homog (k) : IsHomogeneous (line x ^ k) k := by
    simpa using (homogeneous_line x).pow k
  rw [← bunch_powers, ← lace_powers, lace_form _ _ _ _ _ hP hdir,
    ← priced_family _ _ _ _ _ _ _ _ _ (Nat.le_add_right n e) _ priced
      (fun k => revolve P.m P.north P.east (line x ^ k)) (fun k =>
      revolve_homogeneous hP.upright_north hP.upright_east (homog k))]
  simp only [bunch, LinearMap.coe_mk, AddHom.coe_mk, mul_sum]
  apply sum_congr rfl
  intro k hk; simp only [mem_range] at hk
  rw [h.transfer ψ s h0 ht (show k + (n + e - k) = 2 * P.m + e by have := hP.dim; omega)
    (homog k), mul_left_comm]

end Roll
end OAI.NumberTheory.Langlands.LatticeModifications.Rialto.Moment
