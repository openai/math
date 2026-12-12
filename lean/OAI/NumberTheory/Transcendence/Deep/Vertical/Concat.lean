module

public import OAI.NumberTheory.Transcendence.Deep.Vertical.Sheet
public import OAI.NumberTheory.Transcendence.Deep.Vertical.Flavor
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Support

/-!
# Block concatenation

We evaluate a packet of sections on the generic Gauss field under a cloud.
Suppose poles are controlled. Then concatenating packets, with stride a
constant plus the section degree, does not lead to cancellation in
the evaluation norm.

The stride is independent of cover. We also establish triangular estimates.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Deep

open MumfordTate.B Curves

section Filtered
open MvPolynomial

theorem eval_cost {σ R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (x : σ → S)
    (P : ℕ → S → Prop)
    (hmono : ∀ {m n a}, P m a → m ≤ n → P n a)
    (hadd : ∀ {m a b}, P m a → P m b → P m (a+b))
    (hφ : ∀ c, P 0 (φ c))
    (hx : ∀ {m a}, P m a → ∀ i, P (m+1) (a*x i))
    (f : MvPolynomial σ R) :
    P f.totalDegree (eval₂Hom φ x f) := by
  have hm (c : R) (d : σ →₀ ℕ) :
      P d.degree (eval₂Hom φ x (monomial d c)) := by
    induction d using Finsupp.induction_single_one with
    | zero =>
      change P _ (eval₂Hom φ x (C c))
      rw [eval₂Hom_C]
      exact hφ _
    | step d i ih =>
      rw [monomial_add_single, pow_one, map_mul, eval₂Hom_X']
      simpa using hx ih i
  conv_rhs => rw [f.as_sum, map_sum]
  refine Finset.sum_induction _ _ (fun _ _ ↦ hadd) ?_
    (fun _ hd ↦ hmono (hm ..) (degree_le_totalDegree hd))
  simpa using hmono (hφ 0) (Nat.zero_le f.totalDegree)

end Filtered

variable {p : ℕ} [Fact p.Prime] {l : ℕ} {L : Line ℚ} {A : Cover L} {I J : Type}
  [Fintype J] [DecidableEq J]

def shiftDeg (M : Unipotent I J) : ℕ :=
  Finset.univ.sup fun i ↦ Finset.univ.sup fun j ↦ (M.poly i j).totalDegree

theorem shift_cost (M : Unipotent I J)
    {S : Type} [CommRing S] (x : I → S)
    (P : ℕ → S → Prop)
    (hmono : ∀ {m n a}, P m a → m ≤ n → P n a)
    (hadd : ∀ {m a b}, P m a → P m b → P m (a+b))
    (hint : ∀ c : ℤ, P 0 c)
    (hx : ∀ {m a}, P m a → ∀ i, P (m+1) (a*x i))
    (i j : J) :
    P (shiftDeg M) (M.atX x i j) := by
  rw [← M.eval_poly, Matrix.map_apply]
  exact hmono (eval_cost _ _ P hmono hadd hint hx _)
    (Finset.le_sup_of_le (Finset.mem_univ i) (Finset.le_sup_of_le (Finset.mem_univ j) le_rfl))

theorem shift_norm (M : Unipotent I J)
    {S : Type} [SeminormedCommRing S] [NormOneClass S] [IsUltrametricDist S]
    {C : ℝ} (hC : 1 ≤ C) {x : I → S} (hx : ∀ i, ‖x i‖ ≤ C) (i j) :
    ‖M.atX x i j‖ ≤ C ^ shiftDeg M := by
  refine shift_cost M x (fun m a ↦ ‖a‖ ≤ C ^ m) ?_ ?_ ?_ ?_ i j
  · exact fun ha h ↦ le_trans ha (pow_le_pow_right₀ hC h)
  · exact fun ha hb ↦ (IsUltrametricDist.norm_add_le_max ..).trans (max_le ha hb)
  · intro c; rw [pow_zero]; exact IsUltrametricDist.norm_intCast_le_one ..
  · intro m a ha u
    rw [pow_succ]
    exact (norm_mul_le ..).trans
      (mul_le_mul ha (hx u) (norm_nonneg _) ((norm_nonneg _).trans ha))

namespace PX

/-- Generic packet space. -/
abbrev Packet (p : ℕ) [Fact p.Prime] (l : ℕ) (A : Cover L) (J : Type) :=
  Fin l × J → H p A

/-- Section packets. -/
abbrev Sections (l : ℕ) (A : Cover L) (J : Type) (n : ℕ) :=
  Fin l × J → A.W n

def packetMap (p : ℕ) [Fact p.Prime] {n : ℕ} :
    Sections l A J n →ₗ[ℚ] Packet p l A J :=
  LinearMap.piMap fun _ ↦ ((ι p A).toLinearMap.restrictScalars ℚ).comp (A.W n).subtype

end PX

open Polynomial PX

namespace Cloud

variable {c n : ℕ} (g : Cloud p l A I) (M : Unipotent I J)

theorem value_formula (x : Packet p l A J) (ω : g.Event) (i : J) :
    g.value M x ω i = ∑ j, M.atX (g.shift ω) i j *
      ∑ h : Fin l, g.ev ω (Polynomial.C (x (h,j))) * g.ev ω X ^ (h:ℕ) := by
  simp [value, Matrix.mulVec, dotProduct, Eps.packet]

def valLin (ω : g.Event) (i : J) : Packet p l A J →ₛₗ[g.scalar ω] g.R where
  toFun x := g.value M x ω i
  map_add' x y := by
    simp only [value_formula, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib, mul_add]
  map_smul' c x := by
    rw [smul_eq_mul, value_formula, value_formula, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_left_comm (g.scalar ω c), Finset.mul_sum (a := g.scalar ω c)]
    simp [Algebra.smul_def, mul_assoc, scalar]

def poleCost (l : ℕ) (M : Unipotent I J) (c : ℕ) :=
  shiftDeg M * c + (Sheet.cost l + l*c)

/-- Surcharge for concatenation. -/
def slack (L : Line ℚ) (l : ℕ) (M : Unipotent I J) (c : ℕ) :=
  (L.d.natDegree + 1) * poleCost l M c + 1

namespace Family

variable {g} (F : g.Family c)

theorem growth_sheet (a : A.W n) :
    F.Z.Growth L.d (Sheet.cost l) n (fun σ ↦
      g.ev (F.event σ) (Polynomial.C (ι p A a))) := by
  let ev : A →+* Probe p → g.R :=
    RingHom.pi fun σ ↦ ((g.ev (F.event σ)).comp Polynomial.C).comp (ι p A).toRingHom
  refine F.Z.sheet F.sheet ev ?_ (fun x σ ↦ F.θ σ x) a.property
  funext σ
  rw [← F.scalar]
  change g.ev _ (Polynomial.C (ι p A (algebraMap L.R A L.t))) = _
  rw [(ι p A).commutes, IsScalarTower.algebraMap_apply L.R (K p) (H p A), map_tk]
  rfl

open Disc

theorem growth_shift (i j : J) :
    F.Z.Pole L.d (shiftDeg M * c)
      (fun σ ↦ M.atX (g.shift (F.event σ)) i j) := by
  let x u σ := g.shift (F.event σ) u
  have he : (fun σ ↦ M.atX (g.shift (F.event σ)) i j) = M.atX x i j := by
    funext σ
    exact (congrFun (congrFun (M.map_atX (Pi.evalRingHom _ σ) x) i) j).symm
  rw [he]
  refine shift_cost M x (fun m f ↦ F.Z.Pole L.d (m*c) f) ?_ ?_ ?_ ?_ i j
  · exact fun h le ↦ h.monotone (Nat.mul_le_mul_right _ le)
  · exact fun h k ↦ Growth.add h k
  · exact fun z ↦ growth_of (F.Z.left.intCast_mem _) (F.Z.right.intCast_mem _)
  · intro m a ha u
    rw [Nat.succ_mul]
    exact ha.mul (F.shift u)

theorem growth_value (x : Sections l A J n) (i : J) :
    F.Z.Growth L.d (poleCost l M c) n (fun σ ↦
      g.value M (packetMap p x) (F.event σ) i) := by
  let s j σ := M.atX (g.shift (F.event σ)) i j
  let a (k : Fin l × J) σ := g.ev (F.event σ) (Polynomial.C ((packetMap p x) k))
  let e σ := g.ev (F.event σ) X
  have he : (fun σ ↦ g.value M (packetMap p x) (F.event σ) i) =
      ∑ j, s j * ∑ h : Fin l, a (h,j) * e ^ (h:ℕ) := by
    funext σ
    simp [s, a, e, value_formula]
  rw [he]
  refine Growth.sum fun j _ ↦ ?_
  have hs : F.Z.Growth L.d (Sheet.cost l + l*c) n
      (∑ h : Fin l, a (h,j) * e ^ (h:ℕ)) := by
    refine Growth.sum fun h _ ↦ (F.growth_sheet (x (h,j))).mul (m := 0) ?_
    exact (F.eps.pow h).mono (Nat.mul_le_mul_right _ h.isLt.le) (by simp)
  simpa only [zero_add, poleCost] using (F.growth_shift M i j).mul hs

theorem eval_eq (σ : Probe p) :
    F.Z.eval L.d σ = g.scalar (F.event σ) (aeval (Xk p) L.d) := by
  rw [eval_apply, ← F.scalar]
  exact aeval_algHom_apply ((g.scalar (F.event σ)).toRatAlgHom) _ _

end Family

/-- Block concatenation inequality in evaluation norm. -/
theorem blocks (hp : g.HasPoles c) {N r : ℕ} (hN : n + slack L l M c ≤ N)
    (x : ℕ → Sections l A J n) (i : J) {B : ℝ}
    (h : ∀ ω, ‖g.value M
      (∑ j ∈ Finset.range r, (Xk p ^ N)^j • packetMap p (x j)) ω i‖ ≤ B)
    (k : ℕ) (hk : k < r) (ω) :
    ‖g.value M (packetMap p (x k)) ω i‖ ≤ B := by
  obtain ⟨F,σ,rfl⟩ := hp ω
  have hd := (map_ne_zero_iff _
    (transcendental_iff_injective.mp (transcendental_Xk p))).mpr L.ne
  have hd' : 0 < ‖aeval (Xk p) L.d ^ poleCost l M c‖ :=
    norm_pos_iff.mpr (pow_ne_zero _ hd)
  unfold slack at hN
  refine Disc.blocks F.jump ?_ hd' ?_ (N := N) ?_ _
    (fun j _ ↦ F.growth_value M (x j) i) ?_ k hk σ
  · intro τ n a
    rw [← F.scalar, ← map_pow, g.norm_scalar_mul]
    simp
  · intro τ a
    rw [F.eval_eq, ← map_pow, g.norm_scalar_mul]
  · omega
  · intro τ
    specialize h (F.event τ)
    change ‖g.valLin M (F.event τ) i _‖ ≤ _ at h
    simp only [map_sum, LinearMap.map_smulₛₗ, map_pow, F.scalar] at h
    exact h

/-! ## Triangular estimates -/

def key (s : Fin l × J) : ℤ ×ₗ ℤ := toLex (M.wt s.2, -(s.1 : ℤ))

variable {g} {m : ℕ}

theorem value_lead (hf : g.Fair m c)
    (x : Packet p l A J) (s : Fin l × J)
    (hx : ∀ t, key M s < key M t → x t = 0)
    {B : ℝ} (hB : 0 ≤ B) (h : ∀ ω, ‖g.value M x ω s.2‖ ≤ B)
    (a : H p A →ₐ[K p] PX.C p) :
    ‖a (x s)‖ ≤ c * B := by
  obtain ⟨r,i⟩ := s
  have hv (ω) : g.value M x ω i = g.ev ω (Eps.packet x i) := by
    rw [value_formula, Fintype.sum_eq_single i, M.diag, one_mul]
    · simp [Eps.packet]
    · intro j hji
      by_cases hw : M.wt j ≤ M.wt i
      · rw [M.offDiag _ hji.symm hw, zero_mul]
      · have hz (t : Fin l) : x (t,j) = 0 := hx _ (Prod.Lex.left _ _ (not_le.mp hw))
        simp [hz]
  have hd : X ^ (r:ℕ) ∣ Eps.packet x i := by
    rw [X_pow_dvd_iff]
    intro d hd
    let t : Fin l := ⟨d,hd.trans r.isLt⟩
    rw [show d = (t:ℕ) from rfl, Eps.coeff_packet]
    exact hx _ (Prod.Lex.right _ (neg_lt_neg (Int.ofNat_lt.mpr hd)))
  obtain ⟨y,hy⟩ := hd
  rw [← Eps.coeff_packet x r i, hy, coeff_X_pow_mul', ite_eq_left le_rfl, Nat.sub_self]
  exact hf.lower y r.isLt _ hB (fun ω ↦ by rw [← hy, ← hv]; exact h ω) a

/-- A prescribed coefficient lifts triangularly with uniformly bounded evaluation. -/
theorem value_lift (hf : g.Fair m c) (hc : 1 ≤ c) (s : Fin l × J)
    (u : H p A) (hu : ∀ a : H p A →ₐ[K p] PX.C p, ‖a u‖ ≤ 1) :
    ∃ x : Packet p l A J, x s = u ∧
      (∀ t, t ≠ s → key M s ≤ key M t → x t = 0) ∧
      ∀ ω j, ‖g.value M x ω j‖ ≤ (c:ℝ) ^ (shiftDeg M + 1) := by
  obtain ⟨r,i⟩ := s
  obtain ⟨y,hy,hy'⟩ := hf.lift u hu
  choose z hz using hf.approx
  let w := X ^ (r:ℕ) * y
  let v (j) := M.atX (-z) j i * w
  let x : Packet p l A J := fun s ↦ (v s.2).coeff s.1
  refine ⟨x, ?_, ?_, ?_⟩
  · simp [x, v, M.diag, w, coeff_X_pow_mul', hy]
  · rintro ⟨d,j⟩ hne hkey
    simp [key, Prod.Lex.le_iff] at hkey
    by_cases h : j = i
    · subst j
      have : ¬ r.val ≤ d.val := by
        have : d ≠ r := fun e ↦ hne (by rw [e])
        omega
      simp [x, v, M.diag, w, coeff_X_pow_mul', this]
    · simp [x, v, M.offDiag _ h (by omega)]
  intro ω j
  let t := g.shift ω + g.ev ω ∘ (-z)
  have he : g.value M x ω j = M.atX t j i * g.ev ω w := by
    unfold t
    rw [M.add, ← M.map_atX, Matrix.mul_apply, Finset.sum_mul]
    change (∑ k, M.atX _ j k * g.ev ω (Eps.packet x k)) = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_assoc, Matrix.map_apply, ← map_mul]
    exact congrArg _ (g.ev_congr _ (fun d hd ↦ Eps.coeff_packet x ⟨d,hd⟩ k))
  have ht (i) : ‖t i‖ ≤ c := by
    simpa [t, ← sub_eq_add_neg, norm_sub_rev] using hz i ω
  have hw : ‖g.ev ω w‖ ≤ c := by
    unfold w
    rw [map_mul, map_pow]
    refine (norm_mul_le ..).trans ((mul_le_of_le_one_left (norm_nonneg _) ?_).trans (hy' ω))
    exact (norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) (g.norm_eps _))
  rw [he, pow_succ]
  exact (norm_mul_le ..).trans (mul_le_mul (shift_norm M (by exact_mod_cast hc) ht _ _) hw
    (norm_nonneg _) (by positivity))

theorem value_upper (hf : g.Fair m c) (hc : 1 ≤ c)
    (x : Packet p l A J) (hx : ∀ s (a : H p A →ₐ[K p] PX.C p), ‖a (x s)‖ ≤ 1)
    (ω i) :
    ‖g.value M x ω i‖ ≤ ((c:ℝ) ^ (shiftDeg M + 1)) ^ m := by
  rw [value_formula]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun j _ ↦ ?_)
  rw [pow_right_comm, pow_succ]
  refine (norm_mul_le ..).trans (mul_le_mul
    (shift_norm M (one_le_pow₀ (by exact_mod_cast hc)) (hf.shift ω) i j)
    ?_ (norm_nonneg _) (by positivity))
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity) (fun h _ ↦ ?_)
  exact (norm_mul_le ..).trans ((mul_le_of_le_one_right (norm_nonneg _)
    ((norm_pow_le ..).trans (pow_le_one₀ (norm_nonneg _) (g.norm_eps ω)))).trans (hf.upper _ (hx _) ω))

end Cloud
end OAI.NumberTheory.Transcendence.Deep
