module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.ConcentrationSpec
import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.AlgebraicHeightBounds
import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.MassConstruction
import OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula.HenselTransport
import all OAI.NumberTheory.Transcendence.Schanuel.Places.Mass

/-!
# Concentration under a split product formula

Counting joint orbits gives a finite family of automorphisms realizing all
relevant conjugates over the base. Hensel transport moves the tuple along a small
perturbation of the base. Together they give a lower bound on the mass of events
that can hold at every nearby base point.

The orbit count reuses the representative construction from
`OAI.NumberTheory.Transcendence.Schanuel.Places.Mass`.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula

open Approximation Metric Filter
open OAI.NumberTheory.Transcendence.Schanuel
open PolynomialGap (SizedRoot)

variable {p : ℕ} [Fact p.Prime] {m : ℕ} {ι : Type} [Fintype ι]

lemma payout {x : Fin m → ℂ_[p]} (hx : ∀ i, ‖x i‖ ≤ 1)
    (ha : AlgebraicIndependent ℚ x) (e : PadicAlgEquiv p)
    {r R θ : ℝ} (hr : r ≤ 1) (hR : 1 ≤ R) (hf : 0 ≤ θ) (ht : Test x r R θ)
    {good : Law p → Prop} (hg : Adjustable good)
    {H D : ℕ} {z : ι → ℂ}
    (hz : ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ D ∧ SizedRoot (e.symm ∘ x) H (z i ^ k)) :
    ∃ ν : Law p, good ν ∧
      (∀ H y, SizedRoot (e.symm ∘ x) H y →
        ν.h y ≤ 1 + (m + 1 + (R + 1)) * H) ∧
      ∀ T : Set (PadicAlgEquiv p),
        (∀ σ τ : PadicAlgEquiv p, (∀ i, σ (z i) = τ (z i)) → σ ∈ T → τ ∈ T) →
        (∀ s ∈ ball x r, AlgebraicIndependent ℚ s →
          ∃ τ ∈ T, ∀ i, τ (e.symm (x i)) = s i) →
        ∀ β : ℝ, 0 ≤ β → β * ((H : ℝ) * D) ^ Fintype.card ι ≤ θ → β ≤ ν.mass T := by
  have ai : AlgebraicIndependent ℚ (e.symm ∘ x) :=
    ha.map' (f := e.symm.toAlgHom) e.symm.injective
  obtain ⟨J,_,_,g,b,hg',rep⟩ := Places.representatives ai hz
  obtain ⟨μ,supp,mass⟩ := spread hx ha e hr hR hf ht g hg'
  obtain ⟨ν,hν,eq,pres⟩ := hg μ
  refine ⟨ν,hν,fun h y hy => ?_,fun T cyl lift β hn hb => ?_⟩
  · rw [eq]
    exact Places.Box.height supp (by linarith only [hR]) ai hy
  rw [pres _ _ (Set.finite_range z) (fun _ _ e =>
    cyl _ _ (fun i => e _ (Set.mem_range_self i)))]
  refine le_trans ?_ (mass T ?_)
  · apply (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr
    exact (mul_le_mul_of_nonneg_left (by exact_mod_cast b) hn).trans hb
  intro σ hσ
  obtain ⟨τ,inT,hτ⟩ := lift _ hσ (ai.map' (f := σ.toAlgHom) σ.injective)
  obtain ⟨j,hj⟩ := rep (τ.trans σ.symm) (fun i => by simp [hτ])
  exact ⟨j,cyl _ _ (fun i => by simp [hj]) inT⟩

open Polynomial

def Root (a : Fin m → ℂ_[p]) (η : ℝ) (y : ℂ_[p]) : Prop :=
  ∃ q : Polynomial (MvPolynomial (Fin m) ℤ),
    let Q := q.map (MvPolynomial.aeval a).toRingHom
    Q.eval y = 0 ∧ η ≤ ‖(derivative Q).eval y‖

lemma powered {a : Fin m → ℂ_[p]} {η : ℝ} {y : ℂ_[p]} {M : ℕ}
    (cp : M.Coprime p) (n : ‖y‖ = 1) (h : Root a η (y^M)) : Root a η y := by
  obtain ⟨q,z,d⟩ := h
  refine ⟨q.comp (X^M),?_⟩
  dsimp only
  rw [map_comp, Polynomial.map_pow, map_X, derivative_comp, derivative_X_pow]
  have mn : ‖(M : ℂ_[p])‖ = 1 := by
    rw [← map_natCast (algebraMap ℚ_[p] ℂ_[p]), norm_algebraMap']
    exact Padic.norm_natCast_eq_one_iff.mpr cp.symm
  rw [eval_comp, eval_mul, eval_mul, eval_comp, eval_pow, eval_pow, eval_X]
  exact ⟨z, by simpa [mn,n] using d⟩

variable {κ : Type} [Fintype κ]

-- Conjugate over the base and transport along the perturbation.
lemma shift {a : Fin m → ℂ_[p]} (ha : ∀ i, ‖a i‖ ≤ 1)
    (ai : AlgebraicIndependent ℚ a) (e : PadicAlgEquiv p) {tc : ℂ} (ht : IsAlgebraic ℚ tc)
    {η d δ : ℝ} (pos : 0 < η) (d0 : 0 < d) (d1 : d < 1)
    (small : δ ≤ d * η^2) (small' : δ ≤ d)
    {x w : ι → ℂ_[p]} (hw : ∀ i, ‖w i‖ ≤ 1) (near : dist w x ≤ δ)
    (roots : ∀ i, Root a η (w i))
    {sel : κ → ι} {M : ℕ} (cp : M.Coprime p)
    {r : κ → ℂ_[p]} (pow : ∀ j, r j ^ M = w (sel j)) (rn : ∀ j, ‖r j - 1‖ < 1)
    {ζ : ℂ_[p]} (nz : ζ ≠ 0)
    (α : κ → ℕ) (g : ℂ_[p] ≃ₐ[ℚ] ℂ_[p]) (gt : g (e tc) = e tc)
    (ga : ∀ i, g (a i) = a i) (gw : ∀ i, g (w i) = w i) (gr : ∀ j, g (r j) = r j * g ζ ^ α j)
    (s) (hs : s ∈ ball a δ) (asi : AlgebraicIndependent ℚ s) :
    ∃ τ : PadicAlgEquiv p, (τ tc = e tc ∧
      (∀ i, dist (τ (e.symm (w i))) (x i) ≤ d) ∧
      ∀ j, ‖τ (e.symm (r j)) / τ (e.symm ζ) ^ α j - 1‖ < 1) ∧
      ∀ i, τ (e.symm (a i)) = s i := by
  have one j : ‖r j‖ = 1 :=
    calc
      _ = ‖(-1 : ℂ_[p])‖ :=
        IsUltrametricDist.norm_eq_of_add_norm_lt_max
          (lt_of_lt_of_le (by simpa [←sub_eq_add_neg] using rn j) (le_max_right ..))
      _ = 1 := by simp
  have u : ∀ i, Root a η (Sum.elim w r i)
    | .inl i => roots i
    | .inr j => powered (y := r j) cp (one j) (by rw [pow]; exact roots _)
  have close i : dist (s i) (a i) < δ := (dist_le_pi_dist ..).trans_lt hs
  obtain ⟨f,ft,fa,fr⟩ := transport e ai asi ha
    (fun i => ((close i).trans_le small').trans d1) pos d0 d1
    (fun i => (close i).le.trans small)
    (x := Sum.elim w r)
    (fun | .inl i => hw i | .inr j => (one j).le) u (e tc) (ht.algHom e.toAlgHom)
  refine ⟨(e.trans g).trans f, ⟨by simp [gt, ft],fun i => ?_,fun j => ?_⟩,
    fun i => by simp [ga, fa]⟩
  · simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, gw]
    exact (IsUltrametricDist.dist_triangle_max _ (w i) _).trans <|
      max_le (fr (.inl i)) ((dist_le_pi_dist ..).trans (near.trans small'))
  · simp only [AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply]
    have v : f (g ζ) ≠ 0 := by simpa
    rw [gr, map_mul, map_pow, mul_div_cancel_right₀ _ (pow_ne_zero _ v), ← dist_eq_norm]
    exact (IsUltrametricDist.dist_triangle_max _ (r j) _).trans_lt <|
      max_lt ((fr (.inr j)).trans_lt d1) (by rw [dist_eq_norm]; exact rn j)

open Real

lemma separation {K ξ : ℝ} (hK : 1 ≤ K) (hx : 0 < ξ) (big : 3 ≤ K ^ (2*ξ)) :
    exp (-(K ^ (1+4*ξ))) ≤ exp (-(K ^ (1+2*ξ))) * exp (-(K ^ (1-ξ)))^2 ∧
    exp (-(K ^ (1+4*ξ))) ≤ exp (-(K ^ (1+2*ξ))) := by
  constructor
  · have pos := zero_lt_one.trans_le hK
    have s := mul_le_mul_of_nonneg_right big (rpow_nonneg pos.le (1+2*ξ))
    rw [← rpow_add pos, show 2*ξ+(1+2*ξ) = 1+4*ξ by ring] at s
    rw [sq, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [s, rpow_le_rpow_of_exponent_le hK (by linarith : 1-ξ ≤ 1+2*ξ)]
  · rw [exp_le_exp, neg_le_neg_iff]
    exact rpow_le_rpow_of_exponent_le hK (by linarith)

lemma cost {K ξ : ℝ} (hK : 0 < K) {N H D : ℕ} (hp : 0 < (N : ℝ))
    (h : (H : ℝ) ≤ K ^ (ξ/(4*N)))
    (d : (D : ℝ) ≤ K ^ (ξ/(4*N))) :
    K ^ (ξ/2-1) * ((H:ℝ)*D)^N ≤ K ^ (ξ-1) := by
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (mul_le_mul h d (by positivity) (by positivity)) _) (by positivity)).trans_eq ?_
  rw [← rpow_add hK, ← rpow_mul_natCast hK.le, ← rpow_add hK]
  congr 1
  field_simp
  ring

public theorem PacketConcentration.holds : PacketConcentration := by
  constructor
  intro p hp good hg ι _ x hx m idx S e tc ht κ _
  obtain ⟨T,c⟩ := alg_sized m ht
  obtain ⟨U,b⟩ := alg_sized m (x := 1) isAlgebraic_one
  let N := Fintype.card (Option (Option (ι ⊕ κ)))
  have np : 0 < (N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  let ε := S.ξ / (4*N)
  have pos := S.hξ.1
  have pe : 0 < ε := div_pos pos (mul_pos (by norm_num) np)
  have high (u : ℝ) (hu : 0 < u) (y : ℝ) : ∀ᶠ n in atTop, y ≤ (S.k n : ℝ)^u :=
    ((tendsto_rpow_atTop hu).comp (tendsto_natCast_atTop_atTop.comp S.scales)).eventually
      (eventually_ge_atTop _)
  filter_upwards [high (2*S.ξ) (by positivity) 3, S.subpower ε pe,
    high ε pe ((max T U : ℕ) : ℝ)] with n big low low' sel M cp cm r pow rn ζ zm
  let K : ℝ := S.k n
  let H := max (S.H n) (max T U)
  have lowH : (H : ℝ) ≤ K ^ ε := by
    unfold H; rw [Nat.cast_max]; exact max_le low low'
  have lowM : (M : ℝ) ≤ K ^ ε := by
    have val : (N : ℝ) = Fintype.card ι + Fintype.card κ + 2 := by simp [N]; ring
    unfold ε; rw [val]; exact cm
  have hK : 1 ≤ K := by
    unfold K
    exact_mod_cast (Nat.le_trans (by decide) (S.k_large n) : 1 ≤ _)
  have kp := zero_lt_one.trans_le hK
  have mp : 0 < M := Nat.pos_of_ne_zero (by
    rintro rfl; exact (Fact.out : p.Prime).ne_one (by simpa using cp))
  have nz : ζ ≠ 0 := by rintro rfl; simp [mp.ne'] at zm
  have d1 : exp (-(K ^ (1+2*S.ξ))) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (by positivity))
  obtain ⟨small,small'⟩ := separation hK pos big
  let a := x ∘ idx
  have ha (i) : ‖a i‖ ≤ 1 := hx _
  have sw i := (S.sheet n).sizedRoot e.symm i
  -- Tuple for orbit count and cylinder effectiveness.
  let z : Option (Option (ι ⊕ κ)) → ℂ :=
    fun i => i.elim tc fun i => i.elim (e.symm ζ)
      (Sum.elim (e.symm ∘ S.w n) (e.symm ∘ r))
  have hz : ∀ i, ∃ k : ℕ, 0 < k ∧ k ≤ M ∧ SizedRoot (e.symm ∘ a) H (z i ^ k) := by
    rintro (_|(_|(i|j)))
    · refine ⟨1, Nat.one_pos, mp, ?_⟩
      rw [pow_one]
      exact (c _).mono ((le_max_left ..).trans (le_max_right ..))
    · refine ⟨M, mp, le_rfl, ?_⟩
      change SizedRoot _ _ (e.symm ζ ^ M)
      rw [← map_pow, zm, map_one]
      exact (b _).mono ((le_max_right ..).trans (le_max_right ..))
    · refine ⟨1, Nat.one_pos, mp, ?_⟩
      rw [pow_one]
      exact (sw i).mono (le_max_left ..)
    · refine ⟨M, mp, le_rfl, ?_⟩
      change SizedRoot _ _ (e.symm (r j)^M)
      rw [← map_pow, pow]
      exact (sw _).mono (le_max_left ..)
  obtain ⟨ν,goodν,height,mass⟩ := payout ha S.indep e (small'.trans d1.le)
    S.hR (rpow_nonneg kp.le _) (S.sheet n).test hg hz
  refine ⟨ν,goodν,fun i => height _ _ (sw i), ?_⟩
  rintro α ⟨g,gt,gw,gr⟩
  -- It remains that this event is a cylinder for z and has lifts.
  refine mass _ ?_ ?_ _ (rpow_nonneg kp.le _) (cost kp np lowH lowM)
  · rintro σ τ eq ⟨t,w,u⟩
    refine ⟨(eq none).symm.trans t, fun i => ?_, fun j => ?_⟩
    · have ew : σ (e.symm (S.w n i)) = _ := eq (some (some (.inl i)))
      exact ew ▸ w i
    · have er : σ (e.symm (r j)) = τ (e.symm (r j)) := eq (some (some (.inr j)))
      have ez : σ (e.symm ζ) = τ (e.symm ζ) := eq (some none)
      rw [←er, ←ez]
      exact u j
  · have ga i : g (a i) = a i := by
      rw [← show S.w n (idx i) = a i from congrFun (S.sheet n).base i]
      exact gw _
    have hw i : ‖S.w n i‖ ≤ 1 := unit_near (hx i)
      ((dist_le_pi_dist ..).trans <| (S.sheet n).close.trans <| small'.trans d1.le)
    refine shift ha S.indep e ht (exp_pos _) (exp_pos _) d1 small small' hw
      (S.sheet n).close ?_ cp pow rn nz α g gt ga gw gr
    intro i
    obtain ⟨P,_,_,_,root,d⟩ := (S.sheet n).root i
    rw [Arith.Elim.atTuple_eq_map] at root d
    exact ⟨_,root,d⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.ProductFormula
