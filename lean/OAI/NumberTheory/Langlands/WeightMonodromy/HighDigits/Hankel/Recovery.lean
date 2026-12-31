module

public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel.Line
public import OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel.Track

/-!
# Descending the recurrence

Using the common collisions we have short global approximations of
the top coefficients. Show they satisfy short Hankel determinant
vanishing, then use tracking rigidity to deduce the recurrence is
global and the approximations exact.
-/

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel

open ArithmeticGeometry.Langlands

open Polynomial _root_.NumberField Module Filter Topology

section
variable {A B : Type} [CommRing A] [CommRing B] [Nontrivial B]
    {P : A[X]}

lemma top_map (hp : P.Monic) (f : A →+* B) (j : ℕ) :
    top (P.map f) j = f (top P j) := by
  rw [top, top, hp.natDegree_map, ← coeff_map, map_modByMonic _ hp,
    Polynomial.map_pow, map_X]

private lemma top_early [Nontrivial A] (hp : P.Monic) {j : ℕ} (l : j < P.natDegree) :
    top P j = if j = P.natDegree - 1 then 1 else 0 := by
  have d : degree ((X : A[X]) ^ j) < P.degree := by
    rw [degree_X_pow, degree_eq_natDegree hp.ne_zero]
    exact_mod_cast l
  rw [top, (modByMonic_eq_self_iff hp).mpr d, coeff_X_pow]
  simp [eq_comm]

private lemma top_run (P Q : A[X]) (le : Q.natDegree ≤ P.natDegree) (j) :
    run (m := P.natDegree) (fun i => Q.coeff i.val) (top P) j =
      ((Q * X^j) %ₘ P).coeff (P.natDegree - 1) := by
  let f := (lcoeff A (P.natDegree-1)).comp (modByMonicHom P)
  change ∑ i : Fin _, Q.coeff i.val * f (X ^ (j+i.val)) = f (Q * X^j)
  rw [Fin.sum_univ_eq_sum_range (fun n => Q.coeff n * f (X ^ (j+n)))]
  conv_rhs => rw [Q.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le le)]
  rw [Finset.sum_mul, map_sum]
  refine Finset.sum_congr rfl fun _ _ => ?_
  rw [mul_assoc, ← pow_add, add_comm j, C_mul', map_smul, smul_eq_mul]

private lemma top_rel (hp : P.Monic) (j) :
    run (m := P.natDegree) (fun i => P.coeff i.val) (top P) j = 0 := by
  rw [top_run _ _ le_rfl, (modByMonic_eq_zero_iff_dvd hp).mpr (dvd_mul_right ..), coeff_zero]

lemma root_run [IsDomain A] (hp : P.Monic) {x} (hx : P.IsRoot x) :
    ∃ b : Fin (P.natDegree+1) → A, ∀ j, run b (top P) j = x^j := by
  obtain ⟨Q, h⟩ := dvd_iff_isRoot.mpr hx
  have hq := (monic_X_sub_C x).of_mul_monic_left (show ((X - C x) * Q).Monic from h ▸ hp)
  have e : P.natDegree = 1 + Q.natDegree := by
    rw [h, (monic_X_sub_C x).natDegree_mul hq, natDegree_X_sub_C]
  refine ⟨fun i => Q.coeff i.val, fun j => ?_⟩
  have dvd : P ∣ Q * X^j - C (x^j) * Q := by
    rw [mul_comm Q, ← sub_mul, h]
    exact mul_dvd_mul_right (dvd_iff_isRoot.mpr (by simp [IsRoot])) _
  have lt : Q.degree < P.degree := degree_lt_degree (by omega)
  rw [top_run _ _ (by omega), modByMonic_eq_of_dvd_sub hp dvd, C_mul',
    smul_modByMonic, (modByMonic_eq_self_iff hp).mpr lt,
    show P.natDegree - 1 = Q.natDegree by omega, coeff_smul, hq.coeff_natDegree,
    smul_eq_mul, mul_one]

end

variable {E K : Type} [Field E] [NumberField E]
  [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
  {c : Codec E K} {R : ℝ}
  {P : (integers K)[X]} {p : Schedule c R}

private lemma det_bound {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    {D : ℝ} (h : ∀ i j, ‖M i j‖ ≤ D) :
    ‖M.det‖ ≤ n.factorial * D^n := by
  rw [Matrix.det_apply]
  refine (norm_sum_le ..).trans ?_
  have prod (σ : Equiv.Perm (Fin n)) : ‖∏ i, M (σ i) i‖ ≤ D^n := by
    rw [norm_prod]
    simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => norm_nonneg _)
      (fun i _ => h (σ i) i))
  have term (σ : Equiv.Perm (Fin n)) : ‖σ.sign • ∏ i, M (σ i) i‖ ≤ D^n := by
    rcases Int.units_eq_one_or σ.sign with e|e <;> simpa [e] using prod σ
  simpa [Fintype.card_perm] using (Finset.sum_le_sum (s := Finset.univ) (fun σ _ => term σ))

private lemma det_house {n : ℕ} (M : Matrix (Fin n) (Fin n) (𝓞 E))
    {D : ℝ} (hp : 0 < D) (h : ∀ i j, house (M i j : E) ≤ D) :
    house (M.det : E) ≤ n.factorial * D^n := by
  rw [house, pi_norm_le_iff_of_nonneg (by positivity)]
  intro σ
  change ‖(σ.comp (algebraMap (𝓞 E) E)) M.det‖ ≤ _
  rw [RingHom.map_det]
  exact det_bound (fun i j => (norm_embedding_le_house _ σ).trans (h i j))

local notation "m" => P.natDegree
local notation "I" => Fin (m+1)

private lemma kernel {A : Type} [CommRing A] {s : ℕ}
    {M : Matrix (Fin (s+1)) (Fin (s+1)) A} {x : ℕ → A} {j : ℕ} {u : A}
    (e : ∀ i t, M i t = u * x (j+i+t)) (b) (i) :
    M.mulVec b i = u * run b x (j+i) := by
  change ∑ t, M i t * b t = _
  rw [run, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [e]
  ring

private lemma det_zero {A : Type} [CommRing A] {s : ℕ}
    (M : Matrix (Fin (s+1)) (Fin (s+1)) A) {b}
    (last : b (Fin.last s) = 1) (eq : M.mulVec b = 0) : M.det = 0 := by
  have e := congrArg M.adjugate.mulVec eq
  rw [Matrix.mulVec_mulVec, M.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
    Matrix.mulVec_zero] at e
  simpa [last] using congrFun e (Fin.last s)

variable {r : Digits c}

private lemma det_red (hp : P.Monic) (M : Matrix I I (𝓞 E)) {j u}
    (h : ∀ i t, Spot P p r (j+i.val+t.val) u (M i t)) :
    c.red (v p j) M.det = 0 := by
  let w := Word.mk (K := K) (v p j)
  have e (i t : I) :
      c.red (v p j) (M i t) = u * w (top P (j+i+t)) := by
    have g := v_mono p (show j ≤ j+i+t by omega)
    rw [← c.reduce_red g, (h i t).red, map_mul, map_natCast, Word.reduce_mk]
  rw [RingHom.map_det]
  refine det_zero _ (b := fun t => w (P.coeff t.val)) (by simp [hp.coeff_natDegree]) ?_
  funext i
  rw [kernel (M := (c.red (v p j)).mapMatrix M) (x := fun k => w (top P k)) e,
    run_map w (fun t : I => P.coeff t.val), top_rel hp, map_zero, mul_zero]
  rfl

variable {z : ℕ → E}

private lemma relation (h : Setting P p)
    (hw : ∀ᶠ j in atTop, ∃ u, Window P p r j u)
    (hz : ∀ᶠ j in atTop, ∀ u a, Spot P p r j u a → (a : E) = u * z j) :
    ∀ᶠ j in atTop, ∃ b : I → E, b ≠ 0 ∧ ∀ i, i ≤ m → run b z (j+i) = 0 := by
  have rate := (((D_rate p r).add (2*m)).pow (m+1)).const_mul
    (show (0 : ℝ) < (m+1).factorial by positivity)
  have slack := rate.lt (spacingRate p) (by simpa using h.room)
  filter_upwards [hw, eventually_forall_ge_atTop.mpr hz, slack] with j w eq sl
  obtain ⟨u, w⟩ := w
  obtain ⟨M, hm⟩ : ∃ M : Matrix I I (𝓞 E), ∀ i t, Spot P p r (j+i.val+t.val) u (M i t) := by
    have g (i t : I) : ∃ a, Spot P p r (j+i.val+t.val) u a := by
      rw [add_assoc]; exact w _ (by omega)
    choose M hm using g
    exact ⟨M, hm⟩
  have d : M.det = 0 := by
    by_contra ne
    refine sl.not_ge ((c.spacing (det_red h.monic M hm) ne).trans ?_)
    exact det_house M (D_pos _ _ _) fun i t =>
      (hm i t).low.trans (D_mono p r (by omega))
  let N := (algebraMap (𝓞 E) E).mapMatrix M
  have dn : N.det = 0 := by rw [← RingHom.map_det, d, map_zero]
  obtain ⟨b, ne, run0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr dn
  refine ⟨b, ne, fun i le => ?_⟩
  have e := kernel (M := N) (x := z) (j := j) (u := (u : E))
    (fun i t => eq _ (by omega) _ _ (hm i t)) b ⟨i, Nat.lt_succ_of_le le⟩
  rw [run0] at e
  exact (mul_eq_zero.mp e.symm).resolve_left (by exact_mod_cast (hm 0 0).pos.ne')

local notation "ι" => algebraMap (integers K) K

private lemma rigid (hp : P.Monic) {a}
    (t : Tracks (fun i : I => ι (P.coeff i)) (fun j => ι (top P j)) (fun j => c.emb (z j)) a)
    (rel : ∀ᶠ j in atTop, ∃ b : I → E, b ≠ 0 ∧ ∀ i, i ≤ m → run b z (j+i) = 0) :
    ∃ Q : E[X], Q.Monic ∧ Q.map c.emb = P.map ι ∧ ∀ᶠ j in atTop, top Q j = z j := by
  have normed : ∀ᶠ j in atTop, ∃ b : I → K, (∀ i, b i ∈ Set.range c.emb) ∧
      b (Fin.last _) = 1 ∧ ∀ i, i ≤ m → run b (fun k => c.emb (z k)) (j+i) = 0 := by
    filter_upwards [t.no_kernel, rel] with j ker h
    obtain ⟨b, ne, e⟩ := h
    have last : b (Fin.last _) ≠ 0 := by
      intro eq
      have zero := ker (fun i => c.emb (b i))
        (fun i l => by rw [run_map, e _ l.le, map_zero]) (by rw [eq, map_zero])
      exact ne (funext fun i => (map_eq_zero c.emb).mp (congrFun zero i))
    let g i := (b (Fin.last _))⁻¹ * b i
    refine ⟨fun i => c.emb (g i), fun _ => ⟨_, rfl⟩, by simp [g, last], fun i l => ?_⟩
    have eq : run g z (j+i) = 0 := by
      have r := e i l
      simp only [run] at r
      simp [run, g, mul_assoc, ← Finset.mul_sum, r]
    rw [run_map, eq, map_zero]
  obtain ⟨over, agree⟩ := t.rigid (fun b => ∀ i, b i ∈ Set.range c.emb) normed
  obtain ⟨Q, e⟩ : ∃ Q : E[X], Q.map c.emb = P.map ι := by
    rw [← mem_lifts, lifts_iff_coeff_lifts]
    intro i
    rw [coeff_map]
    rcases lt_or_ge m i with l|le
    · exact ⟨0, by rw [coeff_eq_zero_of_natDegree_lt l, map_zero, map_zero]⟩
    · exact over ⟨i, Nat.lt_succ_of_le le⟩
  have hq := monic_map_iff.mp (show (Q.map c.emb).Monic by rw [e]; exact hp.map _)
  refine ⟨Q, hq, e, agree.mono (fun j hj => c.emb.injective ?_)⟩
  rwa [← top_map hq, e, top_map hp]

theorem recovery (h : Setting P p) (slow : Rate (fun j => p.single r P j) 0) :
    ∃ Q : E[X], Q.Monic ∧ Q.map c.emb = P.map ι ∧
      ∀ᶠ j in atTop, ∀ u a, Spot P p r j u a → (a : E) = u * top Q j := by
  obtain ⟨z, hz⟩ := agree r h
  obtain ⟨T, ht, windows⟩ := samples P p r h.slow slow
  have some : ∀ᶠ j in atTop, ∃ u, Window P p r j u :=
    windows.mono fun _ w => w.1.imp fun _ => And.left
  obtain ⟨a, pos, beats, prec⟩ := h.precRoom ht
  have t : Tracks (fun i : I => ι (P.coeff i)) (fun j => ι (top P j))
      (fun j => c.emb (z j)) a := by
    refine ⟨h.deg, fun i => (P.coeff i).property, ?_, ?_, fun j => (top P j).property, ?_, pos, beats, ?_⟩
    · simp [h.monic.coeff_natDegree]
    · intro j
      rw [run_map ι (fun i : I => P.coeff i), top_rel h.monic, map_zero]
    · intro j l
      rw [top_early h.monic l]
      split <;> simp
    · filter_upwards [windows, prec, hz] with j w g hj
      obtain ⟨u, win, low⟩ := w.1
      obtain ⟨b, hb⟩ : ∃ b, Spot P p r j u b := win 0 (Nat.zero_le _)
      have qpos : 0 < q K := by unfold q; exact_mod_cast (resChar K).property.pos
      exact ((hb.prec (hj u b hb)).trans
        (mul_le_mul_of_nonneg_right low (by positivity))).trans g.le
  obtain ⟨Q, hq, e, ev⟩ := rigid h.monic t (relation h some hz)
  refine ⟨Q, hq, e, ?_⟩
  filter_upwards [ev, hz] with j eq z
  rwa [eq]

end OAI.NumberTheory.Langlands.WeightMonodromy.HighDigits.Hankel
