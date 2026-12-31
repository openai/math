module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica.Encore
import OAI.NumberTheory.Langlands.WeightMonodromy.LT.Desk
import OAI.NumberTheory.Langlands.TranslatesBasic

/-!
# A lane supplier constructs a vault
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica

open ArithmeticGeometry.Langlands

open Real _root_.Filter

open Frequency _root_.OAI.NumberTheory.Langlands.WeightMonodromy.LT _root_.NumberField RankMotion

private lemma enlarge {α : ℝ} {a : FinPlace ℚ → ℂ} {C : ℝ}
    (h : ∀ᶠ p in cofinite, ‖a p‖ ≤ C * (p.q : ℝ)^α) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ p, ‖a p‖ ≤ D * (p.q : ℝ)^α := by
  obtain ⟨s,small,off⟩ := eventually_iff_exists_mem.mp h
  obtain ⟨b,upper⟩ := (Set.Finite.image (fun p => ‖a p‖ / (p.q : ℝ)^α) small).bddAbove
  refine ⟨max 0 (max C b), le_max_left .., fun p => ?_⟩
  have t : (0:ℝ) < p.q := by exact_mod_cast zero_lt_one.trans p.one_lt_q
  rw [← div_le_iff₀ (by positivity)]
  refine le_trans ?_ (le_max_right ..)
  by_cases hp : p ∈ s
  · exact ((div_le_iff₀ (by positivity)).mpr (off p hp)).trans (le_max_left ..)
  exact (upper ⟨p,hp,rfl⟩).trans (le_max_right ..)

open IntermediateField in
private lemma slate :
    ∀ᶠ E : LField in atTop, ∀ i : E →+* ℂ, ∃ S : Slate E, S.emb = i := by
  obtain ⟨x,h⟩ := IsAlgClosed.exists_pow_nat_eq (-1:AlgClosure ℚ) (by decide : 0 < 2)
  let F : LField := ⟨ℚ⟮x⟯, adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral _)⟩
  have xm : x ∈ F.subfield := mem_adjoin_simple_self _ _
  filter_upwards [eventually_ge_atTop F] with E le i
  obtain ⟨y,rfl⟩ := LField.mem_subfield.mp (LField.subfield_le.mpr le xm)
  have e : y^2 = -1 := E.emb.injective (by simpa)
  have ii : i y ^ 2 = Complex.I ^ 2 := by rw [← map_pow,e,map_neg,map_one,Complex.I_sq]
  obtain ⟨z,hz⟩ : ∃ z, i z = Complex.I := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp ii with eq|eq
    · exact ⟨_,eq⟩
    · exact ⟨-y, by rw [map_neg,eq,neg_neg]⟩
  refine ⟨⟨i,⟨z,?_⟩,hz⟩,rfl⟩
  change IsIntegral ℤ z
  rw [← isIntegral_algHom_iff i.toIntAlgHom i.injective]
  change IsIntegral ℤ (i z)
  rw [hz]
  exact ⟨_, Polynomial.monic_X_pow_add_C (n:=2) 1 (by decide), by simp⟩

variable {F : Type} [Field F] [NumberField F]

private lemma expand {Z : Type} [Field Z] [IsAlgClosed Z]
    (j : F →+* AlgClosure ℚ) (q : F →+* Z) :
    ∃ σ : AlgClosure ℚ →+* Z, ∀ x, σ (j x) = q x := by
  let := j.toAlgebra
  let := q.toAlgebra
  have : Algebra.IsAlgebraic F (AlgClosure ℚ) := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  let σ : AlgClosure ℚ →ₐ[F] Z := IsAlgClosed.lift
  exact ⟨σ.toRingHom, σ.commutes⟩

private lemma breeze {α : ℝ} {a : FinPlace ℚ → ℂ} (b : Blowing a α) :
    ¬ (∀ᶠ p in cofinite, a p = 0) := by
  rintro h
  obtain ⟨s,small,off⟩ := eventually_iff_exists_mem.mp h
  obtain ⟨A,cut⟩ := (Set.Finite.image (fun p => log p.q) small).bddAbove
  obtain ⟨μ,hμ,t⟩ := b 1 (by decide)
  obtain ⟨T,q,l,⟨tt,tq,_⟩,⟨lanes⟩⟩ := t (max 2 (A+μ+1)) (le_max_left ..)
  have tu : 2 ≤ T := (le_max_left ..).trans tt
  have pos : 0 < q :=
    lt_of_lt_of_le (mul_pos (by positivity) (log_pos (by linarith))) tq
  obtain ⟨ρ,u,v⟩ := lanes.peak 0 0 (by simpa using (exp_pos _).le)
  have y := v 0
  rw [ite_eq_left rfl] at y
  have vanish (p) : ((log p.q / p.q : ℝ) : ℂ) * a p *
      lanes.lane 0 (log p.q+0) = 0 := by
    by_cases h : p ∈ s
    · simp [off p h]
    rw [lanes.compact, mul_zero]
    have : log p.q ≤ A := cut ⟨p,h,rfl⟩
    linarith [neg_le_abs (log p.q + 0 - T), le_max_right (2:ℝ) (A+μ+1)]

  simp only [vanish, tsum_zero, zero_sub,norm_neg,u,one_le_exp_iff] at y
  linarith

/-- Public seams for the lane contradiction. -/
@[expose] public def Scalar : Prop :=
  ∀ {E K : Type} [Field E] [NumberField E] [NontriviallyNormedField K] [LocalFld K]
    [IsUltrametricDist K] (c : Codec E K) (R : Rows (AbsGal ℚ) K), Curtains c R

public theorem organ [Panel.EvalAPI] [Panel.BookAPI] [PairStair]
    (mirror : CP.Mirrored) (pad : SparsePadding.{0}) (walk : WalkTheorem)
    (chart : ChartTheorem) (peaks : Peaks) (scalar : Scalar) (towers : CP.Towers) :
    DGeneral := by
  intro Φ α a p _ F _ _ q ι f family data prem
  by_contra fail
  obtain ⟨_,_,g⟩ := data.growth
  have blowing : Blowing a α := by
    intro k pos
    obtain ⟨μ,hμ,w⟩ := peaks Φ α a (enlarge g) family prem fail k pos
    refine ⟨μ,hμ, fun C hc => ?_⟩
    obtain ⟨T,q,l,t,u,v,r,s,e⟩ := w C hc
    exact ⟨T,q,l,⟨t,u,v,r,s⟩,e⟩
  have hf : FrobeniusFunction f := ⟨data.continuous,data.central,data.finite,data.ramified⟩
  obtain ⟨D,hD,growth⟩ := enlarge g
  obtain ⟨m,hm,B,hB,values⟩ := data.lift
  let f' := (m : QpBar p) • f
  have hr : FrobeniusFunction f' := hf.smul _
  have nz : f' ≠ 0 := by
    intro eq
    apply breeze blowing
    filter_upwards [values] with v hv
    obtain ⟨z,_,e,r,_⟩ := hv
    have t : (m:QpBar p) * f v.aFrob = 0 := congrFun eq v.aFrob
    rw [e] at t
    rw [r, (map_eq_zero q).mp ((mul_eq_zero.mp t).resolve_left (by exact_mod_cast hm.ne')), map_zero]
  let j := (IsAlgClosed.lift : F →ₐ[ℚ] AlgClosure ℚ).toRingHom
  obtain ⟨σ,e⟩ := expand j q
  obtain ⟨θ,r⟩ := expand j ι
  obtain ⟨E,le,sl,⟨d⟩⟩ := ((eventually_ge_atTop (LField.ofEmb j)).and
    (slate.and (eventually_desk σ hr nz))).exists
  obtain ⟨S,eq⟩ := sl (θ.comp E.emb)
  let J := LField.mapEmb le
  have here z : σ (E.emb (J z)) = q z := by rw [LField.emb_mapEmb,e]
  have there z : S.emb (J z) = ι z := by rw [eq,RingHom.comp_apply,LField.emb_mapEmb,r]
  -- Compile the arithmetic data.

  let factor := d.γ * (m:E)
  have ne : factor ≠ 0 := mul_ne_zero d.nz (by exact_mod_cast hm.ne')
  let H := max (B + house factor) (max D (|α| + 2))
  have offered : ∀ᶠ v : FinPlace ℚ in cofinite, ∃ x : 𝓞 E,
      d.R.coeff v.aFrob = d.c.emb x ∧
      S.emb x = S.emb factor * a v ∧
      house (x:E) ≤ exp (H * (1 + log v.q)) := by
    filter_upwards [values] with v hv
    obtain ⟨z,zi,ve,ar,zh⟩ := hv
    have s : f' v.aFrob = σ (E.emb (J (m*z))) := by
      rw [here,map_mul,map_natCast,← ve]; rfl
    have i : IsIntegral ℤ (d.γ * J (m*z)) := by
      simpa only [Nat.cast_one, one_mul] using d.integral _ _ 1 s
        (by rw [Nat.cast_one,one_mul]; exact zi.map J.toIntAlgHom)
    refine ⟨⟨_,i⟩, d.local_eq s, ?_, ?_⟩
    · change S.emb (_ * J _) = _
      rw [map_mul (f := J),map_natCast,← mul_assoc,map_mul,there, ar]
    · change house (d.γ * J (m*z)) ≤ _
      rw [map_mul,map_natCast,← mul_assoc]
      have b : house (J z) ≤ exp (B * (1+log v.q)) := by
        rw [house, pi_norm_le_iff_of_nonneg (exp_pos _).le]
        exact fun τ => le_trans (le_max_right 1 ‖τ (J z)‖)
          ((log_le_iff_le_exp (by positivity)).mp (zh (τ.comp J)))
      have one : 1 ≤ 1+log v.q := le_add_of_nonneg_right (log_nonneg (by exact_mod_cast v.one_lt_q.le))
      refine (house_mul_le factor _).trans ?_
      calc
        _ ≤ exp (house factor) * exp (B * (1 + log v.q)) := mul_le_mul
          ((le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _))
          b (house_nonneg _) (exp_pos _).le
        _ ≤ _ := by
          rw [← exp_add,exp_le_exp]
          exact le_trans
            (by nlinarith [house_nonneg factor])
            (mul_le_mul_of_nonneg_right (show B + house factor ≤ H from le_max_left ..)
              (by linarith))
  obtain ⟨set,cof,on⟩ := eventually_iff_exists_mem.mp offered
  choose! x val arch bound using on
  obtain ⟨bad,widen,fin,⟨tower⟩⟩ := towers d.R (d.finite hr) setᶜ cof
  have ok v (h : v ∉ bad) : v ∈ set := by_contra fun e => h (widen e)
  exact encore mirror pad walk chart (scalar d.c d.R)
    { high := le_trans (le_max_right ..) (le_max_right ..)
      x := x
      factor := S.emb factor
      nz := (map_ne_zero S.emb).mpr ne
      local_eq v h := val v (ok v h)
      arch v h := arch v (ok v h)
      height v h := bound v (ok v h)
      size v := (growth v).trans (by
        rw [rpow_def_of_pos (by exact_mod_cast zero_lt_one.trans v.one_lt_q), mul_comm _ α]
        exact mul_le_mul_of_nonneg_right ((le_max_left ..).trans (le_max_right ..)) (exp_pos _).le)
    : Vault d.c d.R S bad α a H } fin tower blowing

end OAI.NumberTheory.Langlands.WeightMonodromy.Harmonica
