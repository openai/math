module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Core.ScoreE
public import OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted.Start

/-!
# Playing with E bands

Given actual bounded denominators. Prefix lengths for main prompts
are offset enough to absorb height; helper prompts have the same
source and target prefix lengths but occur on the earlier band.
We may take the two band indices of the form a² and a.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted

open _root_.NumberField Real _root_.Filter ArithmeticGeometry.Langlands.WeilHeightFacts

namespace Core

open ArithmeticGeometry.Langlands

variable {p : ℕ} [Fact p.Prime] {c : Core p}

/-- Successful band of exact prompts. -/
def Exact (c : Core p) (B : ℝ) (I : Ideal (𝓞 c.E)) (m : ℕ) (D δ : ℝ) : Prop :=
  Trim (start p m) D δ fun q => ∃ a,
    c.emb a = c.j (c.trace q) ∧ weilHeight a ≤ B * m ∧
      ∀ x : 𝓞 c.E, x ∈ I → IsIntegral ℤ (a * x)

variable [WeilHeightFacts]

lemma Small.exact (h : c.Small) (d : BoundedDen c.obs (primeDensityPlaces ℚ)) :
    ∃ B ≥ 0, ∃ I : Ideal (𝓞 c.E), I ≠ ⊥ ∧
      ∀ D δ, 1 ≤ D → 0 < δ → ∀ᶠ m in atTop, c.Exact B I m D δ := by
  obtain ⟨_,_,A,g⟩ := h.height
  obtain ⟨n,hn,hi⟩ := d
  -- Use denominator of γ/n
  obtain ⟨I,hI,den,-⟩ := weilHeight_denomIdeal (c.γ / n)
  have hz := weilHeight_nonneg c.γ
  have hp := log_pos (p_one p)
  refine ⟨max A 0 * (200*log p) + weilHeight c.γ, by positivity,
    I,hI,fun D δ hD hδ => ?_⟩
  filter_upwards [trim_start p hD hδ ((g.and h.values).and hi),
    start_window p D,eventually_ge_atTop 1] with m tm win m1
  refine tm.mono fun q hq good => ?_
  obtain ⟨v,rfl⟩ := FinPlace.p_surjective (K := ℚ) q
  obtain ⟨⟨⟨-,hv⟩, z, e⟩,hi⟩ := good v rfl
  rw [FinPlace.q_rat, ← e, weilHeight_map] at hv
  refine ⟨z * c.γ, by rw [map_mul, e, trace_eq], ?_, fun x hx => ?_⟩
  · rw [add_mul,mul_assoc]
    exact (weilHeight_mul_le (Algebra.IsAlgebraic.isAlgebraic z)
      (Algebra.IsAlgebraic.isAlgebraic _)).trans
        (add_le_add (hv.trans (mul_le_mul (le_max_left ..)
          (win _ hq) (log_nonneg ((start_ge_one ..).trans hq.1)) (le_max_right ..)))
          (le_mul_of_one_le_right hz (by exact_mod_cast m1)))
  · have hi' : IsIntegral ℤ ((n : c.E) * z) :=
      (isIntegral_algHom_iff c.emb.toIntAlgHom c.emb.injective).mp (by
        change IsIntegral ℤ (c.emb _)
        rwa [map_mul, map_natCast,e])
    have hn' : (n : c.E) ≠ 0 := by exact_mod_cast hn.ne'
    rw [show z * c.γ * x = (n*z) * ((c.γ/n)*x) by field_simp]
    exact hi'.mul ((den x).mp hx)

variable {B ε D δ : ℝ}

private theorem receiptE {a : ℕ} {s : Stage}
    {I : Ideal (𝓞 c.E)} (r : Shelf c)
    (ha : s.m = a^2) (hlt : s.kx < s.ky)
    (hB : 0 ≤ B) (hI : I ≠ ⊥)
    (aux : c.Exact B I a D δ) (main : c.Exact B I s.m D δ)
    (small : 4 * Module.finrank ℚ c.E * (log (24*r.C) + B*a) ≤ ε*s.b)
    (paid : r.budget I ≤ ε*s.b)
    (deep : Module.finrank ℚ c.E * (B*s.m) ≤
      (s.ky - (s.kx:ℝ)) * log r.codec.base) :
    Nonempty (c.Receipt s ε D δ) := by
  have same {k : ℕ} (le : k ≤ s.b)
      {u : integers c.K} {x : c.E} (e : c.emb x = c.j u)
      (hx : weilHeight x ≤ B*a) :
      (r.slip le).cost (r.slip le) u ≤ ε*s.b :=
    (r.cost le e).trans (le_trans (by gcongr) small)
  have e1 : c.emb 1 = c.j ((1 : integers c.K) : c.K) := by simp
  have h1 : weilHeight (1 : c.E) ≤ B*a := by rw [weilHeight_one]; positivity
  refine ⟨⟨a, by rw [ha]; exact Nat.le_self_pow (by decide) _, ha.le,
    fun e => (hlt.ne e).elim,
    r.slip (s.kx_le.trans s.ky_lt.le), r.slip s.ky_lt.le,
    same _ e1 h1,same _ e1 h1,
    aux.mono ?_,main.mono ?_⟩⟩
  · rintro q - ⟨x,e,hx,-⟩
    exact same _ e hx
  · rintro q - ⟨x,e,hx,hi⟩
    exact (r.cost_deep _ _ e hI hi
      ((mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)).trans deep)).trans paid

omit [WeilHeightFacts] in
private lemma eventual_quad (A B C : ℝ) (h : 0 < ε) :
    ∀ᶠ a : ℕ in atTop, C * (A + B*a) ≤ ε * ↑(a^2) := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop ((|C*A| + C*B) / ε)),
    eventually_ge_atTop 1] with a ha a1
  rw [Nat.cast_pow]
  have k := le_mul_of_one_le_right (abs_nonneg (C*A)) (show (1:ℝ) ≤ a by exact_mod_cast a1)
  linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ h).mp ha) (Nat.cast_nonneg a),
    (le_abs_self _).trans k]

theorem Small.testedE (h : c.Small) (d : BoundedDen c.obs (primeDensityPlaces ℚ))
    {z : Store} {P : Blocks p} (g : c.Accepts z P) :
    TestedE z.arsenal P := by
  obtain ⟨D,hD,g⟩ := g
  obtain ⟨B,hB,I,hI,good⟩ := h.exact d
  obtain ⟨r⟩ := c.shelf
  have lp := log_pos r.codec.one_lt_base
  obtain ⟨n,hn⟩ := exists_nat_gt (Module.finrank ℚ c.E * B / log r.codec.base)
  have pos : 0 < n := Nat.cast_pos.mp (lt_of_le_of_lt (by positivity) hn)
  apply Store.testedE _ _ n pos
  intro l κ hl hk ε he M
  obtain ⟨δ,hδ,g⟩ := g ε he
  have both := good D δ hD hδ
  have prep := g.and (both.and ((eventually_ge_atTop 2).and
    ((eventually_ge_atTop M).and ((eventually_ge_atTop κ).and
      (((tendsto_natCast_atTop_atTop (R := ℝ)).const_mul_atTop he).eventually
        (eventually_ge_atTop (r.budget I)))))))
  have sq_top : Tendsto (fun a : ℕ => a^2) atTop atTop :=
    tendsto_atTop_mono (fun _ => Nat.le_self_pow (by decide) _) tendsto_id
  obtain ⟨a,aux,small,play,main,two,ma,big,paid⟩ := (both.and
    ((eventual_quad (log (24*r.C)) B (4 * Module.finrank ℚ c.E) he).and
      (sq_top.eventually prep))).exists
  obtain ⟨s,ha,hs⟩ := Stage.exists_E hl hk two
  have eq : s.kx + n * s.m = s.ky := by
    rw [hs.kx,hs.ky, ← add_mul, Nat.sub_add_cancel (by omega)]
  have kxy := Nat.le_mul_of_pos_left s.m pos
  have y := s.ky_lt
  have mpos := s.m_pos
  have eb : ε * ↑(a^2) ≤ ε * s.b :=
    mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (by omega)) he.le
  refine ⟨s,ha.symm ▸ ma,hs,play s ha ?_ (by omega)
    (receiptE r ha (by omega) hB hI aux (ha.symm ▸ main)
      (small.trans eb) (paid.trans eb) ?_).some⟩
  · rw [hs.b,sq,ha]; exact Nat.mul_le_mul_right _ big
  · rw [← eq,Nat.cast_add,Nat.cast_mul,add_sub_cancel_left]
    linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ lp).mp hn.le)
      (Nat.cast_nonneg s.m)]

end Core
end OAI.NumberTheory.Langlands.WeightMonodromy.Hodge.Weighted
