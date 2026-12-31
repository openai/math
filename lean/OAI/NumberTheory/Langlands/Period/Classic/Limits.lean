module
public import OAI.NumberTheory.Langlands.Period.Classic.Crystalline
public import OAI.NumberTheory.Langlands.Period.Classic.DeRham
public import OAI.NumberTheory.Langlands.BdRPlus.Jet

/-!
# Classical embedding of Acris determined by limits
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology

variable {p : ℕ} [Fact p.Prime]
variable [Theory] [WittData]

variable [Theta] [TLaws] [Divisors] [PeriodRings] [PeriodRingModel] [PeriodRealization]

/-- Convergence in jets, using p-adic lattice image of Ainf. -/
def WeakLimit (f : ℕ → BdRPlus p) (x : BdRPlus p) : Prop :=
  ∀ d m : ℕ, ∀ᶠ n in atTop, deRham.integral d (scale p m • (x - f n))

namespace WeakLimit

section
omit [Divisors]

lemma jet_norm {d : ℕ} {x : BdRPlus p} (h : deRham.integral d x) :
    ‖BdRPlus.jet p d x‖ ≤ 1 := by
  obtain ⟨a,h⟩ := h
  rw [← BdRPlus.jet_eq] at h
  rw [h,BdRPlus.ofAinf_apply,BdRPlus.jet_ofCircle]
  exact (BdRPlus.norm_proj_le ..).trans (B.norm_ofWitt_le ..)

lemma tendsto {f x} (h : WeakLimit (p:=p) f x) (d) :
    Tendsto (fun n => BdRPlus.jet p d (f n)) atTop (𝓝 (BdRPlus.jet p d x)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε pos
  obtain ⟨m,hm⟩ := ((decay p).eventually (gt_mem_nhds pos)).exists
  filter_upwards [h d m] with n hn
  rw [dist_comm,dist_eq_norm,← map_sub]
  refine lt_of_le_of_lt ?_ hm
  have le := jet_norm hn
  have : (0:ℝ) < p := zero_lt_one.trans (one_lt_p p)
  rw [map_smul,norm_smul,scale,norm_inv,norm_pow,Padic.norm_p,
    inv_mul_le_iff₀ (by positivity),mul_one] at le
  exact le

theorem unique {f x y} (hx : WeakLimit (p:=p) f x) (hy : WeakLimit f y) : x = y :=
  (BdRPlus.dvr p).sep_sub (fun d => (BdRPlus.jet_eq ..).mp
    (tendsto_nhds_unique (hx.tendsto d) (hy.tendsto d)))

end

theorem of_circle {f : ℕ → deRham.circle p} {x}
    (h : Tendsto f atTop (𝓝 x)) :
    WeakLimit (fun n => BdRPlus.ofCircle p (f n)) (BdRPlus.ofCircle p x) := by
  intro d m
  have hs : Tendsto (fun n => scale p m • (x - f n)) atTop (𝓝 0) := by
    simpa using (h.const_sub x).const_smul (scale p m)
  filter_upwards [hs.eventually (deRham.eventual_integral d)] with n hn
  rwa [← map_sub,← map_smul]

end WeakLimit

abbrev resCircle (p : ℕ) [Fact p.Prime] : W p →ₐ[ℚ_[p]] deRham.circle p :=
  B.res p _ (Region.unit_le Build.tail_one)

def embedPlus (p : ℕ) [Fact p.Prime] : plus p →ₐ[ℚ_[p]] BdRPlus p :=
  (BdRPlus.ofCircle p).comp ((resCircle p).comp (plus p).val)

omit [Divisors] [TLaws] in
lemma embedPlus_map (x) :
    algebraMap (BdRPlus p) (BdR p) (embedPlus p x) = C.embed p (C.ofPlus p x) := rfl

omit [Divisors] in
lemma embedPlus_injective (p : ℕ) [Fact p.Prime] :
    Function.Injective (embedPlus p) := fun x y h =>
  C.ofPlus_injective p (C.embed_injective p (by rw [← embedPlus_map, ← embedPlus_map,h]))

theorem limit (f : ℕ → Q p) (x : plus p)
    (hx : Tendsto (fun n => incl p (f n)) atTop (𝓝 x.val)) :
    WeakLimit (fun n => deRham.map p (f n)) (embedPlus p x) := by
  have eq : (fun n => deRham.map p (f n)) =
      fun n => BdRPlus.ofCircle p (resCircle p (incl p (f n))) := by
    funext n
    rw [resCircle,incl,B.res_ofLaurent]
    rfl
  rw [eq]
  exact WeakLimit.of_circle ((B.continuous_res.tendsto _).comp hx)

theorem zero_iff {f : ℕ → Q p} (hf : Cauchy f) :
    WeakLimit (fun n => deRham.map p (f n)) 0 ↔ Null f := by
  obtain ⟨x,hx⟩ := hf.exists_limit
  let y : plus p := ⟨x,plus_of_mem (show x ∈ Acris p from ⟨f,hf,hx⟩)⟩
  rw [← hf.zero_iff]
  constructor
  · intro h
    have e : y = 0 := embedPlus_injective p (by rw [map_zero]; exact (limit f y hx).unique h)
    have : x = 0 := congrArg Subtype.val e
    rwa [← this]
  · intro h
    rw [← map_zero (embedPlus p)]
    exact limit f 0 h

/-- The completed divided-power limits in B_dR⁺ land in the classical
crystalline ring; Frobenius is via Frobenius on the approximations. -/
theorem exists_pair {f : ℕ → Q p} (hf : Cauchy f) :
    ∃ a b : BdRPlus p, WeakLimit (fun n => deRham.map p (f n)) a ∧
      WeakLimit (fun n => deRham.map p (Laurent.frob (f n))) b ∧
      ∃ x, C.embed p x = algebraMap _ _ a ∧
        C.embed p (C.F p x) = algebraMap _ _ b := by
  obtain ⟨x,hx⟩ := hf.exists_limit
  let y : plus p := ⟨x,plus_of_mem (show x ∈ Acris p from ⟨f,hf,hx⟩)⟩
  have hF : Tendsto (fun n => incl p (Laurent.frob (f n))) atTop (𝓝 (phi p x)) := by
    simp_rw [← phi_incl]
    exact (B.continuous_phi.tendsto _).comp hx
  exact ⟨_,_, limit f y hx, limit _ (C.Fplus p y) hF,C.ofPlus p y,rfl,by rw [C.F_ofPlus]; rfl⟩

/-- B_cris is generated over ℚp by 1/t and the completed limits. -/
theorem generation (S : Subalgebra ℚ_[p] (BdR p)) :
    crystalline p ≤ S ↔
      (BdR.t p)⁻¹ ∈ S ∧
      ∀ f, Cauchy f → ∀ x, WeakLimit (fun n => deRham.map p (f n)) x →
        algebraMap (BdRPlus p) (BdR p) x ∈ S := by
  have ne : BdR.t p ≠ 0 := BdR.t_ne_zero p
  constructor
  · intro le
    constructor
    · apply le; refine ⟨1,?_⟩
      rw [Cleared,pow_one,mul_inv_cancel₀ ne]
      exact one_mem _
    · intro f hf x hx
      obtain ⟨a,_,ha,_,y,e,_⟩ := exists_pair hf
      rw [hx.unique ha, ← e]
      exact le y.property
  · rintro ⟨ht,h⟩
    let g : W p →ₐ[ℚ_[p]] BdR p := Build.germ p Build.tail_one
    have le : plus p ≤ S.comap g := by
      rw [plus,Algebra.adjoin_le_iff]
      intro x hx
      let y : plus p := ⟨x,plus_of_mem hx⟩
      obtain ⟨f,hf,hx'⟩ := hx
      exact h f hf _ (limit f y hx')
    rintro z ⟨n,y,hy⟩
    have e : z = (BdR.t p)⁻¹ ^ n * liftDR p y := by
      rw [show liftDR p y = _ from hy,inv_pow,inv_mul_cancel_left₀ (pow_ne_zero _ ne)]
    rw [e]
    exact S.mul_mem (S.pow_mem ht _) (le y.property)

omit [TLaws] [Divisors] in
lemma embed_tplus :
    embedPlus p (tplus p) = BdRPlus.t p := by
  apply IsFractionRing.injective _ (BdR p)
  exact lift_t

omit [Theta] [TLaws] [Divisors] [PeriodRings] [PeriodRingModel] [PeriodRealization] in
lemma broad_integral (x) :
    ∃ n : ℕ, (p:ℚ_[p])^n • broad p x ∈ Acris p := by
  obtain ⟨y,rfl⟩ := (B.frob p _).surjective x
  rw [← phi_broad]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ‖broad p y‖ (gtOne p)
  refine ⟨n,?_⟩
  rw [← map_smul]
  apply phi_small
  rw [norm_smul,norm_pow,Padic.norm_p,inv_pow]
  exact (inv_mul_le_one₀ (pow_pos (pos p) n)).mpr hn.le

theorem t_completed (p : ℕ) [Fact p.Prime] :
    ∃ n : ℕ, ∃ f, Cauchy f ∧
      WeakLimit (fun i => deRham.map p (f i)) ((p:ℚ_[p]) ^ n • BdRPlus.t p) := by
  obtain ⟨n,f,hf,h⟩ := broad_integral (p:=p) (t ..)
  refine ⟨n,f,hf,?_⟩
  rw [← embed_tplus, ← map_smul]
  exact limit _ _ h

omit [Theory] [WittData] [Theta] [TLaws] [Divisors]
  [PeriodRings] [PeriodRingModel] [PeriodRealization] in
lemma frob_integral {x : Q p} (h : Bound x) : Bound (Laurent.frob x) := by
  intro i
  rw [Laurent.digit_frob,norm_pow]
  exact (h i).mono le_rfl (pow_le_of_le_one (norm_nonneg _) (x.digit i).property
    (Fact.out : p.Prime).ne_zero)
