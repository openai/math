module

public import OAI.NumberTheory.RankCircuits.PF.Cold
public import OAI.NumberTheory.RankCircuits.Place.PadicAbsoluteValue
public import OAI.NumberTheory.RankCircuits.Place.Product
import Mathlib.Algebra.Category.Grp.Injective

@[expose] public section
noncomputable section
set_option backward.isDefEq.respectTransparency false

namespace OAI.NumberTheory.RankCircuits.PF
open OAI.NumberTheory.Transcendence.Tensor

open Real (log exp)

variable {V S A X Y Z K : Type} [Field K] {P : Market V S}


open Module NumberField


lemma extend_character {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (f : A →+ B) (χ : A →+ UnitAddCircle) (h : ∀ a, f a = 0 → χ a = 0) :
    ∃ ψ : B →+ UnitAddCircle, ∀ a, ψ (f a) = χ a := by
  let u := QuotientAddGroup.lift f.ker χ (fun _ => h _)
  have := (Baer.of_divisible UnitAddCircle).injective
  obtain ⟨v,hv⟩ := Injective.out (QuotientAddGroup.kerLift f).toIntLinearMap
    (QuotientAddGroup.kerLift_injective f) u.toIntLinearMap
  exact ⟨v.toAddMonoidHom, fun a => hv (a : A ⧸ f.ker)⟩


section normed

variable {E : Type} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

lemma detect_one (x : E) (hx : 2 ≤ ‖x‖) (c : UnitAddCircle) :
    ∃ ψ : E →+ UnitAddCircle, ψ x = c ∧ ∀ y, ‖ψ y‖ ≤ ‖y‖ / 2 := by
  obtain ⟨g,hg,hxg⟩ := exists_dual_vector ℝ x (by cash)
  change g x = ‖x‖ at hxg
  let r : ℝ := AddCircle.equivIco 1 0 c
  have hr : 0 ≤ r ∧ r < 0+1 := (AddCircle.equivIco 1 0 c).property
  let u := r / ‖x‖
  refine ⟨res.comp ((AddMonoidHom.mulLeft u).comp g.toLinearMap.toAddMonoidHom), ?_, ?_⟩
  · change res (u * g x) = _
    rw [hxg, show u * ‖x‖ = r from by cash]
    exact AddCircle.coe_equivIco
  intro y
  have h := g.le_opNorm y; rw [Real.norm_eq_abs,hg] at h
  apply (norm_res (u * g y)).trans
  rw [abs_mul, abs_of_nonneg (by cash : 0 ≤ u)]
  have : u ≤ 1/2 := by cash
  cash


lemma extend_spaced {A : Type} [AddCommGroup A] [FiniteDimensional ℝ E]
    (n : ℕ) (hn : finrank ℝ E ≤ n)
    (f : A →+ E) (χ : A →+ UnitAddCircle)
    (h : ∀ a, ‖f a‖ < 16 ^ n → f a = 0 ∧ χ a = 0) :
    ∃ ψ : E →+ UnitAddCircle, (∀ a, ψ (f a) = χ a) ∧ ∀ y, ‖ψ y‖ ≤ ‖y‖ := by
  induction n using Nat.strong_induction_on generalizing E χ with
  | h n ih =>
  by_cases trivial : ∀ a, f a = 0
  · exact ⟨0,fun a => (h a (by rw [trivial,norm_zero]; cash)).2.symm,fun y => by simp⟩
  push Not at trivial
  let R := {r | ∃ a, f a ≠ 0 ∧ r = ‖f a‖}
  let d := sInf R
  have low : ∀ r ∈ R, 16 ^ n ≤ r := by
    rintro _ ⟨a,ha,rfl⟩
    exact not_lt.mp fun hh => ha (h a hh).1
  have ne : R.Nonempty := ⟨_,trivial.choose,trivial.choose_spec,rfl⟩
  have hd : 16 ^ n ≤ d := le_csInf ne low
  have short y (hy : ‖f y‖ < d) : f y = 0 :=
    by_contradiction fun h => not_le.mpr hy (csInf_le ⟨_,low⟩ ⟨y,h,rfl⟩)
  obtain ⟨_,⟨a,ha,rfl⟩,hshort⟩ := exists_lt_of_csInf_lt ne (by cash : d < d+1)

  let D := ℝ ∙ f a
  have dim : finrank ℝ (E ⧸ D) < n := by
    have hr : finrank ℝ D = 1 := finrank_span_singleton ha
    have := D.finrank_quotient_add_finrank
    omega
  let m := n - 1
  have ex : (16:ℝ) ^ n = 16 ^ m * 16 := by rw [← pow_succ, show m+1=n by omega]
  have ep : (1:ℝ) ≤ 16 ^ m := one_le_pow₀ (by cash)
  obtain ⟨u,hu,bnd⟩ := detect_one (f a) (by cash [low _ ⟨a,ha,rfl⟩]) (χ a)

  let π := ((1/2:ℝ) • D.mkQ).toAddMonoidHom
  have normπ y : ‖π y‖ = ‖D.mkQ y‖ / 2 := by
    change ‖(1/2:ℝ) • D.mkQ y‖ = _
    rw [norm_smul, Real.norm_eq_abs]
    cash

  suffices ok : ∀ y, ‖(π.comp f) y‖ < 16 ^ m →
      (π.comp f) y = 0 ∧ (χ - u.comp f) y = 0 by
    obtain ⟨v,hv,bv⟩ := ih m (by omega) (E := E ⧸ D) (by omega) (π.comp f) (χ - u.comp f) ok
    refine ⟨u + v.comp π, fun y => ?_, fun y => ?_⟩
    · exact (add_eq_of_eq_sub' (hv y))
    apply (norm_add_le _ _).trans ((add_le_add (bnd y) (bv _)).trans ?_)
    rw [normπ]
    have : ‖D.mkQ y‖ ≤ ‖y‖ := Submodule.Quotient.norm_mk_le _ _
    cash

  intro y hy
  rw [AddMonoidHom.coe_comp, Function.comp_apply, normπ] at hy
  obtain ⟨z,hz,bz⟩ := Submodule.Quotient.norm_mk_lt (D.mkQ (f y)) zero_lt_one
  have he : f y - z ∈ D := (Submodule.Quotient.eq _).mp hz.symm
  obtain ⟨r,hr⟩ := Submodule.mem_span_singleton.mp he
  let b := y - round r • a
  have hz' : f b = 0 := by
    apply short
    have ee : f b = z + (r - round r) • f a := by
      rw [sub_smul, hr, Int.cast_smul_eq_zsmul]
      simp only [b,map_sub,map_zsmul]
      abel
    rw [ee]
    apply (norm_add_le ..).trans_lt
    rw [norm_smul, Real.norm_eq_abs]
    cash [abs_sub_round r,norm_nonneg (f a)]
  have hb := (h b (by rw [hz',norm_zero]; cash)).2
  have e : f y = round r • f a :=
    sub_eq_zero.mp (by rwa [← map_zsmul, ← map_sub])
  have e' : χ y = round r • χ a :=
    sub_eq_zero.mp (by rwa [← map_zsmul, ← map_sub])
  have p0 : π (f a) = 0 := by
    change (1/2:ℝ) • D.mkQ (f a) = _
    have : D.mkQ (f a) = 0 := (Submodule.Quotient.mk_eq_zero ..).mpr (Submodule.mem_span_singleton_self _)
    rw [this,smul_zero]
  constructor
  · rw [AddMonoidHom.comp_apply,e,map_zsmul,p0,zsmul_zero]
  simp [e,e',hu]

end normed

def ball (p : Nat.Primes) (β : ℝ) : AddSubgroup (Cp p) where
  carrier := {x | ‖x‖ < exp (-β)}
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x y).trans_lt (max_lt hx hy)
  zero_mem' := by simp [Real.exp_pos]
  neg_mem' := by simp

abbrev LocalCode (p : Nat.Primes) (β : ℝ) := Cp p ⧸ ball p β
def localMap (p : Nat.Primes) (β : ℝ) : Cp p →+ LocalCode p β := QuotientAddGroup.mk' _

lemma local_zero (p : Nat.Primes) (β : ℝ) (x : Cp p) :
    localMap p β x = 0 ↔ ‖x‖ < exp (-β) :=
  QuotientAddGroup.eq_zero_iff _

lemma local_admits {p : Nat.Primes} {β : ℝ} (χ : LocalCode p β →+ UnitAddCircle) :
    Admits (NormedField.toAbsoluteValue _) (χ.comp (localMap p β)) β := by
  intro x
  change ‖χ (localMap p β x)‖ ≤ exp β * ‖x‖
  rcases lt_or_ge ‖x‖ (exp (-β)) with h|h
  · rw [(local_zero ..).mpr h, map_zero, norm_zero]
    positivity
  rw [Real.exp_neg] at h
  exact (circle_le_one _).trans (by cash [Real.exp_pos β])


lemma local_test (p : Nat.Primes) :
    ∃ χ : Cp p →+ UnitAddCircle, Admits (NormedField.toAbsoluteValue _) χ 0 ∧ 1/8 < ‖χ 1‖ := by
  let k := round ((p.val : ℝ) / 2)
  let r := (k : ℝ) / p.val
  let χ := res.comp ((AddMonoidHom.mulLeft r).comp (Int.castRingHom ℝ).toAddMonoidHom)
  let f := (localMap p 0).comp (Int.castRingHom _).toAddMonoidHom
  have hp : 2 ≤ (p.val : ℝ) := by exact_mod_cast p.prop.two_le
  have sep : 1/8 < ‖χ 1‖ := by
    change 1/8 < ‖((r * ((1:ℤ):ℝ) : ℝ) : UnitAddCircle)‖
    rw [Int.cast_one,mul_one,UnitAddCircle.norm_eq]
    rcases le_or_gt (round r) 0 with h|h <;> cash [abs_sub_round ((p.val:ℝ)/2)]
  have kernel (n : ℤ) (hn : f n = 0) : χ n = 0 := by
    have h := (local_zero p 0 n).mp hn; rw [neg_zero,Real.exp_zero] at h
    obtain ⟨t,rfl⟩ := not_not.mp (mt cp_norm_int_unit.mpr h.ne)
    change ((r * (((p.val:ℤ)*t : ℤ):ℝ) : ℝ) : UnitAddCircle) = 0
    rw [show r * _ = (((k*t:ℤ)):ℝ) from by cash]
    rw [← norm_eq_zero, UnitAddCircle.norm_eq, round_intCast, sub_self, abs_zero]
  obtain ⟨ψ,hψ⟩ := extend_character f χ kernel
  exact ⟨_,local_admits ψ,by simpa [← hψ, f] using sep⟩


structure Air (K : Type) [Field K] where
  L : Type
  [field : Field L]
  σ : K →+* L
  v : AbsoluteValue L ℝ
  na : Bool
  nat : na = true → ∀ n : ℕ, v n ≤ 1
  arch : na = false → ∀ n : ℕ, v n = n
  test : ∃ χ : L →+ UnitAddCircle, Admits v χ 0 ∧ 1/8 < ‖χ 1‖

attribute [instance] Air.field

def warm : Place K → Air K
  | .arch σ =>
    { L := ℂ
      σ := σ
      v := NormedField.toAbsoluteValue ℂ
      na := false
      nat := by simp
      arch := fun _ n => Complex.norm_natCast n
      test := ⟨fourier (1/3), by
        intro z
        change ‖res (1/3 * z.re)‖ ≤ exp 0 * ‖z‖
        rw [Real.exp_zero]
        exact (norm_res _).trans (by cash [Complex.abs_re_le_norm z]), fourier_test⟩ }
  | .fin e =>
    { L := Cp e.1
      σ := e.2
      v := cpAbsoluteValue e.1
      na := true
      nat := fun _ => cpAbsoluteValue_nat_le_one e.1
      arch := by simp
      test := local_test _ }

variable [NumberField K]


def arch0 (K : Type) [Field K] [NumberField K] : Arch K := Classical.ofNonempty

def cold (K : Type) [Field K] [NumberField K] : Air K where
  L := ℂ
  σ := arch0 K
  v := OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV ℂ
  na := true
  nat := by
    intro _ n
    rcases eq_or_ne n 0 with rfl|h <;> simp [OAI.NumberTheory.ExtendedRiemannHypothesis.trivAV, *]
  arch := by simp
  test := ⟨_,admits_trivial _,fourier_test⟩

private def ia : Arch K ↪ Place K := ⟨_, fun _ _ => Place.arch.inj⟩
private def ip : FinPlace K ↪ Place K := ⟨_, fun _ _ => Place.fin.inj⟩

@[no_expose] def spots (s : Finset (FinPlace K)) : Finset (Place K) :=
  Finset.disjUnion (Finset.univ.map ia) (s.map ip) (by simp [Finset.disjoint_left,ia,ip])

lemma sum_spots {G : Type*} [AddCommMonoid G] (s : Finset (FinPlace K)) (f : Place K → G) :
    ∑ w ∈ spots s, f w = (∑ σ, f (.arch σ)) + ∑ v ∈ s, f (.fin v) := by
  rw [spots, Finset.sum_disjUnion, Finset.sum_map, Finset.sum_map]; rfl

@[simp] lemma spots_arch (s : Finset (FinPlace K)) (σ : Arch K) : .arch σ ∈ spots s := by
  simp [spots,ia]
@[simp] lemma spots_fin (s : Finset (FinPlace K)) (v : FinPlace K) :
    .fin v ∈ spots s ↔ v ∈ s := by simp [spots,ia,ip]

lemma spots_ne (s : Finset (FinPlace K)) : (spots s).Nonempty := ⟨_,spots_arch s (arch0 K)⟩


lemma spots_log_nonneg (s : Finset (FinPlace K)) (x : 𝓞 K) :
    0 ≤ ∑ w ∈ spots s, log (w.abs x) := by
  classical
  let f (w : Place K) := log (w.abs x)
  have hf : (Function.support f).Finite := cofinite_log _
  let t := spots s ∪ hf.toFinset
  have e : ∑ w ∈ t, f w = 0 :=
    (finsum_eq_sum_of_support_subset f fun _ h => Finset.mem_union_right _
      (hf.mem_toFinset.mpr h)).symm.trans (finsum_log _)
  have hh : ∑ w ∈ t \ spots s, f w ≤ 0 := by
    apply Finset.sum_nonpos
    rintro (σ|v) h
    · simp at h
    exact Real.log_nonpos ((Place.fin v).abs.nonneg _) (finEmb_norm_le_one v.2 x)
  rw [Finset.sum_sdiff_eq_sub (show spots s ⊆ t from Finset.subset_union_left),e] at hh
  exact sub_nonpos.mp hh

def gap (K : Type) [Field K] [NumberField K] : ℝ :=
  16 ^ finrank ℝ (Arch K → ℂ)

private def assemble (a : Arch K → ℂ →+ UnitAddCircle)
    (b : ∀ v : FinPlace K, Cp v.1 →+ UnitAddCircle) :
    ∀ w : Place K, (warm w).L →+ UnitAddCircle
  | .arch σ => a σ
  | .fin e => b e

/-- Character decomposition for any tuple of budgets of sufficiently large sum. -/
lemma decompose (s : Finset (FinPlace K)) (β : Place K → ℝ)
    (hb : ∑ _ ∈ spots s, log (gap K) ≤ ∑ w ∈ spots s, β w)
    (χ : 𝓞 K →+ UnitAddCircle) :
    ∃ ψ : ∀ w : Place K, (warm w).L →+ UnitAddCircle,
      (∀ w ∈ spots s, Admits (warm w).v (ψ w) (β w)) ∧
      ∀ x, ∑ w ∈ spots s, ψ w ((warm w).σ (x:𝓞 K)) = χ x := by
  classical
  let D (σ : Arch K) := AddMonoidHom.mulLeft (exp (β (.arch σ)) : ℂ)
  let inc := (algebraMap (𝓞 K) K).toAddMonoidHom
  let F : 𝓞 K →+ (Arch K → ℂ) :=
    .pi fun σ => (D σ).comp (σ.toAddMonoidHom.comp inc)
  let loc (v : s) := localMap v.val.1 (β (.fin v))
  let G := AddMonoidHom.pi fun v => (loc v).comp (v.val.2.toAddMonoidHom.comp inc)

  have sep (x : 𝓞 K) (hx : G x = 0) (hx' : ‖F x‖ < gap K) : x = 0 := by
    by_contra ne
    have hg : 1 ≤ gap K := one_le_pow₀ (by cash)
    have : (∑ w ∈ spots s, (log (w.abs x) + β w)) < ∑ _ ∈ spots s, log (gap K) := by
      apply Finset.sum_lt_sum_of_nonempty (spots_ne s)
      intro w hw
      rw [add_comm, ← Real.exp_lt_exp, Real.exp_add, Real.exp_log (by cash : 0 < gap K),
        Real.exp_log (show 0 < w.abs (x:K) from w.abs.pos (fun h => ne (Subtype.ext h)))]
      cases w with
      | arch σ =>
        have := (norm_le_pi_norm (F x) σ).trans_lt hx'
        change ‖(exp (β (.arch σ)) : ℂ) * σ x‖ < gap K at this
        rwa [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)] at this
      | fin v =>
        have := (local_zero _ (β (.fin v)) (v.2 x)).mp
          (congrFun hx ⟨v,(spots_fin ..).mp hw⟩)
        rw [Real.exp_neg] at this
        rw [Place.fin_abs]
        cash [Real.exp_pos (β (.fin v))]

    rw [Finset.sum_add_distrib] at this
    cash [spots_log_nonneg s x]

  let i := G.ker.subtype
  obtain ⟨u,hu,bu⟩ := extend_spaced _ le_rfl (F.comp i) (χ.comp i) (fun a h => by
    have : a = 0 := Subtype.ext (sep a a.property h)
    simp [this])
  obtain ⟨v,hv⟩ := extend_character G (χ - u.comp F)
    (fun x hx => sub_eq_zero.mpr (hu ⟨x,hx⟩).symm)

  let a σ := u.comp ((AddMonoidHom.single (fun _ => ℂ) σ).comp (D σ))
  let b (e : s) :=
    (v.comp (AddMonoidHom.single
      (fun i : s => LocalCode i.val.1 (β (.fin i))) e)).comp (loc e)
  let ψ := assemble a (fun e => if h : e ∈ s then b ⟨e,h⟩ else 0)
  refine ⟨ψ, ?_, fun x => ?_⟩
  · rintro (σ|e) h
    · intro z; change ℂ at z
      apply (bu (Pi.single σ (D σ z))).trans
      rw [Pi.norm_single]
      change ‖(exp (β (.arch σ)) : ℂ) * (z:ℂ)‖ ≤ _
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
      exact le_rfl
    dsimp only [ψ,assemble]
    rw [dite_eq_left ((spots_fin ..).mp h)]
    apply local_admits

  rw [sum_spots, ← s.sum_attach]

  refine Eq.trans ?_ (show u (F x) + v (G x) = χ x from add_eq_of_eq_sub' (hv x))
  congr 1
  · rw [← Finset.univ_sum_single (F x), map_sum]; rfl
  rw [← Finset.univ_sum_single (G x), map_sum]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [ψ,assemble]
  rw [dite_eq_left e.property]
  rfl

end OAI.NumberTheory.RankCircuits.PF
