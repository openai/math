module

public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.GammaAlgorithmDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Extension
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.PIAdjoin
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.Algorithm
public import OAI.NumberTheory.Transcendence.MumfordTate.KZ.EffRing
public import OAI.NumberTheory.Transcendence.Eff.External
public import OAI.NumberTheory.Transcendence.MumfordTate.A.PIRep

/-!
# Computing relations including Γ-values

Values in an input tuple belong to some common stage (computed
simply from denominators). We compute each value as a coefficient
in K times a power of z = Γ(1/n), via the multiplication table
in degree group ℚ/ℤ. Starting with the period algorithm applied
to the tuple of these K-coefficients plus z^n (also in K), we
append z with its single monic relation and conclude by ordinary
relation-ideal operations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.KZ.Gamma

open Set Filter Topology

open Relations Effective

set_option synthInstance.maxSize 1000

/-! ## Elementary arithmetic -/

local instance : ERep ℕ+ := ⟨fun n => getE n.val⟩

@[local effect] lemma pnat_val : Eff (fun n : ℕ+ => n.val) := by
  eff_intro (n, h)
  eff_apply h

@[local effect] lemma pnat_mk : Can (INPUT n : ℕ, ALL h : 0 < n, getE (⟨n, h⟩ : ℕ+)) := by
  eff_intro (n, h) _
  eff_apply h

local instance : ERep Degree := ⟨fun d => getE (arg d)⟩

@[local effect] lemma eff_arg : Eff arg := by
  eff_intro (d, h)
  eff_apply h

@[local effect] lemma eff_coe : Eff (fun a : ℚ => (a : Degree)) := by
  have find : Can (INPUT a : ℚ, FIND p : ℚ × ℕ × ℕ, (0 < p.1 ∧ p.1 ≤ 1) ∧ a+p.2.1=p.1+p.2.2) := by
    eff_intro a
    eff_search
    · obtain ⟨m, n, h⟩ := shifts_iff.mp (coe_arg (a:Degree)).symm
      exact ⟨(_, m, n), ⟨arg_pos _, arg_le _⟩, h⟩
    · eff
    · eff
  eff_intro a
  eff_obtain p h := find a
  · eff
  rw [shifts_iff.mpr ⟨_, _, h.2⟩]
  eff_change getE (arg p.1)
  rw [arg_coe h.1]
  eff

@[local effect] lemma eff_oneOver : Eff oneOver := by unfold oneOver; eff

@[local effect] lemma eff_dnsmul : Eff (fun n : ℕ => fun d : Degree => n • d) := by
  eff_intro n d
  rw [← coe_arg d, ← AddCircle.coe_nsmul]
  eff

@[local effect] lemma dec_degree : Can (decEqE Degree) := by
  have hi : Function.Injective arg := Function.LeftInverse.injective coe_arg
  eff_intro d e
  rw [← hi.eq_iff]
  eff

lemma find_shifts :
    Can (INPUT a : ℚ, FIND p : ℕ × ℕ, a+p.1=arg a+p.2) := by
  eff_intro a
  eff_search
  · obtain ⟨m, n, h⟩ := shifts_iff.mp (coe_arg (a:Degree)).symm
    exact ⟨(m, n), h⟩
  · eff
  · eff

@[local effect] lemma eff_rising : Eff rising := by unfold rising; eff

/-! ## Effective multiplication table -/

section

open scoped KZScope

@[local effect] lemma eff_gamma_div [KZPI] :
    Eff (fun a : ℚ => gamma a / g a) := by
  eff_intro a
  eff_obtain p h := find_shifts a
  · eff
  rw [g, gamma_ratio (arg_pos _) _ _ h]
  eff

@[local effect] lemma eff_nonpole [KZPI] : Eff nonpole := by
  eff_intro a
  have h : nonpole a ↔ gamma a / g a ≠ 0 := by simp [ne_zero_iff, g_ne]
  rw [h]
  eff

variable [ESATheory]

@[local effect] lemma eff_powF : Can (INPUT q, esa (powF q)) := by
  eff_intro q
  eff_apply esa.of_graph
  · eff
  simp only [powF_graph]
  esa_eff

variable [KZPI]

@[local effect] lemma eff_beta : Can (INPUT (a b : ℚ), ALL (_ : 0 < a) (_ : 0 < b), getE (beta a b)) := by
  classical
  eff_intro a b ha hb
  eff_apply KZPI.of_kz
  eff_apply kz.intro _ _ _ (gamma_beta ha hb).1
  · eff
  · unfold betaIntegral betaFn
    simp only [Set.indicator, mem_Ioo]
    esa_eff

@[local effect] lemma eff_mul_div : Eff (fun d e => g d * g e / g (d+e)) := by
  eff_intro d e
  rw [g_mul]
  eff_have := eff_beta _ _ (arg_pos d) (arg_pos e)
  iterate 2 eff
  eff

@[local effect] lemma eff_pow_div : Eff (fun d (n : ℕ) => g d ^ n / g (n • d)) := by
  eff_intro d
  eff_apply can_nat_induction (fun n => getE (g d ^ n / g (n • d)))
  · simp; eff
  · eff_intro n _
    rw [pow_succ, succ_nsmul, ratio_prod, div_self (g_ne d)]
    eff

@[local effect] lemma eff_stage_pow : Eff (fun n : ℕ+ => z n ^ (n:ℕ)) := by
  eff_intro n
  eff_via g (oneOver n) ^ (n:ℕ) / g ((n:ℕ) • oneOver n)
  · eff
  · have h := addOrderOf_nsmul_eq_zero (oneOver n)
    rw [order_oneOver] at h
    simp [h, g_oneOver]

lemma eff_coeff : Can (INPUT (n : ℕ+) (a : ℚ) (k : ℕ), ALL _ : (a:Degree)=k • oneOver n,
    getE (gamma a / z n ^ k)) := by
  eff_intro n a k h
  eff_via (gamma a / g a) / (g (oneOver n) ^ k / g (k • oneOver n))
  · eff
  · rw [g_oneOver, ← h]
    field_simp [g_ne]

end

/-! ## Expressing inputs as monomials -/

def denom : Input → ℕ
  | .inl _ => 1
  | .inr r => (decodeRat r).den

@[local effect] lemma eff_denom : Eff denom := by
  eff_intro x
  eff_destruct! x with [_] [_] <;> rw [denom] <;> eff

lemma commonDenom : Can (INPUT xs : List Input, FIND n : ℕ+, ∀ x ∈ xs, denom x ∣ (n:ℕ)) := by
  eff_intro xs
  have h : 0 < (xs.map denom).prod := by
    apply List.prod_pos
    intro n hn
    obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
    cases x with
    | inl => exact Nat.one_pos
    | inr => exact Rat.den_pos _
  eff_use ⟨_, h⟩
  · eff_apply pnat_mk; eff
  · exact fun x hx => List.dvd_prod (List.mem_map_of_mem hx)

lemma exponent :
    Can (INPUT (n : ℕ+) (a : ℚ), ALL _ : a.den ∣ (n:ℕ), FIND k : ℕ, (a:Degree)=k • oneOver n) := by
  eff_intro n a h
  eff_search
  · exact killed (addOrderOf_dvd_iff_nsmul_eq_zero.mp (by rwa [addOrder]))
  · eff
  · eff

abbrev Monom := K × ℕ

def value (n : ℕ+) (p : Monom) : ℂ := p.1 * z n ^ p.2

section
variable [KZRead] [KZPI] [ESATheory]

open scoped KZScope in
lemma expressOne :
    Can (INPUT (n : ℕ+) (x : Input), ALL _ : denom x ∣ (n:ℕ),
      FIND p : Option Monom, p.map (value n) = decode x) := by
  eff_intro n x
  eff_destruct! x with [code] [r]
  · eff_intro _
    rw [decode]
    eff_have hyp := eff_period code
    · eff
    generalize period code = y at hyp ⊢
    eff_destruct! y with [] [t]
    · eff_use none
      · eff
      · rfl
    · eff_obtain c hc := KZPI.lift t
      · eff_change getE t
        eff
      eff_use some (c, 0)
      · eff
      · simp [value, hc]
  · eff_intro ha
    rw [decode]
    eff_cases h : nonpole (decodeRat r)
    · eff [eff_nonpole]
    · rw [ite_eq_left h]
      eff_obtain k hk := exponent n (decodeRat r) ha
      iterate 2 eff
      eff_obtain c hc := KZPI.lift (gamma (decodeRat r) / z n ^ k)
      · eff_apply eff_coeff _ _ _ hk
        iterate 3 eff
      eff_use some (c, k)
      · eff
      · simp [value, hc, z_ne]
    · rw [ite_eq_right h]
      eff_use none
      · eff
      · rfl

lemma express :
    Can (INPUT (n : ℕ+) (xs : List Input), ALL _ : ∀ x ∈ xs, denom x ∣ (n:ℕ),
      FIND ps : Option (List Monom), ps.map (List.map (value n)) = xs.mapM decode) := by
  eff_intro n
  eff_list_induction x xs ih
  · eff_intro _
    eff_use some []
    · eff
    · rfl
  · eff_intro h
    eff_obtain p hp := expressOne n x (h x (by simp))
    iterate 2 eff
    eff_obtain ps hps := ih (fun y hy => h y (by simp [hy]))
    eff_use p.bind fun p => ps.map (p :: ·)
    · eff
    · rw [List.mapM_cons, ← hp, ← hps]
      cases p <;> cases ps <;> rfl

end

/-! ## PI oracle for a list of monomials -/

class QbarRing : Prop where
  ops : Can (ringOps qbar)

attribute [local effect] QbarRing.ops

lemma engine_pi [PIAPI] [QbarRing] :
    Can (ALL (ι : Type) [ERep ι] [Fintype ι] (x : ι → ℂ),
      finData ι ⟶ₑ PIOracle x ⟶ₑ letI := piRep x; engine ∧ₑ getE x) := by
  eff_intro ι _ _ x _ o
  let := piRep x
  eff_have := PIAPI.setup ι x
  · eff
  · eff
  · eff_apply o
  eff_split
  · eff_split
    · eff
    eff_split
    · eff
    eff_intro zs
    eff_apply PIAPI.oracle ι x _ zs.get qbar
    · eff
    · eff_apply o
    · eff
    · eff_change INPUT i, getE (zs.get i)
      eff
    · eff_use none
      · eff
      · rfl
  · eff

variable [ESATheory]

open PIAdjoin

def coeffs (n : ℕ+) (ps : List Monom) (i : Option (Fin ps.length)) : K :=
  i.elim ⟨_, stage_pow n⟩ (fun i => (ps.get i).1)

def tuple (n : ℕ+) (ps : List Monom) :=
  ext (coeTuple (coeffs n ps)) (z n)

variable [KZPI] [QbarRing]

lemma tuple_oracle (r : Result) : Can (INPUT n ps, PIOracle (tuple n ps)) := by
  eff_intro n ps
  eff_apply oracle _ _ _ _ _
    (binomial (coeffs n ps) (z n) none n n.property rfl (r.stage_degree n))
  · eff
  · eff_apply KZPI.oracle
    · eff
    · eff_intro i
      eff_change getE (coeffs n ps i)
      eff_destruct! i with [] [j]
      · eff_apply eff_stage_pow n
        eff
      · eff_change getE (ps.get j).1
        eff
  · eff

variable [PIAPI]

lemma monom_engine (r : Result) :
    Can (INPUT (n : ℕ+) (ps : List Monom), SOME [ERep ℂ], engine ∧ₑ getE (ps.map (value n))) := by
  eff_intro n ps
  let := piRep (tuple n ps)
  eff_have h := engine_pi _ (tuple n ps)
  · eff
  · eff_apply (tuple_oracle r) <;> eff
  eff_use inferInstance
  eff_split
  · eff_apply h eff_fst
  eff_via List.ofFn (fun i => tuple n ps (some (some i)) * tuple n ps none ^ (ps.get i).2)
  · eff
  · refine List.ext_getElem (by simp) (fun i h h' => ?_)
    rw [List.getElem_ofFn, List.getElem_map]
    rfl

theorem assemblyStepAlgorithm (r : Result) [BaseIO] [KZRead] : GammaAlgorithm := by
  refine ⟨surjective_decodeRat, of_provide decode ?_⟩
  eff_intro xs
  eff_obtain n hn := commonDenom xs
  · eff
  eff_obtain ps hps := express n xs hn
  iterate 2 eff
  rw [← hps]
  eff_destruct! ps with [] [ps]
  · eff_obtain e (h) := (monom_engine r) n []
    iterate 2 eff
    eff_use e
    eff_split
    · eff_apply h eff_fst
    · simp; eff
  · eff_obtain e (h) := (monom_engine r) n ps
    iterate 2 eff
    eff_use e
    eff_split
    · eff_apply h eff_fst
    · simp; eff

end OAI.NumberTheory.Transcendence.KZ.Gamma
