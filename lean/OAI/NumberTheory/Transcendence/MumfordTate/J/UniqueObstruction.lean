module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.UniqueTransport
public import OAI.NumberTheory.Transcendence.Groups.Lie.Torus
public import OAI.NumberTheory.Transcendence.Exponential.Probe.Numeric
import OAI.NumberTheory.Transcendence.MumfordTate.J.UniquePullback
import OAI.NumberTheory.Transcendence.Groups.Root.Descent
import OAI.NumberTheory.Transcendence.Arith.Local.Unramified
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import OAI.NumberTheory.Transcendence.Shared.PadicSpread
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverBasic
import OAI.NumberTheory.Transcendence.Groups.Affine.Descent

/-! # Uniqueness via arithmetic obstruction

Consider two covering isogenies over a connected linear
algebraic group over ℚ. We'll show that if the local image of one
on integral points is contained in the local image of the other
(on field points) for almost all primes, then one dominates the
other. The test uses torsion points and cocharacters, at a prime
where their diagonalizing bases can be taken over ℤ_p.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J

open Matrix Groups Function

variable {n : Type} [DecidableEq n] [Fintype n]
    {G : Subgroup (GL n ℂ)}
    {n' : Type} [DecidableEq n'] [Fintype n']
    {G' : Subgroup (GL n' ℂ)}
    {m : Type} [DecidableEq m] [Fintype m]
    {H : Subgroup (GL m ℂ)}
    {m' : Type} [DecidableEq m'] [Fintype m']
    {H' : Subgroup (GL m' ℂ)}

open Arith.Local Filter
open scoped Adeles

namespace Obstruction

variable {ℓ : Nat.Primes} {N : ℕ}

/-- Rationality criterion for tame roots of unity, via Frobenius. -/
private lemma scalar {x : ℂ} (hN : ¬ ℓ.val ∣ N) (hx : x ^ N = 1) :
    (x ∈ (stdEmb ℓ).range → x ^ ℓ.val = x) ∧
    (x ^ ℓ.val = x → x ∈ (stdEmbInt ℓ).range) := by
  have hn : 0 < N := Nat.pos_of_ne_zero (fun e => hN (e.symm ▸ dvd_zero _))
  obtain ⟨y,rfl⟩ : x ∈ (stdEmbBar ℓ).range := by
    let := (stdEmbBar ℓ).toAlgebra
    show x ∈ (⊥ : IntermediateField (Qpbar ℓ) ℂ)
    rw [← (algebraicClosure (Qpbar ℓ) ℂ).eq_bot_of_isAlgClosed_of_isAlgebraic]
    rw [mem_algebraicClosure_iff]
    exact IsAlgebraic.of_pow hn (by rw [hx]; exact isAlgebraic_one)
  have hy : y ^ N = 1 :=
    (stdEmbBar ℓ).injective (by rw [map_pow, hx, map_one])
  obtain ⟨g,hg⟩ := exists_geoFrob ℓ
  rw [← map_pow, (stdEmbBar ℓ).injective.eq_iff, ← hg.root hN hy]
  constructor
  · rintro ⟨z,hz⟩
    obtain rfl : algebraMap ℚ_[ℓ] (Qpbar ℓ) z = y :=
      (stdEmbBar ℓ).injective ((stdEmbBar_algebraMap ℓ z).trans hz)
    exact g⁻¹.commutes z
  · intro hgy
    let S := MulAction.stabilizer (GQp ℓ.val) y
    have hall (σ : GQp ℓ.val) : σ y = y := by
      refine closure_minimal ?_ (show IsClosed (SetLike.coe S) from ?_)
        (unram_factor_dense hg σ)
      · rintro _ ⟨m,i,hi,rfl⟩
        apply S.mul_mem
        · exact S.pow_mem (S.inv_mem_iff.mp hgy) _
        · exact (IntermediateField.mem_fixedField_iff ..).mp (root_mem_unram hN hy) _ hi
      · exact isClosed_eq (continuous_id.smul continuous_const) continuous_const
    obtain ⟨z,rfl⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr hall
    exact ⟨⟨z, by simpa using (norm_one_of_pow_one hy hn.ne').le⟩, (stdEmbBar_algebraMap ℓ z).symm⟩

local notation "K" ℓ:arg => MonoidHom.range (GeneralLinearGroup.map (stdEmb ℓ))
local notation "O" ℓ:arg => MonoidHom.range (GeneralLinearGroup.map (stdEmbInt ℓ))

private lemma integral_rat {x : GL n ℂ} (h : x ∈ O ℓ) : x ∈ K ℓ := by
  rcases h with ⟨x,rfl⟩
  exact ⟨rationalize ℓ x,rfl⟩

private lemma weight_diag (w : n → ℤ)
    (hN : ¬ ℓ.val ∣ N) (t : ℂˣ) (ht : t ^ N = 1) :
    (weightDiag w t ∈ K ℓ → weightDiag w (t ^ ℓ.val) = weightDiag w t) ∧
    (weightDiag w (t ^ ℓ.val) = weightDiag w t → weightDiag w t ∈ O ℓ) := by
  have coord (i) :
      (glEntries (weightDiag w t) i ∈ (stdEmb ℓ).range →
        glEntries (weightDiag w (t ^ ℓ.val)) i = glEntries (weightDiag w t) i) ∧
      (glEntries (weightDiag w (t ^ ℓ.val)) i = glEntries (weightDiag w t) i →
        glEntries (weightDiag w t) i ∈ (stdEmbInt ℓ).range) := by
    rcases i with ⟨b,i,j⟩
    let a := if b then -w i else w i
    have eq (x : ℂˣ) :
        glEntries (weightDiag w x) (b,i,j) = if i = j then (x ^ a).val else 0 := by
      cases b
      · simp [weightDiag_val, diagonal_apply, a]
      · rw [glEntries_true, ← map_inv, weightDiag_val]
        simp [diagonal_apply, a]
    rw [eq, eq]
    split
    · have pw (k : ℕ) : (t ^ k)^a = (t ^ a)^k := map_pow (zpowGroupHom a) t k
      rw [pw, Units.val_pow_eq_pow_val]
      exact scalar hN (by rw [← Units.val_pow_eq_pow_val, ← pw, ht]; simp)
    · simp
  constructor
  · rintro ⟨z,hz⟩
    refine glEntries_ext (fun i => (coord i).1 ⟨glEntries z i, ?_⟩)
    rw [← hz, glEntries_map]
    rfl
  · intro e
    exact exists_GL_map _ (stdEmbInt_injective ℓ) _ (fun i => (coord i).2 (by rw [e]))

private lemma cochar (μ : Cochar n ℂ) (hμ : μ.2 ∈ O ℓ)
    (hN : ¬ ℓ.val ∣ N) (t : ℂˣ) (ht : t ^ N = 1) :
    (μ.hom t ∈ K ℓ → μ.hom (t ^ ℓ.val) = μ.hom t) ∧
    (μ.hom (t ^ ℓ.val) = μ.hom t → μ.hom t ∈ O ℓ) := by
  simp only [Cochar.hom, weightedBasisHom_apply, mul_left_inj, mul_right_inj]
  rw [Subgroup.mul_mem_cancel_right _ (inv_mem (integral_rat hμ)),
      Subgroup.mul_mem_cancel_left _ (integral_rat hμ),
      Subgroup.mul_mem_cancel_right _ (inv_mem hμ), Subgroup.mul_mem_cancel_left _ hμ]
  exact weight_diag _ hN t ht

/-! We use a proper refinement of the cofinite filter (on primes)
such that eventually any fixed number field embeds into ℚ_ℓ,
compatibly with the chosen standard embeddings. For existence of
primes we cite an input in Exponential.Probe (much stronger there).
-/

structure Split (F : Filter Nat.Primes) : Prop where
  proper : F.NeBot
  le : F ≤ cofinite
  eventual (x : qbar) : ∀ᶠ ℓ in F, (x : ℂ) ∈ (stdEmbInt ℓ).range

lemma frequently_emb (w : Exponential.Probe.Windows)
    (E : IntermediateField ℚ ℂ) [NumberField E] :
    ∃ᶠ ℓ : Nat.Primes in cofinite, Nonempty (E →+* ℚ_[ℓ]) := by
  rw [frequently_cofinite_iff_infinite]
  intro hf
  obtain ⟨s,hs,S,hS,good⟩ :=
    frequently_atTop.mp (w E 1) (hf.toFinset.card + 1)
  rw [pow_one] at hS
  exact Nat.not_succ_le_self _ ((hs.trans hS).trans
    (Finset.card_le_card (fun _ h => hf.mem_toFinset.mpr (good _ h).2)))

lemma frequently_int (w : Exponential.Probe.Windows) (s : Finset qbar) :
    ∃ᶠ ℓ : Nat.Primes in cofinite, ∀ x ∈ s, (x : ℂ) ∈ (stdEmbInt ℓ).range := by
  let T := IntermediateField.adjoin ℚ (Set.range (fun x : s => (x.val : ℂ)))
  let : FiniteDimensional ℚ T :=
    IntermediateField.finiteDimensional_adjoin (by rintro _ ⟨x,rfl⟩; exact x.val.prop)
  let E := IntermediateField.normalClosure ℚ T ℂ
  have : NumberField E := NumberField.of_module_finite ℚ E
  let point (x : s) : E := ⟨x.val, T.le_normalClosure
    (IntermediateField.subset_adjoin ℚ _ ⟨x,rfl⟩)⟩
  have ev := eventually_all.mpr (fun x : s =>
    primes_eventually_padic_le_one (Algebra.IsAlgebraic.isAlgebraic (point x)))
  refine ((frequently_emb w E).and_eventually ev).mono ?_
  rintro ℓ ⟨⟨j⟩,hj⟩ x hx
  let φ : E →ₐ[ℚ] ℂ := { (stdEmb ℓ).comp j with commutes' := fun _ => by simp }
  have : Normal ℚ E :=
    (Algebra.IsAlgebraic.isNormalClosure_normalClosure (fun _ => IsAlgClosed.splits _)).normal
  let τ := φ.restrictNormal' E
  let f := j.comp τ.symm.toRingHom
  let y := point ⟨x,hx⟩
  refine ⟨⟨f y, hj _ f⟩, ?_⟩
  exact (φ.restrictNormal_commutes E (τ.symm y)).symm.trans
    (congrArg Subtype.val (τ.apply_symm_apply y))

lemma split_exists (w : Exponential.Probe.Windows) : ∃ F, Split F := by
  classical
  let P (s : Finset qbar) := cofinite ⊓
    𝓟 {ℓ : Nat.Primes | ∀ x ∈ s, (x : ℂ) ∈ (stdEmbInt ℓ).range}
  have anti : Antitone P := fun _ _ h => inf_le_inf_left _ <|
    principal_mono.mpr (fun _ he _ hx => he _ (h hx))
  refine ⟨⨅ s, P s, iInf_neBot_of_directed anti.directed_ge
    (fun s => frequently_iff_neBot.mp (frequently_int w s)),
    (iInf_le _ ∅).trans inf_le_left, ?_⟩
  intro x
  exact le_principal_iff.mp ((iInf_le P {x}).trans (inf_le_right.trans
    (principal_mono.mpr (fun _ he => he _ (Finset.mem_singleton_self x)))))

lemma Split.gl {F} (h : Split F) (x : GL n ℂ) (hx : IsRationalPoint qbar x) :
    ∀ᶠ ℓ : Nat.Primes in F, x ∈ O ℓ := by
  obtain ⟨y,rfl⟩ := isRationalPoint_gl_iff_range.mp hx
  filter_upwards [eventually_all.mpr (fun i => h.eventual (glEntries y i))] with ℓ hℓ
  apply exists_GL_map _ (stdEmbInt_injective ℓ)
  rw [glEntries_map]
  exact hℓ

variable [TorusTheory] {F : Filter Nat.Primes} {p : H →* G} {p' : H' →* G}

private lemma through (hp : RationalCover p) (z : p.ker) :
    ∃ (ν : ℂˣ →* H) (ζ : ℂˣ), Regular ν ∧ EquivariantOver qbar (fun t => (ν t).val) ∧
      IsOfFinOrder ζ ∧ IsRationalPoint qbar ζ ∧ ν ζ = z.val := by
  obtain ⟨T,hT,hq⟩ := Root.exists_maxTorus_descent hp.closed (hp.defined.mono qbar)
  have hc : z.val.val ∈ subgroupCenter H :=
    mem_subgroupCenter.mpr ⟨z.val.prop, fun g hg =>
      congrArg Subtype.val (hp.central z.prop ⟨g,hg⟩).eq.symm⟩
  have := hp.finite
  have hf : IsOfFinOrder z.val.val :=
    (H.subtype.comp p.ker.subtype).isOfFinOrder (isOfFinOrder_of_finite z)
  let d := orderOf z.val.val
  have hd : 0 < d := hf.orderOf_pos
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨a,ha⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot qbar d
  have ha' := ha.map_of_injective (algebraMap qbar ℂ).injective
  let ζ := (ha'.isUnit hd.ne').unit
  have hζ : orderOf ζ = d := IsPrimitiveRoot.iff_orderOf.mp (ha'.isUnit_unit hd.ne')
  obtain ⟨ν,hν,hm,e⟩ := TorusTheory.through hT.toIsTorus hd hζ
    (TorusTheory.torsion_mem hp.closed hp.connected hT hc hf) (pow_orderOf_eq_one _)
  exact ⟨ν.codRestrict H (fun t => hT.le (hm t)), ζ, hν.subtype_mk _, hq ν hν hm,
    orderOf_pos_iff.mp (hζ.symm ▸ hd),
    isRationalPoint_units_iff.mpr (isRationalPoint_iff.mpr ⟨a,rfl⟩), Subtype.ext e⟩

private lemma Split.kernel (h : Split F) (hp : RationalCover p) :
    ∀ᶠ ℓ : Nat.Primes in F, ∀ z : p.ker, z.val.val ∈ K ℓ := by
  have := hp.finite
  refine eventually_all.mpr fun z => (h.gl _ ?_).mono (fun _ => integral_rat)
  obtain ⟨ν,ζ,_,hq,_,hr,e⟩ := through hp z
  intro σ hσ
  rw [← e]
  exact (hq σ hσ ζ).trans (by rw [hr σ hσ])

omit [TorusTheory] in
private lemma Split.test (h : Split F) (hp : QSurjection p)
    {ν : ℂˣ →* H} (hν : Regular ν) (hq : EquivariantOver qbar (fun t => (ν t).val)) :
    ∀ᶠ ℓ : Nat.Primes in F, ∀ t : ℂˣ, ∀ d : ℕ, ¬ ℓ.val ∣ d → t ^ d = 1 →
      ((p (ν t)).val ∈ K ℓ → p (ν (t ^ ℓ.val)) = p (ν t)) ∧
      (p (ν (t ^ ℓ.val)) = p (ν t) → (p (ν t)).val ∈ O ℓ) := by
  obtain ⟨μ,e⟩ := Cochar.exists_base qbar (G.subtype.comp (p.comp ν))
    (hp.regular.comp hν).subtype_val
    (fun σ hσ t => (hp.rational.mono qbar).twist_eq hσ (hq σ hσ t))
  filter_upwards [h.gl (μ.base ℂ).2 (isRationalPoint_gl_iff_range.mpr ⟨_,rfl⟩)]
    with ℓ hℓ t d hd ht
  have hh := cochar _ hℓ hd t ht
  rw [e] at hh
  exact ⟨fun hx => Subtype.ext (hh.1 hx), fun hx => hh.2 (congrArg Subtype.val hx)⟩

/-- If one locally dominates the other at almost all primes,
then there's global domination over ℚ. -/
lemma Split.dominates (h : Split F) (hp : QSurjection p) (hp' : RationalCover p')
    (loc : ∀ᶠ ℓ in cofinite, LocalDomination p p' ℓ) :
    ∃ f : H →* H', QSurjection f ∧ ∀ x, p' (f x) = p x := by
  obtain ⟨D,e,e',pb⟩ := hp.exists_pullback hp'
  suffices hle : e.ker ≤ e'.ker by
    obtain ⟨f,hf,ef⟩ := pb.first.surjection.factor pb.second hle
    refine ⟨f,hf,fun x => ?_⟩
    obtain ⟨x,rfl⟩ := pb.first.surjective x
    rw [ef, pb.agree]
  intro z hz
  obtain ⟨ν,ζ,hν,hq,hζ,-,ez⟩ := through pb.first ⟨z,hz⟩
  change ν ζ = z at ez
  have := h.proper
  obtain ⟨ℓ,h₁,h₂,hker,hl,hcop⟩ :=
    ((h.test pb.first.surjection hν hq).and <|
      (h.test pb.second hν hq).and <|
      (h.kernel hp').and <|
      (loc.and (primes_eventually_coprime hζ.orderOf_pos.ne')).filter_mono h.le).exists

  -- A point with prescribed Frobenius displacement.
  let m := ℓ.val - 1
  have hm : 0 < m := Nat.sub_pos_of_lt ℓ.prop.one_lt
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ζ.val hm
  let t := Units.mk0 u (by intro e; rw [e, zero_pow hm.ne'] at hu; exact ζ.ne_zero hu.symm)
  have ht : t ^ m = ζ := Units.ext hu
  have et : ν (t ^ ℓ.val) = z * ν t := by
    simpa only [pow_succ, ht, map_mul, ez] using
      (congrArg (fun k : ℕ => ν (t ^ k))
        (show ℓ.val = m + 1 from (Nat.sub_add_cancel ℓ.prop.one_lt.le).symm))
  have hd : ¬ ℓ.val ∣ m * orderOf ζ :=
    fun hh => (ℓ.prop.dvd_mul.mp hh).elim
      (Nat.not_dvd_of_pos_of_lt hm (Nat.sub_lt ℓ.prop.pos Nat.zero_lt_one))
      (ℓ.prop.coprime_iff_not_dvd.mp hcop)
  have htd : t ^ (m * orderOf ζ) = 1 := by rw [pow_mul, ht, pow_orderOf_eq_one]

  -- On one side this descends. Therefore its image lifts on
  -- the other side, so the point there descends as well.
  obtain ⟨y,hy,ey⟩ := hl (e (ν t)) ((h₁ t _ hd htd).2 (by
    rw [et, map_mul, MonoidHom.mem_ker.mp hz, one_mul]))
  have hdiff : y⁻¹ * e' (ν t) ∈ p'.ker :=
    MonoidHom.mem_ker.mpr (by rw [map_mul, map_inv, ey, pb.agree, inv_mul_cancel])
  have he := (h₂ t _ hd htd).1 ((Subgroup.mul_mem_cancel_left _ (inv_mem hy)).mp
    (hker ⟨_, hdiff⟩))
  rw [et, map_mul] at he
  exact MonoidHom.mem_ker.mpr (mul_eq_right.mp he)

end Obstruction

theorem AdelicUniqueness.assemblyStep [TorusTheory]
    (w : Exponential.Probe.Windows) : AdelicUniqueness where
  iso := by
    intros n _ _ G m _ _ H m' _ _ H' Γ p p' hp hp' h h'
    obtain ⟨_,s⟩ := Obstruction.split_exists w
    exact (hp.iso hp' (s.dominates hp.surjection hp' (h.locally h'))
      (s.dominates hp'.surjection hp (h'.locally h))).exists

end OAI.NumberTheory.Transcendence.MumfordTate.J
