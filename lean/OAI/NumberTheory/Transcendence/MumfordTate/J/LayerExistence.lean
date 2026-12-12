module

public import OAI.NumberTheory.Transcendence.MumfordTate.J.LayerCert
public import OAI.NumberTheory.Transcendence.Groups.Lie.Theory
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
import OAI.NumberTheory.Transcendence.MumfordTate.J.CoverGenerate
import OAI.NumberTheory.Transcendence.Groups.Group.Quotient
import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
import OAI.NumberTheory.Transcendence.Groups.Tangent.Subgroup
import OAI.NumberTheory.Transcendence.Groups.Structure.JordanGroup


noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.J.Layer

open Matrix Groups

variable {n : Type} [DecidableEq n] [Fintype n]

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ## Tangent equations -/

open ZTangent

lemma regular_atGL (f : Eqn n ℂ) : Regular (atGL f) :=
  zInducing_glEntries.regular_iff_polynomial.mpr ⟨f, fun _ => rfl⟩

lemma lin_glEquiv (f : Eqn n ℂ) (D : ZTangent (1 : GL n ℂ)) :
    lin f (glEquiv 1 D) = D.eval (atGL f) := by
  induction f using MvPolynomial.induction_on with
  | C r =>
    rw [lin_C]
    unfold atGL
    simp
  | add f g h k =>
    rw [lin_add, LinearMap.add_apply, h, k, ← eval_add _ (regular_atGL f) (regular_atGL g)]
    exact D.eval_congr fun x => (map_add _ _ _).symm
  | mul_X f i h =>
    have he : D.eval (atGL (MvPolynomial.X i)) = entry i (glEquiv 1 D) := by
      unfold atGL
      simp only [MvPolynomial.eval_X, entry_apply, glEquiv_apply]
      rcases i with ⟨_ | _, i, j⟩
      · exact (D.deriv_matrix_apply regular_units_val i j).symm
      · let ρ : GL n ℂ →* Matrix n n ℂ := Units.coeHom _
        have hρ : Regular ρ := regular_units_val
        change D.eval (fun x => ρ (x⁻¹) i j) = - D.deriv ρ i j
        rw [← D.deriv_matrix_apply (hρ.comp' regular_inv), deriv_rep_inv hρ.vMatrix]
        rfl
    rw [lin_mul, h, lin_X, ← he, ← eval_mul _ (regular_atGL f) (regular_atGL _)]
    exact D.eval_congr fun x => (map_mul _ _ _).symm

lemma mem_lie_iff (G : Subgroup (GL n ℂ)) (X : Matrix n n ℂ) :
    X ∈ lieOf G ↔ ∀ f, (∀ x ∈ G, atGL f x = 0) → lin f X = 0 := by
  obtain ⟨D, rfl⟩ := (glEquiv (1 : GL n ℂ)).surjective X
  rw [glEquiv_mem_lieOf, subgroupTangent, zInducing_subtype_val.mem_range_dmapTo_iff]
  simp only [lin_glEquiv, Subtype.forall]
  constructor
  · exact fun h f => h _ (regular_atGL f)
  · intro h a ha
    obtain ⟨f, hf⟩ := zInducing_glEntries.regular_iff_polynomial.mp ha
    rw [show a = atGL f from (funext hf).symm]
    exact h f

lemma exists_eqns (G : Subgroup (GL n ℂ)) :
    ∃ (a : ℕ) (eqns : Fin a → Eqn n ℂ),
      (∀ i, ∀ x ∈ G, atGL (eqns i) x = 0) ∧ tangent eqns = (lieOf G).toSubmodule := by
  obtain ⟨s, hs⟩ := Finset.exists_inf_le
    (fun f : {f // ∀ x ∈ G, atGL f x = 0} => (lin f.val).ker)
  let e := (Fintype.equivFin s).symm
  refine ⟨_, fun i => (e i).val.val, fun i => (e i).val.prop, ?_⟩
  ext X
  rw [mem_tangent]
  change _ ↔ X ∈ lieOf G
  rw [mem_lie_iff]
  exact ⟨fun h f hf => hs ⟨f, hf⟩ (Submodule.mem_finsetInf.mpr fun i hi =>
    (show ∀ j : s, X ∈ (lin j.val.val).ker from e.surjective.forall.mpr h) ⟨i, hi⟩),
    fun h i => h _ (e i).val.prop⟩

lemma polynomial_char {G : Subgroup (GL n ℂ)} (χ : G →* ℂˣ) (h : Regular χ) :
    ∃ f, (∀ x : G, atGL f x.val = (χ x).val) ∧
      ∀ X : lieOf G, lin f X.val = charLieDeriv χ X := by
  obtain ⟨f, hf⟩ := (zInducing_glEntries.comp zInducing_subtype_val).regular_iff_polynomial.mp
    h.units_val
  have hf (x : G) : atGL f x.val = (χ x).val := hf x
  refine ⟨f, hf, fun X => ?_⟩
  let D := (tangentLie G).symm X
  let e : (1 : G).val = 1 := rfl
  have he : glEquiv 1 (regular_subtype_val.dmapTo e D) = X.val := by
    rw [glEquiv_dmapTo]
    exact tangentMat_tangentLie_symm X
  rw [← he, lin_glEquiv, Regular.dmapTo_eval _ _ _ (regular_atGL f)]
  exact (D.eval_congr hf).trans (D.deriv_complex _).symm

/-! ## The generating cocharacter family -/

variable {G : Model n} {μ : Cochar n qbar} (hg : Generating G μ)

local notation "H" => G.group ℂ

def curve (σ : GQ) : ℂˣ →* H :=
  (μ.gal σ).codRestrict H (fun t => G.pts_subset (hg.gal_mem σ t))

def path (σ : GQ) (g : H) : ℂˣ →* H :=
  (MulAut.conj g).toMonoidHom.comp (curve hg σ)

lemma regular_curve (σ) : Regular (curve hg σ) :=
  (μ.regular_gal σ).subtype_mk _

lemma regular_path (σ g) : Regular (path hg σ g) := by
  change Regular (fun t => g * curve hg σ t * g⁻¹)
  exact (regular_const.mul (regular_curve hg σ)).mul regular_const

lemma path_generate (P : Subgroup H)
    (hp : ∀ σ g t, path hg σ g t ∈ P) (x : H) : x ∈ P := by
  have h : H ≤ P.map (H).subtype := by
    conv_lhs => rw [hg.generate]
    rw [Subgroup.closure_le]
    rintro _ ⟨σ, g, h, t, rfl⟩
    exact ⟨_, hp σ ⟨g, G.pts_subset h⟩ t, rfl⟩
  obtain ⟨y, hy, e⟩ := h x.prop
  exact (Subtype.ext e : y = x) ▸ hy

include hg in
lemma commutes {A : Type} [Group A] (f : H →* A) {B : ℕ} (hB : 0 < B)
    (hf : ∀ x y, Commute (f x ^ B) (f y ^ B)) :
    commutator H ≤ f.ker := by
  have step (y : A) (h : ∀ x, Commute y (f x ^ B)) (x : H) : Commute y (f x) := by
    suffices f x ∈ Subgroup.centralizer ({y} : Set A) from this _ rfl
    refine path_generate hg ((Subgroup.centralizer ({y} : Set A)).comap f) ?_ x
    rintro σ g t _ rfl
    obtain ⟨z, rfl⟩ : ∃ z : ℂˣ, z ^ B = t := by
      obtain ⟨z, e⟩ := IsAlgClosed.exists_pow_nat_eq t.val hB
      have h : IsUnit z := (isUnit_pow_iff hB.ne').mp (e.symm ▸ t.isUnit)
      exact ⟨h.unit, Units.ext (by simpa)⟩
    rw [map_pow, map_pow]
    exact h _
  rw [commutator_def, Subgroup.commutator_le]
  rintro x _ y _
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  exact step _ (fun t => (step _ (hf t) x).symm) y

include hg

lemma closed_comm : ZClosed (commutator H : Set H) := by
  let := hg.isGroup.closed.affine_subgroup
  exact (show ZClosed ((⊤ : Subgroup H) : Set H) from zClosed_univ).commutator
    hg.toGood.zConnected_group.univ_subgroup _

lemma diag_range {m : ℕ} (q : H →* GL (Fin m) ℂ)
    (hq : Regular q) (hk : commutator H ≤ q.ker) :
    Diagonalizable q.range := by
  let s := {z | ∃ σ g t, z = q (path hg σ g t)}
  have diag : Diagonalizable (zSubgroupClosure s) := by
    refine diagonalizable_zSubgroupClosure ?_ ?_
    · rintro _ ⟨σ, g, t, rfl⟩
      exact (diagonalizable_units.range_GL _ (hq.monoidHom_comp (regular_path hg σ g))).isSS
        ⟨t, rfl⟩
    · rintro _ ⟨σ, g, t, rfl⟩ _ ⟨σ', g', t', rfl⟩
      rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
      exact hk (Subgroup.commutator_mem_commutator trivial trivial)
  apply diag.subgroup_GL
  rintro _ ⟨x, rfl⟩
  exact path_generate hg ((zSubgroupClosure s).comap q)
    (fun _ _ _ => subset_zSubgroupClosure s ⟨_, _, _, rfl⟩) x

/-! ## A supply of characters -/

local notation "L" => LieSubalgebra.toSubmodule (lieOf H)
local notation "D" => ⁅G.group ℂ, G.group ℂ⁆
local notation "D'" => LieSubalgebra.toSubmodule (lieOf D)

lemma characters [Chevalley] [TangentTheory] :
    ∃ (m : ℕ) (χ : Fin m → H →* ℂˣ), (∀ i, Regular (χ i)) ∧
      ∀ X : lieOf H, (∀ i, charLieDeriv (χ i) X = 0) → X.val ∈ D' := by
  obtain ⟨m, q, hq, hk⟩ := (closed_comm hg).exists_quotient
  obtain ⟨b, χ, r, -, e⟩ := (diag_range hg q hq hk.ge).weight_basis
  have hr : Regular q.rangeRestrict := hq.subtype_mk _
  refine ⟨_, fun i => (χ i).comp q.rangeRestrict, fun i => (r i).monoidHom_comp hr, fun X hX => ?_⟩
  change X.val ∈ lieOf D
  rw [← Subgroup.map_subtype_commutator, ← hk, ← MonoidHom.ker_rangeRestrict,
    hg.isGroup.closed.lieAPI.mem_lieOf_ker_iff_lieMap q.rangeRestrict hr X]
  refine Subtype.ext (matrix_ext_basis b (fun i => ?_))
  rw [e, ← charLieDeriv_comp _ (r i), hX, zero_smul]
  exact (zero_mulVec _).symm

/-! ## Commuting powers criterion -/

omit hg in
lemma stable_lie : Stable H L :=
  fun _ hg _ hx => conj_mem_lieOf hg hx

variable {W : Submodule ℂ (Matrix n n ℂ)} {B : ℕ}

lemma brackets (hw : Stable H W) : ClosedBrackets L W := by
  have h := (repStable_ambientAd_iff hg.isGroup.closed hg.toGood.zConnected_group W).mp
    (fun x _ hy => hw x x.prop _ hy)
  intro X hx Y hy
  rw [← neg_sub]
  exact W.neg_mem (h Y hy X hx)

lemma proper_mod_comm (hw : Stable H W) (hp : PowersCommute B H L W)
    (hB : 0 < B) (hle : W ≤ L) (hne : W ≠ L) :
    ¬ L ≤ W ⊔ D' := by
  have key : (lieOf ⁅H, D⁆).toSubmodule ≤ W := by
    rw [Subgroup.commutator_comm, lieOf_commutator_le_iff_conj hg.isGroup.closed
      hg.toGood.zConnected_group (Subgroup.normalizer_commutator_ge_left H H)]
    have hk := commutes hg _ hB ((powersCommute_iff stable_lie hw B).mp hp)
    intro x hx
    rw [← Subgroup.map_subtype_commutator] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact (qAdj_one stable_lie hw y).mp (hk hy)
  intro h
  suffices D' ≤ W by exact hne (le_antisymm hle (h.trans (sup_le le_rfl this)))
  rw [lieOf_commutator_le_iff_conj hg.isGroup.closed hg.toGood.zConnected_group
    Subgroup.le_normalizer]
  intro g ok X hx
  obtain ⟨Y, hy, Z, hz, rfl⟩ := Submodule.mem_sup.mp (h hx)
  rw [mul_add, add_mul, add_sub_add_comm]
  exact W.add_mem (W.sub_mem (hw g ok Y hy) hy) (key (conj_sub_mem_lieOf_commutator ok hz))

lemma le_of_tangents [TangentTheory]
    (h : ∀ σ g, (cocharLie _ (regular_path hg σ g)).val ∈ W) :
    L ≤ W := by
  apply hg.lie_le
  intro σ g hgg
  rw [← Cochar.cocharDeriv_galConj]
  have := h σ ⟨g, G.pts_subset hgg⟩
  rw [coe_cocharLie] at this
  exact this

lemma detection [TangentTheory] {m r : ℕ} (wt : Fin r → Fin m → ℤ)
    (χ : Fin m → Eqn n ℂ) (hB : 0 < B)
    (hk : ∀ X : lieOf H, (∀ i, lin (χ i) X.val = 0) → X.val ∈ D')
    (hw : ∀ σ g, ∃ j, ∀ i, lin (χ i) (cocharLie _ (regular_path hg σ g)).val = wt j i) :
    Detection B H wt χ L := by
  intro W hle hs
  refine ⟨brackets hg hs, fun hp hne => ?_⟩
  obtain ⟨σ, g, hg'⟩ : ∃ σ g, (cocharLie _ (regular_path hg σ g)).val ∉ W ⊔ D' := by
    by_contra! h
    exact proper_mod_comm hg hs hp hB hle hne (le_of_tangents hg h)
  obtain ⟨j, hj⟩ := hw σ g
  let f := LinearMap.pi (fun i => lin (χ i))
  let X := cocharLie _ (regular_path hg σ g)
  have hm : f X.val ∉ W.map f := by
    rintro ⟨Y, hY, he⟩
    refine hg' (Submodule.mem_sup.mpr ⟨Y, hY, X.val - Y,
      hk ⟨_, (lieOf H).sub_mem X.prop (hle hY)⟩ ?_, add_sub_cancel ..⟩)
    intro i
    change f (X.val - Y) i = 0
    rw [map_sub, he, sub_self]
    rfl
  rw [← Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff] at hm
  push Not at hm
  obtain ⟨p, hp, ne⟩ := hm
  let c (i) := p (Pi.single i 1)
  have e (Y) : dsum χ c Y = p (f Y) := by
    rw [dsum_apply, ← Finset.univ_sum_single (f Y), map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, ← smul_eq_mul]
    unfold c
    rw [← map_smul, ← Pi.single_smul, smul_eq_mul, mul_one]
    rfl
  refine ⟨c, fun Y hY => (e Y).trans ((Submodule.mem_dualAnnihilator _).mp hp _
    ⟨_, hY, rfl⟩), j, ?_⟩
  rw [← e, dsum_apply] at ne
  simp only [X, hj] at ne
  exact ne

theorem make_cert [Chevalley] [TangentTheory] {r : ℕ} {l : Fin r → Cochar n qbar}
    (hl : IsOrbit μ l) (hB : 0 < B) :
    ∃ d a m wt eqns χ, Cert (a := a) (m := m) G (fun j => (l j).base ℂ) B d wt eqns χ := by
  obtain ⟨a, eqns, e_eq, e_t⟩ := exists_eqns H
  obtain ⟨m, χ, hr, hk⟩ := characters hg
  choose f e_val e_diff using fun i => polynomial_char (χ i) (hr i)
  choose τ hτ using hl.exists_conj
  have base (j) (t) : ((l j).base ℂ).hom t = (curve hg (τ j) t).val := by
    rw [← hτ j]; rfl
  choose wt hw using fun j i =>
    (regular_iff_zpowGroupHom _).mp ((hr i).monoidHom_comp (regular_curve hg (τ j)))
  have power (j i t) : χ i (curve hg (τ j) t) = t ^ wt j i :=
    DFunLike.congr_fun (hw j i).symm t
  refine ⟨_, _, _, wt, eqns, f, hg.isGroup, fun j t => (base j t).symm ▸ hg.gal_mem (τ j) t,
    fun i _ hx => e_eq i _ (G.pts_subset hx), ?_, ?_, ?_, rfl, ?_⟩
  · intro i
    refine ⟨?_, fun x hx y hy => ?_⟩
    · simpa using (e_val i 1)
    · let X : H := ⟨x, G.pts_subset hx⟩
      let Y : H := ⟨y, G.pts_subset hy⟩
      change atGL _ (X*Y).val = atGL _ X.val * atGL _ Y.val
      rw [e_val, e_val, e_val, map_mul, Units.val_mul]
  · intro j i t
    rw [base, e_val, power]
  · rw [e_t, ← hg.isGroup.coe]
    exact stable_lie
  · rw [e_t, ← hg.isGroup.coe]
    refine detection hg wt f hB (fun X h => hk X fun i => (e_diff i X).symm.trans (h i)) ?_
    intro σ g
    obtain ⟨j, hj⟩ := hl.exists_index σ
    refine ⟨j, fun i => ?_⟩
    rw [e_diff, charLieDeriv_cocharLie_iff _ (hr i)]
    intro t
    have e : curve hg σ t = curve hg (τ j) t := Subtype.ext (by rw [← base, hj]; rfl)
    change χ i (g * curve hg σ t * g⁻¹) = _
    rw [e, map_mul, map_mul, map_inv, power, mul_comm _ (t ^ wt j i), mul_inv_cancel_right]

omit hg

public theorem CertExistence.assemblyStep [Chevalley] [TangentTheory] : CertExistence :=
  ⟨fun g l b => make_cert g l b⟩

end OAI.NumberTheory.Transcendence.MumfordTate.J.Layer
