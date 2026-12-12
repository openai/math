module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.Levels
public import OAI.NumberTheory.Transcendence.MumfordTate.A.PI
public import OAI.NumberTheory.Transcendence.MumfordTate.K.ComputeRadical
public import OAI.NumberTheory.Transcendence.Eff.GLEliminate
public import OAI.NumberTheory.Transcendence.Eff.IdealMembershipSpec

/-!
# Computing the level filtration on one system

Given a system with period oracle, use QE to compute group, torsor
and lower central series of the radical; then we can do invariance
checks. Also use polynomial ideal membership to decide membership
in the regular ring.

Finally compute separators: polynomials jointly separating orbits
of a given term of the lower central series. Their values generate
the intersection with the given level.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups RSys Matrix Effective MvPolynomial

abbrev Space (n : Type) [DecidableEq n] [Fintype n] := RSys qbar HT n
abbrev Poly (n : Type) := MvPolynomial (Bool × n × n) qbar

local macro "SPACE " n:ident X:ident ", " t:term : term =>
  `(ALL ($n:ident : Type) [DecidableEq $n] [Fintype $n] [ERep $n]
    ($X:ident : Space $n), finData $n ⟶ₑ $t)

variable {n : Type} [DecidableEq n] [Fintype n] (X : Space n)

def layer (c : ℕ) : Subgroup (GL n ℂ) :=
  (X.gamma c).map X.group.subtype

abbrev oracle [ERep n] := PIOracle (glEntries X.P)

lemma glGens_point [ERep n] : glGens qbar {X.P} = oracle X := by
  have e : GLRelations qbar {X.P} = periodIdeal qbar (glEntries X.P) := by
    ext p
    simp only [periodIdeal, RingHom.mem_ker, mem_GLRelations, Set.mem_singleton_iff, forall_eq]
  rw [glGens, e]
  rfl

lemma compute_torsor [ESABase] :
    Can (SPACE n X, ALL _ : X.Generic, oracle X ⟶ₑ esa (· ∈ X.torsor)) := by
  eff_intro n _ _ _ X _ hg _
  rw [← hg]
  eff_apply can_esa_of_glGens
  · eff
  · rw [glGens_point]
    eff

lemma compute_layer [StructureTheory] [Chevalley] [ESABase] :
    Can (SPACE n X, esa (· ∈ X.torsor) ⟶ₑ INPUT c, esa (· ∈ layer X c)) := by
  eff_intro n _ _ _ X _ _
  eff_have : esa (· ∈ X.group)
  · esa_via fun g => ∀ x ∈ X.torsor, x * g ∈ X.torsor
    · esa_eff
    · ext g
      exact ⟨fun h => (X.P_mul_mem_torsor g).mp (h _ X.P_mem_torsor),
        fun h _ hx => X.mul_mem_torsor hx h⟩
  simp only [layer, map_subtype_gamma]
  eff_apply can_lowerCentralSeries n _ X.zClosed_group.theory.radical_closed
    X.zClosed_group.zConnected_radical
  · eff
  · eff_apply can_unipotentRadical n _ X.zClosed_group <;> eff

lemma decide_invariant [StructureTheory] [Chevalley] [ESATheory] :
    Can (SPACE n X, ALL _ : X.Generic, oracle X ⟶ₑ
      INPUT (c : ℕ) (f d : Poly n), getE (X.InvariantFraction (X.gamma c) f d)) := by
  eff_intro n _ _ _ X _ hg _ c f d
  eff_have := compute_torsor n X hg
  · eff
  · eff
  eff_have := compute_layer n X c
  · eff
  · eff
  · eff
  eff_via ∀ x ∈ X.torsor, ∀ g ∈ layer X c,
    aeval (glEntries (x * g)) f * aeval (glEntries x) d =
      aeval (glEntries x) f * aeval (glEntries (x * g)) d
  · eff_apply esa.decide
    esa_eff
  · simp [layer, InvariantFraction]

lemma regular_test {z : ℂ} {f d : Poly n} (h : X.IsFraction z f d)
    {l : List (Poly n)} (e : Ideal.span {p | p ∈ l} = periodIdeal qbar (glEntries X.P)) :
    z ∈ X.palg ↔ f ∈ Ideal.span {p | p ∈ (d :: l)} := by
  rw [show {p | p ∈ (d :: l)} = insert d {p | p ∈ l} from Set.ext fun _ => List.mem_cons,
    mem_palg_iff, ← h.2, Ideal.mem_span_insert', e]
  simp only [eq_div_iff h.1, periodIdeal, RingHom.mem_ker, map_add, map_mul]
  constructor
  · rintro ⟨p, ep⟩
    exact ⟨-p, by rw [map_neg, neg_mul, ep, add_neg_cancel]⟩
  · rintro ⟨p, ep⟩
    exact ⟨-p, by rw [map_neg, neg_mul, ← add_eq_zero_iff_eq_neg.mp ep]⟩

lemma decide_regular [ESATheory] [MvIdealDec.{0,0}] :
    Can (SPACE n X, oracle X ⟶ₑ INPUT (f d : Poly n),
      ALL (z : ℂ) (_ : X.IsFraction z f d), getE (z ∈ X.palg)) := by
  eff_intro n _ _ _ X _ o f d z hz
  eff_obtain l hl := o
  rw [regular_test X hz hl]
  eff_apply MvIdealDec.can
  · eff
  · eff
  · eff
  · eff_use d::l
    · eff
    · rfl
  · eff

def Separates (c : ℕ) (l : List (Poly n)) : Prop :=
  ∀ x ∈ X.torsor, ∀ y ∈ X.torsor,
    (∀ p ∈ l, aeval (glEntries x) p = aeval (glEntries y) p) ↔ x⁻¹ * y ∈ layer X c

variable {m : Type} [DecidableEq m] [Fintype m] {Y : Space m} {c : ℕ}

lemma proj_eq (hy : Y.GeneratedBy X) (hk : hy.proj.ker = X.gamma c)
    (x y : X.torsor) :
    hy.projTorsor x = hy.projTorsor y ↔ x.val⁻¹ * y.val ∈ layer X c := by
  rw [layer, ← hk]
  let t := (X.torsorEquiv x).symm y
  have e : hy.projTorsor x = hy.projTorsor y ↔ t ∈ hy.proj.ker := by
    rw [hy.proj.mem_ker, hy.proj_inv_mul]
    rw [Subtype.ext_iff, Subtype.ext_iff]
    exact inv_mul_eq_one.symm
  rw [e]
  exact (Subgroup.mem_map_iff_mem X.group.subtype_injective).symm

lemma exists_separates [StructureTheory] [Chevalley] (c : ℕ) : ∃ l, Separates X c l := by
  obtain ⟨m,Y,hy,hk⟩ := X.exists_level_quotient c
  let f (x : X.torsor) := glEntries (hy.projTorsor x).val
  have hf : Regular f :=
    regular_glEntries.comp (regular_subtype_iff.mp hy.regular_projTorsor)
  have hr : RationalOn qbar f :=
    equivariantOver_glEntries.comp_rationalOn hy.rationalOn_projTorsor
  have poly (i) : ∃ p : Poly n, ∀ x : X.torsor, aeval (glEntries x.val) p = f x i :=
    (regular_rationalOn_GL_iff X.definedOver_torsor).mp
      ⟨hf.apply i, fun σ hσ x hx hx' => congrFun (hr σ hσ x hx hx') i⟩
  choose p hp using poly
  refine ⟨Finset.univ.toList.map p, fun x hx y hy' => ?_⟩
  let a : X.torsor := ⟨x,hx⟩
  let b : X.torsor := ⟨y,hy'⟩
  change (∀ q ∈ _, aeval (glEntries a.val) q = aeval (glEntries b.val) q) ↔ _
  simp only [List.forall_mem_map, Finset.mem_toList, Finset.mem_univ, forall_const, hp]
  rw [← funext_iff]
  simpa only [f, zInducing_glEntries.injective.eq_iff, Subtype.val_inj]
    using proj_eq X hy hk a b

lemma Separates.adjoin (hy : Y.GeneratedBy X) (hk : hy.proj.ker = X.gamma c)
    {l : List (Poly n)} (hl : Separates X c l) :
    IntermediateField.adjoin qbar
      (Set.range fun i => aeval (glEntries X.P) (l.get i)) = Y.pfld := by
  let a (p : Poly n) := aeval (glEntries X.P) p
  have criterion (σ : GalC) (hσ : Fixes σ qbar) :
      (∀ p ∈ l, σ (a p) = a p) ↔ Fixes σ Y.pfld := by
    have eh (p : Poly n) : σ (a p) = aeval (glEntries (twist σ X.P)) p :=
      equivariantOver_glEntries.mv_aeval p σ hσ X.P
    conv_lhs => enter [p, _]; lhs; rw [eh]
    dsimp only [a]
    simp_rw [eq_comm (b := aeval (glEntries X.P) _)]
    rw [hl X.P X.P_mem_torsor _ (X.definedOver_torsor σ hσ X.P_mem_torsor)]
    rw [layer, ← hk]
    let j : X.group := ⟨_, X.jump_mem_group hσ⟩
    change X.group.subtype j ∈ _ ↔ _
    rw [Subgroup.mem_map_iff_mem X.group.subtype_injective, hy.proj.mem_ker, hy.proj_jump hσ,
      Subtype.ext_iff]
    change Y.jump σ = 1 ↔ _
    refine ⟨fun e => hσ.matrixField ?_, Y.jump_eq_one_of_pfld⟩
    rw [← P_mul_jump, e, mul_one]
  apply le_antisymm
  · refine IntermediateField.adjoin_le_iff.mpr ?_
    rintro _ ⟨i,rfl⟩
    exact isRationalPoint_iff_mem.mp fun σ hσ =>
      (criterion σ (hσ.of_tower _)).mpr hσ _ (List.get_mem _ _)
  · intro z hz
    refine isRationalPoint_iff_mem.mp fun σ hσ =>
      (criterion σ (hσ.of_tower _)).mp ?_ ⟨z,hz⟩
    intro p hp
    obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hp
    exact hσ ⟨_, IntermediateField.subset_adjoin _ _ ⟨i,rfl⟩⟩

lemma compute_separators [StructureTheory] [Chevalley] [ESATheory] :
    Can (SPACE n X, ALL _ : X.Generic, oracle X ⟶ₑ
      INPUT c : ℕ, FIND l, Separates X c l) := by
  eff_intro n _ _ _ X _ hg _ c
  eff_have := compute_torsor n X hg
  · eff
  · eff
  eff_have := compute_layer n X c
  · eff
  · eff
  · eff
  eff_search
  · exact exists_separates X c
  · eff
  · eff_intro l
    eff_apply can_semi_of_decide
    eff_apply esa.decide
    unfold Separates
    esa_eff

end OAI.NumberTheory.Transcendence.MumfordTate.K
