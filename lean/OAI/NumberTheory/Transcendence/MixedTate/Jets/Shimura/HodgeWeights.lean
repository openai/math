module

public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.Adjoint
public import OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura.CompactDual
import OAI.NumberTheory.Transcendence.Groups.Lie.Generate

/-!
# Hodge weights and pushforward along adjoint projections

The stabilizer is characterized by a bounded-conjugation condition.
Via properness on derived groups, this condition is insensitive
to changing by central projections.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura

open Groups Matrix Exponential.Siegel Set
open scoped Matrix.Norms.Elementwise commutatorElement

attribute [local instance 100] LieRing.ofAssociativeRing

variable {l m n : Type} [Fintype l] [DecidableEq l] [Fintype m] [DecidableEq m]
  [Fintype n] [DecidableEq n] {G : Subgroup (GL n ℂ)} {H : Subgroup (GL m ℂ)}
  {K : Subgroup (GL l ℂ)} {x y : HMap n} {g : ℕ}

open Module
attribute [local instance] TangentTheory.assemblyStep

/-- A Hodge map with its image restricted to the datum group. -/
def hodgeHom (hx : HodgeMap G x) : Deligne →* G where
  toFun s := ⟨x s,hx.mem s⟩
  map_one' := Subtype.ext hx.map_one
  map_mul' s t := Subtype.ext (hx.map_mul s t)

lemma regular_hodgeHom (hx : HodgeMap G x) : Regular (hodgeHom hx) :=
  hx.regular.subtype_mk _

/-- The algebraic character of bidegree `(p, q)` on the complexified Deligne torus. -/
def deligneCharacter (pq : ℤ × ℤ) : Deligne →* ℂˣ :=
  ((zpowGroupHom (-pq.1)).comp (MonoidHom.fst _ _)) *
  ((zpowGroupHom (-pq.2)).comp (MonoidHom.snd _ _))

lemma deligneCharacter_apply (pq) (s) : (deligneCharacter pq s : ℂ) =
    (s.1 : ℂ) ^ (-pq.1) * (s.2 : ℂ) ^ (-pq.2) := by
  simp [deligneCharacter]

def inverseFirstCocharacter (t : ℂˣ) : Deligne := (t⁻¹, 1)

lemma deligneCharacter_inverseFirstCocharacter (pq) (t) :
    (deligneCharacter pq (inverseFirstCocharacter t) : ℂ) = (t : ℂ) ^ pq.1 := by
  simp [deligneCharacter_apply, inverseFirstCocharacter]

lemma deligneCharacter_injective : Function.Injective deligneCharacter := by
  intro a b h
  have eq (s) := congrArg Units.val (DFunLike.congr_fun h s)
  let t : ℂˣ := Units.mk0 2 (by norm_num)
  apply Prod.ext <;> apply neg_injective <;> apply two_zpow_injective (k := ℂ)
  · simpa only [deligneCharacter_apply,t,Units.val_mk0,Units.val_one,_root_.one_zpow,mul_one] using eq (t,1)
  · simpa only [deligneCharacter_apply,t,Units.val_mk0,Units.val_one,_root_.one_zpow,one_mul] using eq (1,t)

lemma exists_deligneCharacter (χ : Deligne →* ℂˣ) (h : Regular χ) :
    ∃ pq, deligneCharacter pq = χ := by
  obtain ⟨p,hp⟩ := (regular_iff_zpowGroupHom (χ.comp (MonoidHom.inl _ _))).mp
    (h.comp (regular_id.prodMk regular_const))
  obtain ⟨q,hq⟩ := (regular_iff_zpowGroupHom (χ.comp (MonoidHom.inr _ _))).mp
    (h.comp (regular_const.prodMk regular_id))
  refine ⟨(-p,-q), ?_⟩
  refine MonoidHom.ext fun s => ?_
  simp only [deligneCharacter,neg_neg,hp,hq, MonoidHom.mul_apply, MonoidHom.comp_apply]
  rw [← map_mul]
  congr 1
  simp

variable {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : Representation ℂ Deligne V}

lemma splitWeights_of_coeffRegular (h : CoeffRegular ρ) : SplitWeights ρ :=
  (diagonalizable_units.prod diagonalizable_units).split h

lemma iSup_deligneWeight_eq_top (h : CoeffRegular ρ) :
    ⨆ pq, charWeight ρ (deligneCharacter pq) = ⊤ := by
  rw [eq_top_iff]
  refine (show _ = ⊤ from splitWeights_of_coeffRegular h).ge.trans (iSup_le fun χ => ?_)
  by_cases e : charWeight ρ χ = ⊥
  · rw [e]; exact bot_le
  obtain ⟨pq,rfl⟩ := exists_deligneCharacter χ (h.regular_weight e)
  exact le_iSup (fun pq => charWeight ρ (deligneCharacter pq)) _

def adjointHodge (hx : HodgeMap G x) : Representation ℂ Deligne (lieOf G) :=
  (adjointRep G).comp (hodgeHom hx)

lemma coeffRegular_adjointHodge (hx : HodgeMap G x) : CoeffRegular (adjointHodge hx) :=
  coeffRegular_adjointRep.comp (regular_hodgeHom hx)

lemma mem_charWeight_adjointHodge (hx : HodgeMap G x) {A : lieOf G} {pq} :
    A ∈ charWeight (adjointHodge hx) (deligneCharacter pq) ↔ A.val ∈ hodgePiece G x pq := by
  rw [mem_charWeight]
  simp only [adjointHodge,MonoidHom.comp_apply,adjointRep_apply,deligneCharacter_apply]
  constructor
  · intro h
    refine ⟨A.property,fun s => ?_⟩
    have := congrArg Subtype.val (h s)
    rw [coe_lieConj] at this
    exact this
  · intro h s
    apply Subtype.ext
    rw [coe_lieConj]
    exact h.2 s

lemma hodgePiece_eq_map_charWeight (hx : HodgeMap G x) :
    hodgePiece G x = fun pq => (charWeight (adjointHodge hx) (deligneCharacter pq)).map
      (lieOf G).toSubmodule.subtype := by
  ext pq A
  constructor
  · intro h
    exact ⟨⟨A,h.1⟩,(mem_charWeight_adjointHodge hx).mpr h,rfl⟩
  · rintro ⟨B,h,rfl⟩
    exact (mem_charWeight_adjointHodge hx).mp h

lemma hodgePiece_directSum (hx : HodgeMap G x) :
    iSupIndep (hodgePiece G x) ∧ (⨆ pq, hodgePiece G x pq) = (lieOf G).toSubmodule := by
  rw [hodgePiece_eq_map_charWeight hx]
  constructor
  · exact LinearMap.iSupIndep_map _ Subtype.val_injective
      ((independent_charWeight _).comp deligneCharacter_injective)
  · rw [← Submodule.map_iSup, iSup_deligneWeight_eq_top (coeffRegular_adjointHodge hx)]
    rw [← LinearMap.range_eq_map]
    exact (lieOf G).toSubmodule.range_subtype

lemma grades_push (p : CentralProj G H) (d : Datum G x) :
    Grades H (p.push x) := by
  have dh := p.target d.qred
  have hy := p.hodge d.qred d.hodge
  let F := (lieMap p.cod p.cod_regular).toLinearMap
  have surj : Function.Surjective F :=
    d.qred.closed.lieAPI.lieMap_surjective dh.closed p.cod p.cod_regular p.cod_surj
  have he s z : F (adjointHodge d.hodge s z) = adjointHodge hy s (F z) := by
    have : hodgeHom hy s = p.cod (hodgeHom d.hodge s) :=
      Subtype.ext (p.proj_of_mem (d.hodge.mem s))
    simp only [adjointHodge,MonoidHom.comp_apply,this]
    exact lieMap_conj ..
  intro A hA hne i j h
  let χ := deligneCharacter (i,j)
  have h1 : (⟨A,hA⟩ : lieOf H) ∈ charWeight (adjointHodge hy) χ :=
    (mem_charWeight_adjointHodge hy).mpr ⟨hA,h⟩
  obtain ⟨z,hz⟩ := surj ⟨A,hA⟩
  let w := weightProj (adjointHodge d.hodge) χ z
  have ew : F w = ⟨A,hA⟩ := by
    rw [show w = _ from rfl, map_weightProj F he,hz,weightProj_eq_self h1]
  have split := splitWeights_of_coeffRegular (coeffRegular_adjointHodge d.hodge)
  have hw := (mem_charWeight_adjointHodge d.hodge).mp (split.proj_mem χ z)
  refine d.grades w.val w.property ?_ i j hw.2
  intro h0
  rw [show w = 0 from Subtype.ext h0, map_zero] at ew
  exact hne (congrArg Subtype.val ew.symm)

lemma filtration_extreme_steps (d : Datum G x) :
    (∀ p < 0, filtration G x p = (lieOf G).toSubmodule) ∧
      ∀ p > 1, filtration G x p = ⊥ := by
  have hp {pq} {A} (h : A ∈ hodgePiece G x pq) (hne : A ≠ 0) : -1 ≤ pq.1 ∧ pq.1 ≤ 1 :=
    (d.grades A h.1 hne _ _ h.2).2
  constructor
  · intro p h
    refine le_antisymm (iSup₂_le fun _ _ _ h => h.1) ?_
    rw [← (hodgePiece_directSum d.hodge).2]
    refine iSup_le fun pq => ?_
    by_cases e : p ≤ pq.1
    · unfold filtration
      exact le_iSup₂ (f := fun (pq : ℤ × ℤ) (_ : p ≤ pq.1) => hodgePiece G x pq) pq e
    intro A ha
    have : A = 0 := by
      by_contra he
      have := hp ha he
      omega
    rw [this]
    exact zero_mem _
  · intro p h
    refine eq_bot_iff.mpr (iSup₂_le fun pq h' A ha => ?_)
    change A = 0
    by_contra e
    have := hp ha e
    omega

/-- Image contained in a compact subset. -/
def HasRangeInCompact {X I : Type} [TopologicalSpace X] (f : I → X) : Prop :=
  ∃ K : Set X, IsCompact K ∧ ∀ i, f i ∈ K

section
variable {X Y I : Type} [TopologicalSpace X] [TopologicalSpace Y]
  {f : I → X} {g' : X → Y}

lemma HasRangeInCompact.comp (h : HasRangeInCompact f) (hg : Continuous g') :
    HasRangeInCompact (fun i => g' (f i)) := by
  obtain ⟨_,hk,h⟩ := h
  exact ⟨_,hk.image hg,fun i => ⟨_,h i,rfl⟩⟩

lemma hasRangeInCompact_iff_comp_proper (hg : IsProperMap g') :
    HasRangeInCompact f ↔ HasRangeInCompact (fun i => g' (f i)) := by
  refine ⟨fun h => h.comp hg.continuous, ?_⟩
  rintro ⟨_,hk,h⟩
  exact ⟨_,hg.isCompact_preimage hk,h⟩

lemma hasRangeInCompact_iff_mul_right [Group X] [ContinuousMul X] (a : X) :
    HasRangeInCompact f ↔ HasRangeInCompact (fun i => f i * a) := by
  refine ⟨fun h => h.comp (continuous_id.mul continuous_const), fun h => ?_⟩
  simpa using h.comp (continuous_id.mul (continuous_const (y := a⁻¹)))

end

abbrev PuncturedUnitDisk := {t : ℂˣ // ‖(t : ℂ)‖ ≤ 1}

/-- The bounded conjugation condition. -/
def BoundedConjugation (x : HMap n) (a : GL n ℂ) : Prop :=
  HasRangeInCompact fun t : PuncturedUnitDisk =>
    let h := x (inverseFirstCocharacter t.val)
    h * a * h⁻¹

lemma boundedConjugation_iff_map (d : QRed G) (hx : HodgeMap G x) {f : G →* GL m ℂ}
    (hf : Regular f) (hk : f.ker ≤ Subgroup.center G) (a : G) :
    BoundedConjugation x a.val ↔ BoundedConjugation (f.comp (hodgeHom hx)) (f a) := by
  let z (t : PuncturedUnitDisk) := hodgeHom hx (inverseFirstCocharacter t.val)
  let c (t) : ↥⁅G,G⁆ := ⟨⁅(z t).val,a.val⁆,Subgroup.commutator_mem_commutator
    (z t).property a.property⟩
  have hv := d.der.closed.isClosed_euclidean.isClosedEmbedding_subtypeVal.isProperMap
  unfold BoundedConjugation
  rw [hasRangeInCompact_iff_mul_right a.val⁻¹]
  conv_rhs => rw [hasRangeInCompact_iff_mul_right (f a)⁻¹]
  change HasRangeInCompact (fun t => (c t).val) ↔ _
  refine (hasRangeInCompact_iff_comp_proper (f := c) hv).symm.trans
    ((hasRangeInCompact_iff_comp_proper (isProperMap_on_derived d hf hk)).trans ?_)
  refine iff_of_eq (congrArg HasRangeInCompact (funext fun t => ?_))
  change f (z t * a * (z t)⁻¹ * a⁻¹) = _
  rw [map_mul,map_mul,map_mul,map_inv,map_inv]
  rfl

lemma boundedConjugation_iff_projection (p : CentralProj G H) (d : QRed G) (hx : HodgeMap G x)
    {a} (ha : a ∈ G) :
    BoundedConjugation x a ↔ BoundedConjugation (p.push x) (p.proj a) := by
  rw [show p.push x = p.hom.comp (hodgeHom hx) from funext fun s => p.proj_of_mem (hx.mem s),
    p.proj_of_mem ha]
  exact boundedConjugation_iff_map d hx p.regular p.central ⟨_,ha⟩

lemma hasRangeInCompact_pi_iff {X I Y : Type} [TopologicalSpace Y] (f : X → I → Y) :
    HasRangeInCompact f ↔ ∀ i, HasRangeInCompact (fun x => f x i) := by
  refine ⟨fun h i => h.comp (continuous_apply i), fun h => ?_⟩
  choose K hc hm using h
  exact ⟨_,isCompact_univ_pi hc,fun x i _ => hm i x⟩

omit [Fintype n] [DecidableEq n] in
lemma hasRangeInCompact_matrix_iff {X} (f : X → Matrix n n ℂ) :
    HasRangeInCompact f ↔ ∀ i j, HasRangeInCompact (fun x => f x i j) :=
  (hasRangeInCompact_pi_iff (Y := n → ℂ) f).trans (forall_congr' fun _ => hasRangeInCompact_pi_iff _)

lemma hasRangeInCompact_GL_iff {X} (f : X → GL n ℂ) :
    HasRangeInCompact f ↔ HasRangeInCompact (fun x => (f x).val) ∧ HasRangeInCompact (fun x => ((f x)⁻¹).val) := by
  refine ⟨fun h => ⟨h.comp Units.continuous_val,
    h.comp (Units.continuous_val.comp continuous_inv)⟩, ?_⟩
  rintro ⟨⟨_,hp,hm⟩,h⟩
  obtain ⟨_,hq,hq'⟩ := h.comp MulOpposite.opHomeomorph.continuous
  exact (hasRangeInCompact_iff_comp_proper Units.isClosedEmbedding_embedProduct.isProperMap).mpr
    ⟨_,hp.prod hq,fun x => ⟨hm x,hq' x⟩⟩

lemma hasRangeInCompact_zpow_mul_iff (n : ℤ) (z : ℂ) :
    HasRangeInCompact (fun t : PuncturedUnitDisk => (t.val : ℂ) ^ n * z) ↔ (n < 0 → z = 0) := by
  constructor
  · rintro ⟨_,hc,h⟩ hn
    by_contra hz
    obtain ⟨C,hC⟩ := hc.exists_bound_of_continuousOn continuousOn_id
    obtain ⟨r,hr⟩ := exists_gt (max 1 (C / ‖z‖))
    have hr1 := (max_lt_iff.mp hr).1
    have hr0 : 0 < r := zero_lt_one.trans hr1
    let u : ℂˣ := Units.mk0 (r : ℂ) (by exact_mod_cast hr0.ne')
    have he : ‖((u⁻¹ : ℂˣ) : ℂ)‖ = r⁻¹ := by simp [u, abs_of_pos hr0]
    have hh := hC _ (h ⟨u⁻¹,by rw [he]; exact inv_le_one_of_one_le₀ hr1.le⟩)
    simp only [id_eq,norm_mul,norm_zpow,he,_root_.inv_zpow] at hh
    rw [← _root_.zpow_neg] at hh
    have : r ≤ r ^ (-n) := by
      simpa using (zpow_le_zpow_right₀ hr1.le (show 1 ≤ -n by omega))
    exact ((max_lt_iff.mp hr).2.trans_le this).not_ge
      ((le_div_iff₀ (norm_pos_iff.mpr hz)).mpr hh)
  · intro h
    refine ⟨_,isCompact_closedBall 0 ‖z‖,fun t => ?_⟩
    rw [Metric.mem_closedBall,dist_zero_right,norm_mul,norm_zpow]
    rcases lt_or_ge n 0 with hn|hn
    · simp [h hn]
    exact mul_le_of_le_one_left (norm_nonneg _)
      (zpow_le_one₀ (norm_pos_iff.mpr t.val.ne_zero) t.property hn)

def IsWeightUpperTriangular (w : n → ℤ) (a : GL n ℂ) : Prop :=
  ∀ i j, w i < w j → a.val i j = 0

lemma boundedConjugation_iff_upperTriangular (z : Deligne →* GL n ℂ) (w : n → ℤ)
    (hz : ∀ t, (z (inverseFirstCocharacter t)).val = diagonal (fun i => (t : ℂ) ^ w i)) (a) :
    BoundedConjugation z a ↔ IsWeightUpperTriangular w a ∧ IsWeightUpperTriangular w a⁻¹ := by
  have step b :
      HasRangeInCompact (fun t : PuncturedUnitDisk =>
        let h := z (inverseFirstCocharacter t.val)
        (h * b * h⁻¹).val) ↔ IsWeightUpperTriangular w b := by
    rw [hasRangeInCompact_matrix_iff]
    refine forall_congr' fun i => forall_congr' fun j => ?_
    have eq (t) :
        (z (inverseFirstCocharacter t) * b * (z (inverseFirstCocharacter t))⁻¹).val i j =
          (t : ℂ) ^ (w i - w j) * b.val i j := by
      rw [← map_inv, show (inverseFirstCocharacter t)⁻¹ = inverseFirstCocharacter t⁻¹ by
        simp [inverseFirstCocharacter], Units.val_mul, Units.val_mul,
        hz,hz,mul_diagonal, diagonal_mul, Units.val_inv_eq_inv_val, _root_.inv_zpow,
        zpow_sub₀ t.ne_zero]
      ring
    simp only [eq,hasRangeInCompact_zpow_mul_iff,sub_neg]
  rw [BoundedConjugation, hasRangeInCompact_GL_iff,step,← step a⁻¹]
  simp only [_root_.mul_inv_rev, inv_inv, mul_assoc]

def weightFiltration (ρ : Representation ℂ Deligne V) (p : ℤ) : Submodule ℂ V :=
  ⨆ pq, ⨆ (_ : p ≤ pq.1), charWeight ρ (deligneCharacter pq)

omit [FiniteDimensional ℂ V] in
lemma charWeight_le_weightFiltration {p : ℤ} {pq : ℤ × ℤ} (h : p ≤ pq.1) :
    charWeight ρ (deligneCharacter pq) ≤ weightFiltration ρ p :=
  le_iSup₂ (f := fun (pq : ℤ × ℤ) (_ : p ≤ pq.1) => charWeight ρ (deligneCharacter pq)) pq h

section
variable (b : Basis m ℂ V) (w : m → ℤ × ℤ)

omit [FiniteDimensional ℂ V] [Fintype m] [DecidableEq m] in
lemma coord_eq_zero_of_weight_ne (hb : ∀ i, b i ∈ charWeight ρ (deligneCharacter (w i)))
    {pq v} (hv : v ∈ charWeight ρ (deligneCharacter pq)) (i) (hne : w i ≠ pq) :
    b.coord i v = 0 := by
  classical
  have eq (s) :
      (b.coord i).comp (ρ s) = (deligneCharacter (w i) s : ℂ) • b.coord i := by
    refine b.ext fun j => ?_
    rw [LinearMap.comp_apply, mem_charWeight.mp (hb j), map_smul, LinearMap.smul_apply]
    by_cases h : j = i
    · rw [h]
    · simp [h]
  by_contra h
  apply hne
  refine deligneCharacter_injective (MonoidHom.ext fun s => Units.ext (mul_right_cancel₀ h ?_))
  have := DFunLike.congr_fun (eq s) v
  rw [LinearMap.comp_apply, mem_charWeight.mp hv, map_smul] at this
  exact this.symm

omit [FiniteDimensional ℂ V] [DecidableEq m] in
lemma mem_weightFiltration_iff (hb : ∀ i, b i ∈ charWeight ρ (deligneCharacter (w i))) {p v} :
    v ∈ weightFiltration ρ p ↔ ∀ i, (w i).1 < p → b.coord i v = 0 := by
  constructor
  · intro hv i h
    have : weightFiltration ρ p ≤ LinearMap.ker (b.coord i) :=
      iSup₂_le fun pq hp _ hu => coord_eq_zero_of_weight_ne b w hb hu i
        (fun e => h.not_ge (e.symm ▸ hp))
    exact this hv
  · intro h
    rw [← b.sum_repr v]
    refine Submodule.sum_mem _ fun i _ => ?_
    rcases lt_or_ge (w i).1 p with hi|hi
    · rw [show b.repr v i = 0 from h i hi,zero_smul]
      exact zero_mem _
    exact Submodule.smul_mem _ _ (charWeight_le_weightFiltration hi (hb i))

omit [FiniteDimensional ℂ V] in
lemma weightUpperTriangular_iff_preserves_filtration (hb : ∀ i, b i ∈ charWeight ρ (deligneCharacter (w i)))
    (r : Representation ℂ G V) (a : G) :
    IsWeightUpperTriangular (fun i => (w i).1) (repMatrix r b a) ↔
      ∀ p, (weightFiltration ρ p).map (r a) ≤ weightFiltration ρ p := by
  simp only [IsWeightUpperTriangular,repMatrix_val, LinearMap.toMatrix_apply, Submodule.map_le_iff_le_comap]
  constructor
  · intro h p v hv
    change r a v ∈ weightFiltration ρ p
    rw [← b.sum_repr v,map_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    rcases lt_or_ge (w j).1 p with hj|hj
    · rw [show b.repr v j = 0 from (mem_weightFiltration_iff b w hb).mp hv j hj,zero_smul,map_zero]
      exact zero_mem _
    · rw [map_smul]
      exact Submodule.smul_mem _ _ ((mem_weightFiltration_iff b w hb).mpr
        (fun i hi => h i j (hi.trans_le hj)))
  · intro h i j hij
    have : r a (b j) ∈ weightFiltration ρ (w j).1 := h _ (charWeight_le_weightFiltration le_rfl (hb j))
    exact (mem_weightFiltration_iff b w hb).mp this i hij

end

lemma boundedConjugation_iff_preserves_filtration (d : QRed G) (hx : HodgeMap G x)
    {r : Representation ℂ G V} (hr : CoeffRegular r)
    (hk : r.ker ≤ Subgroup.center G) (a : G) :
    BoundedConjugation x a.val ↔ ∀ p, (weightFiltration (r.comp (hodgeHom hx)) p).map (r a) =
      weightFiltration (r.comp (hodgeHom hx)) p := by
  obtain ⟨b,w,hb⟩ := exists_basis_of_iSup _
    (iSup_deligneWeight_eq_top (hr.comp (regular_hodgeHom hx))) (finBasis ℂ V)
  have hz (t) : (((repMatrix r b).comp (hodgeHom hx)) (inverseFirstCocharacter t)).val =
      diagonal (fun i => (t : ℂ) ^ (w i).1) := by
    ext i j
    have e := mem_charWeight.mp (hb j) (inverseFirstCocharacter t)
    rw [MonoidHom.comp_apply,deligneCharacter_inverseFirstCocharacter] at e
    rw [MonoidHom.comp_apply,repMatrix_val, LinearMap.toMatrix_apply,e,map_smul]
    by_cases h : i = j
    · subst i; simp
    · simp [diagonal_apply_ne _ h,Ne.symm h]
  have hk' : (repMatrix r b).ker ≤ Subgroup.center G :=
    fun _ h => hk ((repMatrix_eq_one ..).mp h)
  rw [boundedConjugation_iff_map d hx (hr.regular_repMatrix b) hk' a, boundedConjugation_iff_upperTriangular _ _ hz,
    ← map_inv, weightUpperTriangular_iff_preserves_filtration b w hb,
    weightUpperTriangular_iff_preserves_filtration b w hb]
  have eq (g : G) (p : Submodule ℂ V) :
      (p.map (r g)).map (r g⁻¹) = p := by
    rw [← Submodule.map_comp, ← End.mul_eq_comp, ← map_mul, inv_mul_cancel, map_one]
    exact Submodule.map_id _
  rw [← forall_and]
  refine forall_congr' fun p => ?_
  generalize weightFiltration (r.comp (hodgeHom hx)) p = P
  constructor
  · rintro ⟨h,h'⟩
    have e := eq a⁻¹ P
    rw [inv_inv] at e
    exact le_antisymm h (e.ge.trans (Submodule.map_mono h'))
  · intro h
    have e := eq a P
    rw [h] at e
    exact ⟨h.le,e.le⟩

lemma ker_adjointRep_le_center (d : QRed G) : (adjointRep G).ker ≤ Subgroup.center G := by
  intro a ha
  have le : G ≤ Subgroup.centralizer ({a.val} : Set (GL n ℂ)) := by
    rw [d.closed.lieAPI.le_iff_lieOf_le d.connected (zClosed_centralizer _)]
    intro A hA
    rw [mem_lieOf_centralizer]
    rintro _ rfl
    have := congrArg Subtype.val
      (DFunLike.congr_fun ((adjointRep G).mem_ker.mp ha) ⟨A,hA⟩)
    rw [adjointRep_apply,coe_lieConj] at this
    exact this
  exact Subgroup.mem_center_iff.mpr fun b =>
    Subtype.ext (Subgroup.mem_centralizer_iff.mp (le b.property) _ rfl).symm

lemma filtration_eq_map_weightFiltration (hx : HodgeMap G x) (p) :
    filtration G x p = (weightFiltration (adjointHodge hx) p).map (lieOf G).toSubmodule.subtype := by
  simp only [filtration,hodgePiece_eq_map_charWeight hx,weightFiltration,Submodule.map_iSup]

lemma ambientAd_comp_subtype (a : G) :
    (ambientAd G a).comp (lieOf G).toSubmodule.subtype =
      (lieOf G).toSubmodule.subtype.comp (adjointRep G a) := by
  refine LinearMap.ext fun A => ?_
  exact (coe_lieConj a A).symm

lemma adjLinear_comp_entries (a : G) :
    (adjLinear a.val).comp entries.toLinearMap =
      entries.toLinearMap.comp (ambientAd G a) := by
  rfl

omit [FiniteDimensional ℂ V] in
lemma map_eq_of_mem_and_inv_mem {X : Type} [Group X] (r : Representation ℂ X V) (a : X)
    {P Q : Submodule ℂ V} (h : ∀ v ∈ P, r a v ∈ Q) (k : ∀ v ∈ Q, r a⁻¹ v ∈ P) :
    P.map (r a) = Q := by
  refine le_antisymm ?_ fun v hv => ⟨_, k v hv, ?_⟩
  · rintro _ ⟨v,hv,rfl⟩; exact h v hv
  · rw [← End.mul_apply, ← map_mul, mul_inv_cancel, map_one, End.one_apply]

lemma ambientAd_mem_lieOf (a : G) (A) (h : A ∈ lieOf G) : ambientAd G a A ∈ lieOf G := by
  have e : ambientAd G a A = (lieConj a ⟨A,h⟩).val := (coe_lieConj a ⟨A,h⟩).symm
  rw [e]; exact Subtype.property _

lemma adjMove_lieFlag_apply (a : G) (i) :
    adjMove a.val (lieFlag G x) i =
      ((filtration G x i.val).map (ambientAd G a)).map entries.toLinearMap := by
  unfold adjMove lieFlag
  rw [← Submodule.map_comp,adjLinear_comp_entries,Submodule.map_comp]

lemma boundedConjugation_iff_adjMove_lieFlag_eq (d : Datum G x) (a : G) :
    BoundedConjugation x a.val ↔ adjMove a.val (lieFlag G x) = lieFlag G x := by
  have full : BoundedConjugation x a.val ↔
      ∀ p, (filtration G x p).map (ambientAd G a) = filtration G x p := by
    rw [boundedConjugation_iff_preserves_filtration d.qred d.hodge coeffRegular_adjointRep
      (ker_adjointRep_le_center d.qred)]
    refine forall_congr' fun p => ?_
    rw [filtration_eq_map_weightFiltration d.hodge, ← Submodule.map_comp, ambientAd_comp_subtype, Submodule.map_comp,
      (Submodule.map_injective_of_injective (lieOf G).toSubmodule.subtype_injective).eq_iff]
    rfl
  rw [full]
  constructor
  · intro h
    funext i
    rw [adjMove_lieFlag_apply,h]
    rfl
  · intro h p
    obtain ⟨lo,hi⟩ := filtration_extreme_steps d
    rcases lt_or_ge 1 p with hp|hp
    · rw [hi p hp,Submodule.map_bot]
    rcases le_or_gt 0 p with hv|hv
    · let i : Fin 2 := ⟨p.toNat,by omega⟩
      have e : (i.val : ℤ) = p := Int.toNat_of_nonneg hv
      have hh := congrFun h i
      rw [adjMove_lieFlag_apply] at hh
      rw [← e]
      exact Submodule.map_injective_of_injective entries.injective hh
    · rw [lo p hv]
      exact map_eq_of_mem_and_inv_mem _ _ (ambientAd_mem_lieOf _) (ambientAd_mem_lieOf _)

lemma map_hodgePiece_eq (a : G) (x : HMap n) (pq) :
    (hodgePiece G x pq).map (ambientAd G a) = hodgePiece G (conjH a.val x) pq := by
  have h (a : G) (x : HMap n) A (ha : A ∈ hodgePiece G x pq) :
      ambientAd G a A ∈ hodgePiece G (conjH a.val x) pq := by
    refine ⟨ambientAd_mem_lieOf a _ ha.1, fun s => ?_⟩
    rw [← map_smul, ← ha.2 s]
    simp [ambientAd_apply,conjH,mul_assoc]
  refine map_eq_of_mem_and_inv_mem _ _ (h _ _) (fun A ha => ?_)
  simpa only [Subgroup.coe_inv,conjH_inv_cancel] using h a⁻¹ _ A ha

lemma lieFlag_conj {a} (ha : a ∈ G) (x : HMap n) :
    lieFlag G (conjH a x) = adjMove a (lieFlag G x) := by
  funext i
  rw [adjMove_lieFlag_apply ⟨a,ha⟩]
  simp only [lieFlag,filtration,Submodule.map_iSup,map_hodgePiece_eq]

lemma reductive_group_theory (d : QRed G) : ReductiveGroupTheory G :=
  adjoint_group_axioms d (fun p _ D => grades_push p D)

/-- The adapter descends along a compatible central projection with the same Siegel parameters. -/
theorem pushforward_datum : PushforwardDatum := by
  intro n m _ _ _ _ G x g A H p hp
  have d := ((reductive_group_theory A.datum.qred).projection p hp A.datum.hodge).datum A.datum
  obtain ⟨r,hr⟩ := A.M.left.factor p A.datum.qred (A.M.left.central.trans hp.ge)
  let M : Match H A.H :=
    ⟨_,H,d.qred,.refl H,A.M.right.trans r A.sym.qred⟩
  have id {u} (hu : u ∈ H) : M.left.proj u = u := M.left.proj_of_mem hu
  have eq a (ha : a ∈ G) b (hb : b ∈ A.H)
      (h : A.M.left.proj a = A.M.right.proj b) :
      M.left.proj (p.proj a) = M.right.proj b := by
    rw [id (p.mem ha), ← hr _ ha,h]
    exact (A.M.right.trans_proj r A.sym.qred hb).symm
  have fits : M.left.push (p.push x) = M.right.push (symH A.base) :=
    funext fun s => eq _ (A.datum.hodge.mem s) _ (A.sym.mem s) (congrFun A.fits s)
  obtain ⟨e,he⟩ := M.exists_ident d.qred d.hodge A.sym fits
  refine ⟨⟨⟨d,A.H,A.base,A.sym,M,fits⟩,e,he⟩,rfl,rfl,?_,eq⟩
  change ∀ t u : loc A.D, u.val = t.val → (e u).val = p.push (A.ident t).val
  intro t u h
  rw [show u = t from Subtype.ext h]
  have h₁ := A.datum.orbit (domain_subset (A.ident t).property)
  have h₂ := d.orbit (domain_subset (e t).property)
  have ht := A.sym.of_loc t.property
  funext s
  change _ = p.proj _
  rw [← id (h₂.hodge.mem s), ← id (p.mem (h₁.hodge.mem s))]
  exact (congrFun (he t) s).trans
    (eq _ (h₁.hodge.mem s) _ (ht.mem s) (congrFun (A.ident_fits t) s)).symm

end OAI.NumberTheory.Transcendence.MixedTate.Jets.Shimura
