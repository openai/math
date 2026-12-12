module

public import OAI.NumberTheory.Transcendence.Modularity.Def.WildClassification
import OAI.NumberTheory.Transcendence.Modularity.Def.WildExistence
public import OAI.NumberTheory.Transcendence.Modularity.Galois.Anti
public import OAI.NumberTheory.Transcendence.Modularity.Galois.UnitParam
import OAI.NumberTheory.Transcendence.Modularity.CNL.Trdeg

/-!
# Slice: exceptional dimension and conclusion

Count parameters in a frame from Classification.
For the upper triangular shape the remaining entry is a cocycle; by Separated
we bound parameters by EP. In monomial shape count dense parameters: abelianization
or (for index two) the anti-rank bound from local reciprocity. In both cases,
including the frame parameters, we get at most four. Apply the dense trdeg lemma.

-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.Modularity.Def.Wild

open IsLocalRing Function Filter Matrix
open Arith Arith.Local Arith.LocalCoh LocalEP


variable {p : Nat.Primes} {L : Type} [Field L]

def Saturated (S : Subfield L) : Prop :=
  ∀ (n : ℕ), 0 < n → ∀ x : L, x ^ n ∈ S → x ∈ S

def RankBound (v : GR (G p) L) (d : ℕ) : Prop :=
  ∃ (ι : Type) (t : ι → L), Finite ι ∧ Nat.card ι ≤ d ∧
    ∀ S : Subfield L, Saturated S → (∀ i, t i ∈ S) → Dense {g | Defined S (v g)}

lemma RankBound.frame {v : GR (G p) L} {P : GL₂ L} {d N : ℕ}
    (h : RankBound (framed v P) d) {n : ℕ} (t : Fin n → L)
    (hP : ∀ S : Subfield L, (∀ i, t i ∈ S) → Defined S P)
    (hn : d + n ≤ N) : RankBound v N := by
  obtain ⟨ι,x,hι,hcard,h⟩ := h
  refine ⟨ι ⊕ Fin n, Sum.elim x t, inferInstance, ?_, fun S hS hx => ?_⟩
  · rw [Nat.card_sum, Nat.card_fin]
    omega
  · have hP := hP S (fun i => hx (.inr i))
    apply (h S hS (fun i => hx (.inl i))).mono
    intro g hg
    have : v g = P * framed v P g * P⁻¹ := by rw [framed_apply]; simp [← mul_assoc]
    change Defined S (v g)
    exact this.symm ▸ ((hP.mul hg).mul hP.inv)

lemma base_mem [Algebra (k p) L] (S : Subfield L) (x : k p) :
    algebraMap (k p) L x ∈ S := by
  obtain ⟨z,rfl⟩ := ZMod.intCast_surjective x
  simp

def locus (S : Subfield L) (v : GR (G p) L) : Subgroup (G p) where
  carrier := {g | Defined S (v g)}
  one_mem' := by rw [Set.mem_ofPred, map_one]; exact Defined.one _
  mul_mem' := by intros; rw [Set.mem_ofPred, map_mul]; exact Defined.mul ‹_› ‹_›
  inv_mem' := by intros; rw [Set.mem_ofPred, map_inv]; exact Defined.inv ‹_›

lemma Diagonal.ne {m : GL₂ L} (h : Diagonal m) : m 0 0 ≠ 0 := by
  intro e
  exact cross_ne m (by rw [e, h.1]; simp)

lemma Diagonal.defined {S : Subfield L} {m : GL₂ L} (h : Diagonal m)
    (hd : m.det.val ∈ S) (ha : m 0 0 ∈ S) : Defined S m := by
  change m.val.det ∈ S at hd
  rw [det_fin_two, h.1, zero_mul, sub_zero] at hd
  have he := S.div_mem hd ha
  rw [mul_div_cancel_left₀ _ h.ne] at he
  intro i j; fin_cases i <;> fin_cases j <;> simp [h.1,h.2,ha,he]

lemma OffDiagonal.diag {m n : GL₂ L} (h : OffDiagonal m) (k : OffDiagonal n) :
    Diagonal (m*n) := by
  constructor <;> simp [mul_apply, h.1, h.2, k.1, k.2]

lemma OffDiagonal.defined {S : Subfield L} {m : GL₂ L} (h : OffDiagonal m)
    (hd : m.det.val ∈ S) (ha : m 0 1 ∈ S) : Defined S m := by
  change m.val.det ∈ S at hd
  rw [det_fin_two, h.1, zero_mul, zero_sub, neg_mem_iff] at hd
  have hne : m 0 1 ≠ 0 := fun e => cross_ne m (by rw [e, h.1]; simp)
  have he := S.div_mem hd ha
  rw [mul_div_cancel_left₀ _ hne] at he
  intro i j; fin_cases i <;> fin_cases j <;> simp [h.1,h.2,ha,he]

def diagGroup (v : GR (G p) L) : Subgroup (G p) where
  carrier := {g | Diagonal (v g)}
  one_mem' := by simp [Diagonal]
  mul_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    simp [Diagonal, mul_apply, ha, ha', hb, hb']
  inv_mem' := by
    rintro a ⟨ha,ha'⟩
    simp [Diagonal, Matrix.inv_def, adjugate_fin_two, ha, ha']

private lemma diag_char {T : Type} [Group T] (f : T →* GL₂ L) (h : ∀ g, Diagonal (f g)) :
    ∃ c : T →* Lˣ, ∀ g, (c g).val = f g 0 0 :=
  ⟨MonoidHom.toHomUnits
    { toFun := fun g => f g 0 0
      map_one' := by simp
      map_mul' := by intro a b; simp [mul_apply, (h a).1] }, fun _ => rfl⟩

variable [Algebra (k p) L] {v : GR (G p) L}

lemma Determinant.mem (h : Determinant v) (S : Subfield L) (g) :
    (v g).det.val ∈ S := by rw [h]; exact base_mem ..

private lemma diagonal_rank [LocalKW] (hd : Determinant v) (hc : Separated v)
    (h : ∀ g, Diagonal (v g)) : RankBound v 2 := by
  obtain ⟨c,e⟩ := diag_char v h
  have hcom := Abelianization.commutator_subset_ker c
  have hclosed : IsClosed (c.ker : Set (G p)) := by
    change IsClosed {g | c g = 1}
    simp_rw [Units.ext_iff, e]
    exact hc.closed ..
  refine ⟨Fin 2,![v (Frob p) 0 0, v (AbGen.b p) 0 0],inferInstance, by simp, fun S hS hx => ?_⟩
  suffices (locus S v).topologicalClosure = ⊤ from
    dense_iff_closure_eq.mpr (show closure (locus S v : Set (G p)) = _ from by
      rw [← Subgroup.topologicalClosure_coe, this]; rfl)
  have mem (g) (hg : v g 0 0 ∈ S) : g ∈ (locus S v).topologicalClosure :=
    (locus S v).le_topologicalClosure ((h g).defined (hd.mem S _) hg)
  refine AbGen.generate p _ (Subgroup.isClosed_topologicalClosure _) (fun g hg => mem g ?_)
    (mem _ (hx 0)) (mem _ (hx 1)) (mem _ ?_)
  · rw [← e, MonoidHom.mem_ker.mp (hcom hg)]
    exact S.one_mem
  · have hm : 0 < AbGen.M p := by have := p.prop.two_le; unfold AbGen.M; split <;> omega
    have he := Subgroup.topologicalClosure_minimal _ hcom hclosed (AbGen.c_pow_mem p)
    apply hS _ hm
    rw [← e, ← Units.val_pow_eq_pow_val, ← map_pow, MonoidHom.mem_ker.mp he]
    exact S.one_mem

lemma monomial_rank [LocalKW] [CFT.Reciprocity] (hd : Determinant v) (hc : Separated v)
    (h : ∀ g, Diagonal (v g) ∨ OffDiagonal (v g)) : RankBound v 2 := by
  let H := diagGroup v
  have off (g) (hg : g ∉ H) := (h g).resolve_left hg
  by_cases he : ∀ g, g ∈ H
  · exact diagonal_rank hd hc he
  obtain ⟨g₀,h₀⟩ := not_forall.mp he
  have mul (x y) (hx : x ∉ H) (hy : y ∉ H) : x*y ∈ H := by
    change Diagonal (v _)
    rw [map_mul]
    exact (off x hx).diag (off y hy)
  have idx : H.index = 2 := by
    refine Subgroup.index_eq_two_iff.mpr ⟨g₀,fun g => ?_⟩
    by_cases hg : g ∈ H
    · exact Or.inr ⟨hg, fun e => h₀ ((H.mul_mem_cancel_left hg).mp e)⟩
    · exact Or.inl ⟨mul g g₀ hg h₀,hg⟩
  have op : IsOpen (H : Set (G p)) := by
    have : (H : Set (G p)) = {g | v g 0 0 = 0}ᶜ := Set.ext fun g =>
      ⟨fun hg => Diagonal.ne hg, fun e => by_contra fun hg => e (off g hg).1⟩
    rw [this]; exact (hc.closed ..).isOpen_compl
  obtain ⟨c,e⟩ := diag_char (v.comp H.subtype) (fun g => g.property)
  change ∀ g, (c g).val = v g.val 0 0 at e
  have hclosed : IsClosed (c.ker : Set H) := by
    change IsClosed {g | c g = 1}
    simp_rw [Units.ext_iff, e]
    exact (hc.closed ..).preimage continuous_subtype_val
  let n := Nat.card (k p)ˣ
  have powers (g) (hg : g ∉ H) : g^(2*n) ∈ c.ker.map H.subtype := by
    let a : H := ⟨g^2, by rw [sq]; exact mul _ _ hg hg⟩
    refine ⟨a^n, MonoidHom.mem_ker.mpr ?_, by rw [pow_mul]; rfl⟩
    have hv : (c a).val = - (v g).det.val := by
      rw [e]
      change v (g^2) 0 0 = - (v g).val.det
      rw [sq, map_mul]
      simp [det_fin_two, mul_apply, (off g hg).1]
    rw [hd, ← map_neg] at hv
    rw [map_pow, Units.ext_iff, Units.val_pow_eq_pow_val, hv, ← map_pow,
      ← Units.val_neg, ← Units.val_pow_eq_pow_val, pow_card_eq_one']
    simp
  obtain ⟨a,m,hm,ha⟩ := exists_anti_dense H op idx c.ker hclosed
    (Abelianization.commutator_subset_ker c) n Nat.card_pos powers
  refine ⟨Fin 2, ![(c a).val, v g₀ 0 1], inferInstance, by simp, fun S hS hx => ?_⟩
  let T := (locus S v).topologicalClosure
  have mem (y : H) : y.val ∈ T := by
    have hc : IsClosed {y : H | y.val ∈ T} :=
      ((locus S v).isClosed_topologicalClosure).preimage continuous_subtype_val
    refine closure_minimal ?_ hc (ha y)
    rintro z ⟨j,hj⟩
    apply (locus S v).le_topologicalClosure
    apply Diagonal.defined z.property (hd.mem S _)
    apply hS _ hm
    rw [MonoidHom.mem_ker, map_mul, map_pow, map_pow, mul_eq_one_iff_eq_inv] at hj
    rw [← e, ← Units.val_pow_eq_pow_val, hj]
    simp only [Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val]
    exact S.inv_mem (S.pow_mem (hx 0) _)
  intro g
  change g ∈ T
  by_cases hg : g ∈ H
  · exact mem ⟨g,hg⟩
  have mem₀ : g₀ ∈ T :=
    (locus S v).le_topologicalClosure ((off g₀ h₀).defined (hd.mem S _) (hx 1))
  exact (T.mul_mem_cancel_left mem₀).mp (mem ⟨_,mul g₀ g h₀ hg⟩)

private lemma interpolate [Theory] (hp : p.val ≤ 5) (z : G p → L)
    (h : ∀ x : L, x ≠ 0 → ∃ φ : Module.Dual (k p) L, φ x ≠ 0 ∧
      φ ∘ z ∈ Z (inverseCyclo p)) :
    ∃ (ι : Type) (t : ι → L), Finite ι ∧ Nat.card ι ≤ 3 ∧
      ∀ S : Subfield L, (∀ i, t i ∈ S) → ∀ g, z g ∈ S := by
  classical
  let ev (g : G p) : Module.Dual (k p) (Z (inverseCyclo p)) :=
    (LinearMap.proj g).comp (Z (inverseCyclo p)).subtype
  obtain ⟨hf,hr⟩ := Theory.inverse p hp
  obtain ⟨ι,s,hι,hn,he⟩ := coordinates ev (fun _ e => Subtype.ext (funext e))
  let e := LinearEquiv.ofBijective (LinearMap.pi (ev ∘ s)) he
  refine ⟨ι,z ∘ s,hι, hn.trans_le hr, fun S ht g => ?_⟩
  let := Fintype.ofFinite ι
  let a (i) := ev g (e.symm (Pi.single i 1))
  suffices z g = ∑ i, a i • z (s i) by
    rw [this]
    exact S.sum_mem (fun i _ => by rw [Algebra.smul_def]; exact S.mul_mem (base_mem ..) (ht i))
  by_contra ne
  obtain ⟨φ,hφ,hz⟩ := h _ (sub_ne_zero.mpr ne)
  apply hφ
  rw [map_sub, map_sum, sub_eq_zero]
  let x : Z (inverseCyclo p) := ⟨_,hz⟩
  change ev g x = _
  rw [← e.symm_apply_apply x,
    show e x = ∑ i, e x i • Pi.single i 1 by ext; simp [Pi.single_apply],
    map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, map_smul, map_smul]
  exact mul_comm ..

lemma single_rank [Theory] (hp : p.val ≤ 5) (hd : Determinant v) (hc : Separated v)
    (h : ∀ g, Single (v g)) : RankBound v 3 := by
  choose d hd' using show ∀ g, ∃ d : k p, v g 1 1 = algebraMap (k p) L d by
    intro g
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (h g).2 with e|e
    · rw [e, hd]; exact ⟨_,rfl⟩
    · rw [e, hd, ← map_neg]; exact ⟨_,rfl⟩
  have ne (g) : v g 1 1 ≠ 0 := by
    intro e
    exact cross_ne _ (by rw [e, (h g).1]; simp)
  have cont : Continuous d := by
    rw [continuous_iff_isClosed]
    intro s _
    rw [← Set.biUnion_preimage_singleton]
    refine (Set.toFinite s).isClosed_biUnion fun x _ => ?_
    rw [show d ⁻¹' {x} = {g | d g = x} by ext; simp]
    simpa only [hd', (algebraMap (k p) L).injective.eq_iff] using
      (hc.closed 1 1 (algebraMap (k p) L x))
  have ratio (g) :
      v g 0 0 / v g 1 1 = algebraMap (k p) L (cycRed p g).val⁻¹ := by
    rw [map_inv₀, ← hd]
    calc
      _ = (v g 0 0 * v g 1 1) / (v g 1 1)^2 := by rw [sq, mul_div_mul_right _ _ (ne g)]
      _ = _ := by
        have : v g 0 0 * v g 1 1 = (v g).det.val := by
          rw [show (v g).det.val = (v g).val.det from rfl, det_fin_two, (h g).1]
          simp
        rw [this, (h g).2]
        field_simp
  let z (g) := v g 0 1 / v g 1 1
  have interp (x) (hx : x ≠ 0) :
      ∃ φ : Module.Dual (k p) L, φ x ≠ 0 ∧ φ ∘ z ∈ Z (inverseCyclo p) := by
    obtain ⟨φ,hφ,hc⟩ := hc 0 1 x hx
    refine ⟨φ,hφ,?_,fun a b => ?_⟩
    · suffices Continuous (φ ∘ z) from fun _ => (isOpen_discrete _).preimage this
      have : Continuous (fun g => (d g)⁻¹) := continuous_of_discreteTopology.comp cont
      apply (this.mul hc).congr
      intro g
      change (d g)⁻¹ • φ (v g 0 1) = φ (v g 0 1 / v g 1 1)
      rw [← map_smul, Algebra.smul_def, map_inv₀, ← hd', mul_comm, ← div_eq_mul_inv]
    · change φ (z (a*b)) = (cycRed p a)⁻¹.val • φ (z b) + φ (z a)
      rw [← map_smul, ← map_add, Algebra.smul_def, Units.val_inv_eq_inv_val, ← ratio]
      congr 1
      simp [z, mul_apply, (h a).1]
      field_simp [ne]
  obtain ⟨ι,t,hι,hn,hz⟩ := interpolate hp z interp
  refine ⟨ι,t,hι,hn,fun S _ ht g => subset_closure ?_⟩
  have hs : v g 1 1 ∈ S := by rw [hd']; exact base_mem ..
  have hs₁ : v g 0 0 ∈ S := by
    rw [← div_mul_cancel₀ (v g 0 0) (ne g), ratio]
    exact S.mul_mem (base_mem ..) hs
  have hs₂ : v g 0 1 ∈ S := by
    rw [← div_mul_cancel₀ (v g 0 1) (ne g)]
    exact S.mul_mem (hz S ht g) hs
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hs,hs₁,hs₂,(h g).1]

variable {ρ : Residual p} {B : CNL (k p)} {u : GR (G p) B}

lemma rank_to_dim {d} (h : Slice ρ u) (f : B →ₐ[k p] L) (hf : Injective f)
    (rank : RankBound (u.map f.toRingHom) d) : ringKrullDim B ≤ d := by
  obtain ⟨ι,t,hι,hn,ht⟩ := rank
  let K := Subfield.closure (Set.range (algebraMap (k p) L) ∪ Set.range t)
  let S := (algebraicClosure K L).toSubfield
  have sat : Saturated S := fun _ hm _ e =>
    mem_algebraicClosure_iff.mpr (IsAlgebraic.of_pow hm (mem_algebraicClosure_iff.mp e))
  have contains (i) : t i ∈ S :=
    (algebraicClosure K L).algebraMap_mem ⟨t i,Subfield.subset_closure (Or.inr ⟨i,rfl⟩)⟩
  let T := Algebra.adjoin (k p) {x : B | f x ∈ S}
  have dense : Dense (T : Set B) := by
    intro x
    change x ∈ T.topologicalClosure
    refine CNL.mem_of_dense h.dense _ T.isClosed_topologicalClosure ?_ x
    rintro y (hy|⟨⟨g,i,j⟩,rfl⟩)
    · apply T.le_topologicalClosure
      apply Algebra.subset_adjoin
      change f y ∈ S
      rcases hy.1 with rfl|hy
      · simp
      · exact sat _ hy.orderOf_pos _ (by rw [← map_pow, pow_orderOf_eq_one, map_one]; exact S.one_mem)
    · have cl : IsClosed {x | u x i j ∈ T.topologicalClosure} :=
        T.isClosed_topologicalClosure.preimage (by have := h.cont; fun_prop)
      refine closure_minimal ?_ cl (ht S sat contains g)
      intro a ha
      apply T.le_topologicalClosure
      apply Algebra.subset_adjoin
      exact ha i j
  refine (CNL.dim_le_of_dense_algebraic B dense f hf t
    (fun _ e => mem_algebraicClosure_iff.mp e)).trans ?_
  rw [show ringKrullDim (k p) = 0 from Order.krullDim_eq_zero_of_unique, zero_add]
  exact_mod_cast hn

variable [Theory] [LocalKW] [CFT.Reciprocity]

lemma exceptional_rank [IsAlgClosed L] (hp : p.val ≤ 5) (h : Slice ρ u)
    (bad : ¬ ∃ d : B, d ≠ 0 ∧ Kills u d) (f : B →ₐ[k p] L) :
    RankBound (u.map f.toRingHom) 4 := by
  have hd := determinant_map h f
  rcases classify h bad f with ⟨t,P,hP,hv⟩|⟨t,s,P,hP,hv⟩
  · exact (single_rank hp (hd.framed P) (separated_framed h f P) hv).frame
      ![t] (fun S h => hP S (h 0)) (by decide)
  · exact (monomial_rank (hd.framed P) (separated_framed h f P) hv).frame
      ![t,s] (fun S h => hP S (h 0) (h 1)) (by decide)

lemma exceptional_dim [IsDomain B] (hp : p.val ≤ 5) (h : Slice ρ u)
    (bad : ¬ ∃ d : B, d ≠ 0 ∧ Kills u d) :
    ringKrullDim B + 2 ≤ 6 := by
  let F := FractionRing B
  let f := (IsScalarTower.toAlgHom (k p) F (AlgebraicClosure F)).comp
    (IsScalarTower.toAlgHom (k p) B F)
  have hf : Injective f :=
    (algebraMap F (AlgebraicClosure F)).injective.comp (IsFractionRing.injective B _)
  have hdim := rank_to_dim h f hf (exceptional_rank hp h bad f)
  exact (add_le_add_left hdim 2).trans (by norm_num)

theorem assemblyStepSlice : SliceBound := by
  intro p hp ρ A u h I hI
  have := CNL.isLocalRing_quotient hI.ne_top
  let Q := A.quotient I hI.ne_top
  let f : A →ₐ[k p] Q := Ideal.Quotient.mkₐ _ _
  have hf : Surjective f := Ideal.Quotient.mkₐ_surjective _ _
  by_cases good : ∃ d : Q, d ≠ 0 ∧ Kills (u.map f.toRingHom) d
  · right
    exact generic_rank (B := Q) hp h hf good
  · left
    exact exceptional_dim hp (h.map f hf) good

end OAI.NumberTheory.Transcendence.Modularity.Def.Wild
