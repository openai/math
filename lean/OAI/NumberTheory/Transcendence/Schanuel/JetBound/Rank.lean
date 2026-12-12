module

public import Mathlib.Data.Finsupp.MonomialOrder.DegLex
public import OAI.NumberTheory.Transcendence.Schanuel.JetBound.Connection
public import OAI.NumberTheory.Transcendence.Groups.VecSpan
public import OAI.NumberTheory.Transcendence.Fields.Kaehler
public import OAI.NumberTheory.Transcendence.Shared.PolyAction.Span
import Mathlib.Algebra.Polynomial.Derivation

/-!
# Rank of the logarithmic jet space

When the transcendence degree is at most `r`, the order-`n` jet space has rank at most
`(n + 1)^r`. Projecting along linear functionals shows that derivatives over a field
extension still carry each jet space into the next.

Translate the center to zero and choose transverse axes in the image of `omega y z`. The
raising operators extend each pivot in the retained axes to a family of transverse
pivots. Counting this family bounds the number of retained pivots. See the section on
jets on the sheet group in the Schanuel manuscript.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.JetBound

open PolyAction Matrix Groups

variable {ι K : Type*} [Fintype ι] {d : ℕ}

section Width
variable [Field K] [CharZero K]

private lemma exists_partials {I : Type*} [Finite I] {x : I → K}
    (hx : IsTranscendenceBasis ℚ x) :
    ∃ f : I → Derivation ℚ K K, (∀ i j, Function.Commute (f i) (f j)) ∧
      Submodule.span K (Set.range f) = ⊤ := by
  classical
  let := Fintype.ofFinite I
  choose f hf using fun i => Fields.exists_derivation hx.1 (fun j => if i = j then (1 : K) else 0)
  refine ⟨f, fun i j a => ?_, ?_⟩
  · have he : ⁅f i, f j⁆ = 0 := by
      refine Fields.deriv_ext hx (fun k => ?_)
      change f i (f j (x k)) - f j (f i (x k)) = 0
      simp [hf, apply_ite]
    exact sub_eq_zero.mp (show ⁅f i, f j⁆ a = 0 from by rw [he]; rfl)
  · refine top_unique fun D _ => ?_
    have he : D = ∑ i, D (x i) • f i := by
      refine Fields.deriv_ext hx (fun j => ?_)
      symm
      rw [← Derivation.coeFnAddMonoidHom_apply, map_sum, Finset.sum_apply]
      simp [hf]
    rw [he]
    exact Submodule.sum_mem _ (fun i _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self _)))

lemma jet_width {r : ℕ} (hr : Algebra.trdeg ℚ K ≤ (r : Cardinal)) (y z : ι → K) (n : ℕ) :
    Module.finrank K (jet d y z n) ≤ (n + 1)^r := by
  classical
  obtain ⟨I,hI⟩ := exists_isTranscendenceBasis ℚ K
  rw [← hI.cardinalMk_eq_trdeg] at hr
  have := Cardinal.mk_lt_aleph0_iff.mp (hr.trans_lt Cardinal.natCast_lt_aleph0)
  let := Fintype.ofFinite I
  rw [Cardinal.mk_fintype, Nat.cast_le] at hr
  obtain ⟨f,hf,hs⟩ := exists_partials hI
  obtain ⟨b,hb⟩ := jet_cover (d:=d) (n:=n) (y:=y) (z:=z) f hf hs
  refine (Submodule.finrank_mono hb).trans ((finrank_span_le_card _).trans ?_)
  rw [Set.toFinset_card]
  exact (Fintype.card_range_le _).trans ((Mon.card_le _ _).trans (Nat.pow_le_pow_right (by simp) hr))

end Width

section Extension
variable [Field K] {F : Type*} [Field F]

private lemma extractVec [Algebra K F] (l : F →ₗ[K] K) (v : ι → F) :
    (isBC_vecMap (algebraMap K F)).extract l v = l ∘ v := by
  induction v using (isBC_vecMap (n := ι) (algebraMap K F)).induction with
  | smul s x =>
    rw [IsBC.extract_smul_apply]
    ext i; simp [mul_comm s, ← Algebra.smul_def, mul_comm (l s)]
  | add _ _ a b => ext; simp [a,b]

variable [CharZero K] [CharZero F]

private lemma nabla_extract [Algebra K F] (l : F →ₗ[K] K) (D : Derivation ℚ F F)
    (y : ι → K) (v : Mon ι d → K) :
    l ∘ nabla D (vecMap (algebraMap K F) y) (vecMap (algebraMap K F) v) =
    nabla (l.compDer (D.compAlgebraMap K)) y v := by
  ext m
  simp only [nabla_apply, Function.comp_apply, vecMap_apply, map_sub, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  change _ = l (D (algebraMap K F (y i))) / _ * _
  rw [div_eq_mul_inv, mul_assoc, ← map_inv₀, ← map_natCast (algebraMap K F),
      ← map_mul, ← map_mul, mul_comm _ (algebraMap K F _),
      ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm _ (l _),
      div_eq_mul_inv, mul_assoc]

lemma nabla_mem_vecSpanJet (σ : K →+* F) (D : Derivation ℚ F F)
    {y z : ι → K} {v : Mon ι d → F} {n : ℕ} (hv : v ∈ vecSpan σ (jet d y z n)) :
    nabla D (vecMap σ y) v ∈ vecSpan σ (jet d y z (n+1)) := by
  let := σ.toAlgebra
  refine nabla_mem_of_mem_span (vecSpan_mono σ (jet_mono (Nat.le_succ n))) ?_ hv
  rintro _ ⟨v,hv,rfl⟩
  apply (isBC_vecMap (algebraMap K F)).mem_spanMap_iff.mpr
  intro l
  rw [extractVec]
  change _ ∘ nabla D (vecMap (algebraMap K F) y) (vecMap (algebraMap K F) v) ∈ _
  rw [nabla_extract]
  exact nabla_mem_jet hv

end Extension

section Motion

variable [CommRing K]

private lemma deriv_evalVec {R : Type*} [CommRing R] [Algebra R K]
    (D : Derivation R K K) (x : ι → K) :
    D ∘ evalVec d x = raiseL (D ∘ x) (evalVec d x) := by
  classical
  have product (f : ι → K) (s : Finset ι) :
      D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s h ih =>
      rw [Finset.prod_insert h, Finset.sum_insert h, Finset.erase_insert h, D.leibniz,
        smul_eq_mul, smul_eq_mul, add_comm, ih, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.erase_insert_of_ne (by exact ne_of_mem_of_not_mem hj h |>.symm),
        Finset.prod_insert (fun hx => h (Finset.mem_of_mem_erase hx)), mul_assoc]
  ext m
  rw [raiseL_apply, Function.comp_apply, evalVec_eq, monoEval_prod, product]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [evalVec_eq, monoEval_prod, ← Finset.mul_prod_erase _ _ hi, D.leibniz_pow,
    show (lower m i).val i = m.val i - 1 by simp [lower_val], show
      ∏ j ∈ Finset.univ.erase i, x j ^ (lower m i).val j =
      ∏ j ∈ Finset.univ.erase i, x j ^ m.val j by
        exact Finset.prod_congr rfl fun j hj => by
          simp [lower_val,Finsupp.single_eq_of_ne (Finset.mem_erase.mp hj).1],
    Function.comp_apply, smul_eq_mul, nsmul_eq_mul]
  ring

open Polynomial

private def line (x a : ι → K) := fun i => C (x i) + C (a i) * X

private def slopePoly (p : K[X]) : K := (evalRingHom 0) (derivative' p)

private lemma slope_line (x a : ι → K) :
    slopePoly ∘ evalVec d (line x a) = raiseL a (evalVec d x) := by
  change (evalRingHom 0) ∘ (⇑derivative' ∘ _) = _
  rw [deriv_evalVec]
  ext m
  simp only [Function.comp_apply, raiseL_apply, map_sum, map_mul, map_natCast,
    evalVec_eq, map_monoEval]
  simp [line, derivative'_apply]

private lemma slope_mulVec {J : Type*} (M : Matrix J ι K) (p : ι → K[X]) :
    slopePoly ∘ (M.map C *ᵥ p) = M *ᵥ (slopePoly ∘ p) := by
  ext
  simp only [mulVec, dotProduct, slopePoly, Function.comp_apply, Matrix.map_apply, map_sum,
    derivative'_apply, derivative_C_mul, map_mul]
  simp

private lemma raise_eval {J : Type*} [Fintype J] (M : Matrix J ι K) (b : J → K) (x a : ι → K) :
    affMat d M b *ᵥ raiseL a (evalVec d x) = raiseL (M *ᵥ a) (affMat d M b *ᵥ evalVec d x) := by
  rw [← slope_line, ← slope_mulVec, map_affMat, affMat_mulVec_evalVec, affMat_mulVec_evalVec,
    ← slope_line]
  congr 2
  ext i
  simp [line, mulVec, dotProduct, Finset.sum_mul, mul_assoc, mul_add, Finset.sum_add_distrib]
  abel

end Motion

variable [Field K] [CharZero K]

lemma raise_aff {J : Type*} [Fintype J] (M : Matrix J ι K) (b : J → K) (a : ι → K)
    (v : Mon ι d → K) :
    affMat d M b *ᵥ raiseL a v = raiseL (M *ᵥ a) (affMat d M b *ᵥ v) := by
  have := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hv : v ∈ Submodule.span K (Set.range (evalVec d)) := by rw [span_evalVec]; trivial
  induction hv using Submodule.span_induction with
  | mem _ hv => obtain ⟨_,rfl⟩ := hv; exact raise_eval ..
  | zero => simp
  | add _ _ _ _ hv hw => simp [mulVec_add, hv, hw]
  | smul _ _ _ hv => simp [mulVec_smul, hv]

lemma nabla_translate [DecidableEq ι] (D : Derivation ℚ K K)
    (y z : ι → K) (v : Mon ι d → K) :
    nabla D y (affMat d 1 z *ᵥ v) =
      affMat d 1 z *ᵥ (D ∘ v + raiseL (D ∘ z - dlog y D) v) := by
  have := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  have hv : v ∈ Submodule.span K (Set.range (evalVec d)) := by rw [span_evalVec]; trivial
  induction hv using Submodule.span_induction with
  | mem _ hv =>
    obtain ⟨x,rfl⟩ := hv
    rw [deriv_evalVec, mulVec_add, raise_aff, raise_aff, affMat_mulVec_evalVec,
      nabla, deriv_evalVec, one_mulVec, one_mulVec, one_mulVec,
      show D ∘ (x+z) = D ∘ x + D ∘ z from funext fun _ => map_add D _ _]
    simp; abel
  | zero =>
    have e : D ∘ (0 : Mon ι d → K) = 0 := by ext; simp
    simp [e,nabla_zero]
  | add v w _ _ hv hw =>
    rw [mulVec_add, nabla_add, hv, hw,
      show D ∘ (v+w) = D ∘ v + D ∘ w from funext fun _ => map_add D _ _,
      map_add, ← mulVec_add, add_add_add_comm]
  | smul c v _ hv =>
    have dc : D ∘ (c • v) = D c • v + c • (D ∘ v) := by ext; simp [D.leibniz]; ring
    rw [mulVec_smul, nabla_smul, hv, dc, map_smul, add_assoc, ← smul_add]
    simp [mulVec_add,mulVec_smul]

/-! ## Highest weight coordinate

We'll count pivots in graded lex order after a linear change of variables.
-/

section Pivot

variable {J : Type*}

def low (ι : Type*) (K : Type*) [Field K] (d l : ℕ) :
    Submodule K (Mon ι d → K) where
  carrier := {v | ∀ a, l < a.val.degree → v a = 0}
  add_mem' hx hy a ha := by rw [Pi.add_apply, hx a ha, hy a ha, add_zero]
  smul_mem' _ _ hx a ha := by rw [Pi.smul_apply,hx a ha,smul_zero]
  zero_mem' := fun _ _ => rfl

omit [CharZero K] in
lemma aff_mem_low {l} (M : Matrix J ι K) {v} (hv : v ∈ low ι K d l) :
    affMat d M 0 *ᵥ v ∈ low J K d l := by
  intro a ha
  refine Finset.sum_eq_zero fun b _ => ?_
  change affMat d M 0 a b * v b = 0
  by_cases h : affMat d M 0 a b = 0
  · rw [h, zero_mul]
  rw [hv b (by rwa [degree_eq_of_affMat h]), mul_zero]

variable [LinearOrder J]

def leads (a : Mon J d) (v : Mon J d → K) : Prop :=
  v a ≠ 0 ∧ ∀ b, toDegLex a.val < toDegLex b.val → v b = 0

def pivots (S : Submodule K (Mon J d → K)) : Set (Mon J d) :=
  {a | ∃ v ∈ S, leads a v}

omit [CharZero K] in
lemma card_pivots [Finite J] (S : Submodule K (Mon J d → K)) :
    Nat.card (pivots S) = Module.finrank K S := by
  classical
  rw [Nat.card_eq_fintype_card]
  apply le_antisymm
  · have ex (a : pivots S) : ∃ v : S, leads a.val v.val :=
      let ⟨v,hv,l⟩ := a.prop; ⟨⟨v,hv⟩,l⟩
    choose v hv using ex
    refine LinearIndependent.fintype_card_le_finrank (b:=v) ?_
    rw [Fintype.linearIndependent_iff]
    intro f h a
    by_contra ha
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => f i ≠ 0))
      (fun i => toDegLex i.val.val) ⟨a, by simp [ha]⟩
    let pr := (LinearMap.proj b.val).comp S.subtype
    replace h := congrArg pr h
    rw [map_zero,map_sum,Finset.sum_eq_single b,map_smul,smul_eq_mul] at h
    · exact mul_ne_zero (Finset.mem_filter.mp hb).2 (hv b).1 h
    · intro c hc hcb
      by_cases f0 : f c = 0
      · rw [f0,zero_smul,map_zero]
      have lt := (hmax c (Finset.mem_filter.mpr ⟨hc,f0⟩)).lt_of_ne (fun e =>
        hcb (Subtype.ext (Mon.ext (toDegLex_injective e))))
      rw [map_smul, show pr (v c) = 0 from (hv c).2 _ lt, smul_zero]
    · simp
  · let f : S →ₗ[K] (pivots S → K) :=
      LinearMap.pi fun a => (LinearMap.proj a.val).comp S.subtype
    suffices Function.Injective f by simpa using LinearMap.finrank_le_finrank_of_injective this
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro v hv
    ext a
    by_contra ha
    obtain ⟨b,hb,hmax⟩ := Finset.exists_max_image (Finset.univ.filter (fun i => v.val i ≠ 0))
      (fun i => toDegLex i.val) ⟨a, Finset.mem_filter.mpr ⟨Finset.mem_univ _,ha⟩⟩
    have nz := (Finset.mem_filter.mp hb).2
    have hb : b ∈ pivots S := by
      refine ⟨_,v.prop,nz,fun c hc => by_contra fun ne => hc.not_ge (hmax c ?_)⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩
    exact nz (congrFun hv ⟨b,hb⟩)

variable {a b : Mon J d} {v u : Mon J d → K}

omit [CharZero K] in
lemma leads.mem_low (hv : leads a v) : v ∈ low J K d a.val.degree :=
  fun _ hc => hv.2 _ (Finsupp.DegLex.lt_iff.mpr (.inl hc))

lemma leads.raise [Fintype J] (hv : leads a v)
    (hu : u ∈ low J K d a.val.degree)
    (j : J) (hb : b.val = a.val + Finsupp.single j 1) :
    leads b (u + raiseL (Pi.single j 1) v) := by
  have aux (c) : (u + raiseL (Pi.single j 1) v) c =
      u c + c.val j * v (lower c j) := by
    rw [Pi.add_apply, raiseL_apply, Finset.sum_eq_single j, Pi.single_eq_same, one_mul]
    · intro i _ ne
      rw [Pi.single_eq_of_ne ne, zero_mul]
    · simp
  have lt : a.val.degree < b.val.degree := by simp [hb]
  constructor
  · rw [aux, hu b lt, zero_add, show lower b j = a by
      exact Mon.ext (by simp [lower_val,hb])]
    refine mul_ne_zero (Nat.cast_ne_zero.mpr ?_) hv.1
    simp [hb]
  · intro c hc
    have le : b.val.degree ≤ c.val.degree := by
      rcases Finsupp.DegLex.lt_iff.mp hc with h | ⟨h,_⟩
      · exact h.le
      exact le_of_eq h
    rw [aux, hu c (lt.trans_le le), zero_add]
    by_cases hz : c.val j = 0
    · rw [hz,Nat.cast_zero,zero_mul]
    rw [hv.2 (lower c j) ?_,mul_zero]
    have le : Finsupp.single j 1 ≤ c.val := Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hz)
    by_contra! h
    apply hc.not_ge
    rw [hb,toDegLex_add, ← tsub_add_cancel_of_le le, toDegLex_add]
    gcongr
    exact h

end Pivot

/-- At a chosen (prospective) logarithm `z`, discrepancy of `D`
from the rule of logarithmic differentiation. -/
def omega (y z : ι → K) : Derivation ℚ K K →ₗ[K] (ι → K) where
  toFun D := D ∘ z - dlog y D
  map_add' _ _ := by ext; simp; abel
  map_smul' _ _ := by ext; simp [mul_sub]

def sectionJet {J : Type*} [Fintype J] (S : Submodule K (Mon ι d → K))
    (z : ι → K) (B : Matrix ι J K) : Submodule K (Mon J d → K) :=
  S.comap (affMat d B z).mulVecLin

/-- Advancing a pivot of the jet subspace expressed in an arbitrary basis.
To leading order the derivative just multiplies an appropriate polynomial
by a variable. Derivatives of the (possibly moving!) basis affect only
lower terms, due to homogeneity. -/
lemma advance {J : Type*} [Fintype J] [LinearOrder J]
    {S T : Submodule K (Mon ι d → K)} {B : Matrix ι J K}
    (C : Matrix J ι K) [DecidableEq ι] (inv : B * C = 1)
    {y z : ι → K} {a b : Mon J d}
    (hs : ∀ D v, v ∈ S → nabla D y v ∈ T)
    (ha : a ∈ pivots (sectionJet S z B)) (j : J)
    (dir : B *ᵥ Pi.single j 1 ∈ LinearMap.range (omega y z))
    (hb : b.val = a.val + Finsupp.single j 1) :
    b ∈ pivots (sectionJet T z B) := by
  obtain ⟨v,hv,l⟩ := ha
  obtain ⟨D,e⟩ := dir
  change D ∘ z - dlog y D = _ at e
  let dv := D ∘ (affMat d B 0 *ᵥ v)
  have lowDV : dv ∈ low ι K d a.val.degree := by
    intro m hm
    unfold dv; rw [Function.comp_apply,aff_mem_low B l.mem_low m hm,map_zero]
  refine ⟨_, ?_, l.raise (aff_mem_low C lowDV) j hb⟩
  change affMat d B z *ᵥ _ ∈ T
  change affMat d B z *ᵥ _ ∈ S at hv
  rw [show affMat d B z = affMat d 1 z * affMat d B 0 by simp [affMat_mul],
    ← mulVec_mulVec] at hv ⊢
  specialize hs D _ hv
  rw [nabla_translate, e, ← raise_aff] at hs
  rwa [mulVec_add (affMat _ B _), mulVec_mulVec, ← affMat_mul_linear, inv,
    affMat_one, one_mulVec]

section ShiftCount
variable {J R : Type*} [Fintype J] [Fintype R]

omit [Fintype R] in
private lemma singleInd {P : (R →₀ ℕ) → Prop} (u : R →₀ ℕ) (zero : P 0)
    (succ : ∀ v j, P v → P (v + Finsupp.single j 1)) : P u := by
  induction u using Finsupp.induction₂ with
  | zero => exact zero
  | add_single j c _ _ _ ih =>
    rename_i hc
    clear hc
    induction c with
    | zero => simpa
    | succ c ih => rw [Finsupp.single_add, ← add_assoc]; exact succ _ _ ih

omit [CharZero K] in
lemma shiftCount [LinearOrder (J ⊕ R)]
    {l m : ℕ} (hl : 2*l ≤ d) (S : ℕ → Submodule K (Mon (J ⊕ R) d → K))
    (mono : Monotone S)
    (step : ∀ n a b j, a ∈ pivots (S n) →
      b.val = a.val + Finsupp.single (.inr j) 1 → b ∈ pivots (S (n+1)))
    (V : Submodule K (Mon (J ⊕ R) d → K))
    (sub : V ≤ S m)
    (status : ∀ a ∈ pivots V, a.val.degree ≤ l ∧ ∀ j, a.val (.inr j) = 0) :
    Module.finrank K V * Fintype.card (Mon R l) ≤ Module.finrank K (S (m+l)) := by
  rw [← card_pivots, ← Nat.card_eq_fintype_card, ← Nat.card_prod, ← card_pivots]
  have lift (a : pivots V) (u : R →₀ ℕ) (hu : u.degree ≤ l) :
      ∃ b ∈ pivots (S (m+u.degree)), b.val = a.val.val + u.mapDomain Sum.inr := by
    induction u using singleInd with
    | zero =>
      simp only [map_zero, add_zero]
      obtain ⟨v,hv,h⟩ := a.prop
      exact ⟨_, ⟨_,sub hv,h⟩, by simp⟩
    | succ u j ih =>
      let e := a.val.val + (u + Finsupp.single j 1).mapDomain Sum.inr
      have ele : e.degree ≤ d := by
        have := (status _ a.prop).1
        rw [show e.degree = a.val.val.degree + (u + Finsupp.single j 1).degree by
          simp [e,Finsupp.degree_mapDomain]]
        omega
      rw [map_add,Finsupp.degree_single] at hu ⊢
      obtain ⟨b,hb,he⟩ := ih (by omega)
      exact ⟨⟨e,ele⟩, step _ _ _ j hb
        (by rw [he,add_assoc]; simp [e,Finsupp.mapDomain_add]),rfl⟩
  choose f hf eqn using (fun (a : pivots V) (u : Mon R l) => lift a u.val u.le)
  have h (a) (u : Mon R l) : f a u ∈ pivots (S (m+l)) :=
    let ⟨v,hv,h⟩ := hf a u; ⟨v,mono (Nat.add_le_add_left u.le m) hv,h⟩
  refine Nat.card_le_card_of_injective (fun x => ⟨_,h x.1 x.2⟩) ?_
  rintro ⟨a,u⟩ ⟨b,v⟩ he
  have e := congrArg Mon.val (show f a u = f b v from congrArg Subtype.val he)
  rw [eqn,eqn] at e
  have uv : u = v := by
    ext j
    simpa [(status _ a.prop).2,(status _ b.prop).2,
      Finsupp.mapDomain_apply_of_injective Sum.inr_injective] using congrArg (fun g => g (Sum.inr j)) e
  subst v
  exact Prod.ext (Subtype.ext (Mon.ext (add_right_cancel e))) rfl

omit [CharZero K] in
lemma aff_inj {M : Matrix ι J K} [DecidableEq J]
    (b : ι → K) (N : Matrix J ι K) (h : N * M = 1) :
    Function.Injective (affMat d M b).mulVecLin := by
  intro x y hxy
  simpa [mulVec_mulVec,affMat_mul,h] using congrArg ((affMat d N (-(N *ᵥ b))).mulVecLin) hxy

omit [CharZero K] in
lemma aff_tail (M : Matrix ι J K) (v : Mon J d → K) (i : ι)
    (h : ∀ j, M i j = 0) (a : Mon ι d)
    (nz : (affMat d M 0 *ᵥ v) a ≠ 0) :
    a.val i = 0 := by
  by_contra ne
  refine nz (Finset.sum_eq_zero fun b _ => ?_)
  have van : affMat d M 0 a b = 0 := by
    rw [affMat_apply,monoEval_prod, Finset.prod_eq_zero (Finset.mem_univ i)]
    · rfl
    simp [affine,h,ne]
  exact mul_eq_zero_of_left van _

lemma count [LinearOrder (J ⊕ R)] [DecidableEq ι]
    (S : ℕ → Submodule K (Mon ι d → K)) (mono : Monotone S)
    (y z : ι → K) (step : ∀ n D v, v ∈ S n → nabla D y v ∈ S (n+1))
    (A : Matrix ι J K) (A' : Matrix ι R K)
    (C : Matrix (J ⊕ R) ι K)
    (inv : A.fromCols A' * C = 1) (inv' : C * A.fromCols A' = 1)
    (dir : ∀ j, A.fromCols A' *ᵥ Pi.single (.inr j) 1 ∈ LinearMap.range (omega y z))
    {l : ℕ} (hl : 2*l ≤ d) (m : ℕ) :
    Module.finrank K ↥(low J K d l ⊓ sectionJet (S m) z A) * Fintype.card (Mon R l) ≤
      Module.finrank K (S (m+l)) := by
  let : DecidableEq J := Classical.typeDecidableEq _
  let B := A.fromCols A'
  let E : Matrix (J ⊕ R) J K := Matrix.fromRows 1 0
  have inj := aff_inj (d:=d) (M:=E) 0 (Matrix.fromCols 1 0)
    (by simp [E, Matrix.fromCols_mul_fromRows])
  have be : B * E = A := by simp [B,E,Matrix.fromCols_mul_fromRows]
  let T n := sectionJet (S n) z B
  have wt : Module.finrank K (T (m+l)) ≤ Module.finrank K (S (m+l)) :=
    (Submodule.equivMapOfInjective _ (aff_inj z C inv') _).finrank_eq.le.trans
      (Submodule.finrank_mono (Submodule.map_comap_le _ _))
  rw [(Submodule.equivMapOfInjective _ inj _).finrank_eq]
  refine le_trans (shiftCount hl T (fun _ _ h => Submodule.comap_mono (mono h))
    (fun n a b j ha hb => advance C inv (step n) ha (.inr j) (dir j) hb)
    _ ?_ ?_) wt
  · rintro _ ⟨v,⟨_,hv⟩,rfl⟩
    change affMat d B z *ᵥ (affMat d E 0 *ᵥ v) ∈ S m
    rw [mulVec_mulVec,affMat_mul,be,mulVec_zero,zero_add]
    exact hv
  · rintro a ⟨_,⟨v,⟨hv,_⟩,rfl⟩,h⟩
    constructor
    · exact not_lt.mp (fun hlt => h.1 (aff_mem_low E hv a hlt))
    · exact fun j => aff_tail E v _ (by simp [E]) _ h.1

end ShiftCount
end OAI.NumberTheory.Transcendence.Schanuel.JetBound
