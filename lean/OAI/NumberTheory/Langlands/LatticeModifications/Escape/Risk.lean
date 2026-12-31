module

public import OAI.NumberTheory.Langlands.MGL.Concrete
import OAI.NumberTheory.Langlands.MahlerProof
import OAI.NumberTheory.Langlands.AdelicRational

/-!
# Avoidance by short-row warnings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Escape.Risk

open MGL Matrix Set Module
open scoped Pointwise

variable {F : Type} [Field F] {n : ℕ}

private lemma column {s : Set (Fin n → F)}
    (h : ∀ A : MGL n F, ¬ ∀ i, A.val i ∈ s) :
    ∃ ℓ : Fin n → F, ℓ ≠ 0 ∧ ∀ x ∈ s, x ⬝ᵥ ℓ = 0 := by
  let B := Pi.basisFun F (Fin n)
  have hs : Submodule.span F s < ⊤ := by
    apply lt_of_le_not_ge le_top
    intro hs
    let b := Basis.ofSpan hs
    let a := b.reindex (b.indexEquiv B)
    let A := Matrix.of (⇑a)
    have ha : IsUnit A := linearIndependent_rows_iff_isUnit.mp a.linearIndependent
    have sub : range (⇑a) ⊆ s := by
      rw [Basis.range_reindex]
      exact Basis.ofSpan_subset hs
    exact h ha.unit (fun i => sub ⟨i,rfl⟩)
  obtain ⟨f,hf,h0⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top hs inferInstance
  refine ⟨fun i => f (B i), fun eq => hf (B.ext fun i => congrFun eq i), ?_⟩
  intro x hx
  have : f x ∈ Submodule.map f (Submodule.span F s) :=
    ⟨x,Submodule.subset_span hx,rfl⟩
  rw [h0,Submodule.mem_bot,← B.sum_repr x,map_sum] at this
  simpa only [dotProduct,map_smul,smul_eq_mul,B,Pi.basisFun_repr] using this

variable [NumberField F]

local notation "G" => MGL n (Adele F)

private def row (g : G) (x : Fin n → F) : Fin n → Adele F :=
  (algebraMap F (Adele F) ∘ x) ᵥ* g.val

private lemma row_mul (g g' : G) (x) : row (g*g') x = row g x ᵥ* g'.val :=
  (vecMul_vecMul ..).symm

private lemma reg (g : G) {x : Fin n → F} (hx : x ≠ 0) :
    RegularRow (row g x) := (regularRow_rat hx).vecMul g

private lemma light {g : G} {b : ℝ} (hb : b^n < detNorm g) (v : Place F) :
    ∃ ℓ : Fin n → v.Comp, ℓ ≠ 0 ∧ ∀ x : Fin n → F, x ≠ 0 →
      rowVolume (row g x) ≤ b → rowEval v (row g x) ⬝ᵥ ℓ = 0 := by
  let s := {x : Fin n → F | x ≠ 0 ∧ rowVolume (row g x) ≤ b}
  have h (A : MGL n F) (hA : ∀ i, A.val i ∈ s) : False := by
    apply hb.not_ge
    have h := detNorm_le_prod_rowVolume (rat A * g)
    rw [map_mul,detNorm_rat,one_mul] at h
    refine h.trans ((Finset.prod_le_prod₀
      (fun i _ => (regularRow_matrix (rat A*g) i).pos.le)
      (fun i _ => show _ ≤ b from (hA i).2)).trans ?_)
    simp
  obtain ⟨t,ht,h⟩ := column h
  let f := algebraMap F v.Comp
  let ℓ := ((eval v g)⁻¹).val *ᵥ (f ∘ t)
  have e : (eval v g).val *ᵥ ℓ = f ∘ t := by simp [ℓ]
  refine ⟨ℓ, fun hℓ => ht (funext fun i => f.injective ?_), ?_⟩
  · rw [hℓ,mulVec_zero] at e
    simpa using congrFun e.symm i
  · intro x hx hb
    rw [row,rowEval_vecMul,← dotProduct_mulVec,e]
    have : rowEval v (algebraMap F (Adele F) ∘ x) = f ∘ x :=
      funext fun i => Adele.algebraMap_apply ..
    rw [this,← RingHom.map_dotProduct,h x ⟨hx,hb⟩,map_zero]

private def Solid (δ : ℝ) (g : G) : Prop :=
  ∀ x : Fin n → F, x ≠ 0 → δ ≤ rowVolume (row g x)

private lemma reflect (x : Fin n → F) (hx : x ≠ 0) (g t : G) :
    rowVolume (row g x) ≤ rowVolume (row (g*t) x) * height t := by
  have h := (reg (g*t) hx).mul_le t⁻¹
  rwa [height_inv, ← row_mul, mul_inv_cancel_right] at h

private lemma initial {g : G} {δ : ℝ} (h : δ * height g ≤ 1) : Solid δ g := by
  intro x hx
  apply le_of_mul_le_mul_right _ (zero_lt_one.trans_le (one_le_height g))
  refine h.trans ?_
  have a := reflect x hx 1 g
  rw [one_mul,row,Units.val_one,vecMul_one] at a
  exact (one_le_rowVolume_rat hx).trans a

variable {p : Nat.Primes}

abbrev Wire (n) (F : Type) [Field F] [NumberField F] (p) :=
  (v : AbovePrime F p) → Fin n → v.1.Comp

def Safe (ℓ : Wire n F p) (k : AtPrime n F p) : Prop :=
  ∀ v (y : Fin n → (v : AbovePrime F p).1.Comp), y ⬝ᵥ ℓ v = 0 →
    ‖y‖ ≤ ‖y ᵥ* (k v).val‖

private lemma Solid.move {δ b : ℝ} {g : G} (hg : Solid δ g) (hb : b^n < detNorm g) :
    ∃ ℓ : Wire n F p, (∀ v, ℓ v ≠ 0) ∧
      ∀ k : AtPrime n F p, Safe ℓ k → δ * height (insertPrime k) ≤ b →
        Solid δ (g * insertPrime k) := by
  choose ℓ hℓ annih using fun v : AbovePrime F p => light hb v.1.toPlace
  refine ⟨ℓ,hℓ,fun k h hk x hx => ?_⟩
  by_contra! bad
  have small : rowVolume (row g x) ≤ b := (reflect x hx g (insertPrime k)).trans
    ((mul_le_mul_of_nonneg_right bad.le (zero_le_one.trans (one_le_height _))).trans hk)
  apply bad.not_ge
  refine (hg x hx).trans ((reg _ hx).placeProd.le (reg _ hx).placeProd ?_)
  intro v
  rw [row_mul,rowEval_vecMul,eval_insertPrime]
  cases v with
  | infinite => simp [factorsPrime]
  | finite v =>
    rw [factorsPrime]
    split
    · rename_i hv
      rw [rowSize_eq_norm,rowSize_eq_norm]
      exact h ⟨v,hv⟩ _ (annih _ _ hx small)
    · simp

variable [NeZero n]

omit [NeZero n] in
private lemma liftCompact {D : Set (AutoSpace n F)} (hD : IsCompact D) :
    ∃ K : Set G, IsCompact K ∧ D ⊆ toAuto '' K := by
  choose g hg using toAuto_surjective (n := n) (F := F)
  choose U hU hu using fun d => exists_compact_mem_nhds (g d)
  obtain ⟨s,-,cover⟩ := hD.elim_nhds_subcover (fun d => toAuto '' U d)
    (fun d _ => by simpa only [hg] using isOpenQuotientMap_toAuto.isOpenMap.image_mem_nhds (hu d))
  refine ⟨_, s.finite_toSet.isCompact_biUnion (fun i _ => hU i), cover.trans ?_⟩
  simp only [image_iUnion]
  exact Subset.rfl

private lemma threshold (R : ℝ) :
    ∃ b > (0 : ℝ), ∀ g : G, |(logDet g).toAdd| ≤ R → b^n < detNorm g := by
  refine ⟨Real.exp ((-R-1)/n),Real.exp_pos _,fun g hg => ?_⟩
  rw [logDet_apply] at hg
  rw [← Real.exp_nat_mul, mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (NeZero.ne n)),
    ← Real.lt_log_iff_exp_lt (detNorm_pos g)]
  exact (sub_lt_self _ zero_lt_one).trans_le (abs_le.mp hg).1

theorem avoid {D : Set (AutoSpace n F)} (hD : IsCompact D)
    {S : Set (AtPrime n F p)} (hS : IsCompact S)
    {T : Type} [Finite T] (c : T → Multiplicative ℝ) (home : T) (hc : c home = 1) :
    ∃ (A : T → Set (AutoSpace n F)) (K : Set (AutoSpace n F)),
      D ⊆ A home ∧ IsCompact K ∧ (∀ i, A i ⊆ K) ∧
      ∀ i d, d ∈ A i → ∃ ℓ : Wire n F p, (∀ v, ℓ v ≠ 0) ∧
        ∀ j k, k ∈ S → logDet (insertPrime k) = (c i)⁻¹ * c j →
          Safe ℓ k → (insertPrime k)⁻¹ • d ∈ A j := by
  obtain ⟨X,hX,hD⟩ := liftCompact hD
  let L := logDet '' X
  have hL : IsCompact L := hX.image continuous_logDet
  obtain ⟨R,hR⟩ := (hL.mul (finite_range c).isCompact).bddAbove_image
    (f := fun x => |Multiplicative.toAdd x|)
    (by exact (by fun_prop : Continuous _).continuousOn)
  obtain ⟨b,bpos,hb⟩ := threshold (n:=n) (F:=F) R
  have hY := hX.union (hS.image continuous_insertPrime)
  obtain ⟨H,hH⟩ := hY.bddAbove_image continuous_height.continuousOn
  let δ := min 1 b / max 1 H
  have δpos : 0 < δ := by positivity
  have bd (g : G) (hg : g ∈ X ∪ insertPrime '' S) :
      δ * height g ≤ min 1 b := by
    rw [← div_mul_cancel₀ (min 1 b) (show max 1 H ≠ 0 by positivity)]
    exact mul_le_mul_of_nonneg_left ((hH ⟨g,hg,rfl⟩).trans (le_max_right ..)) δpos.le
  obtain ⟨K,hK,mahler⟩ := compact_rows (n:=n) (F:=F) R δpos
  let good (i : T) := {g : G | Solid δ g ∧ ∃ l ∈ L, logDet g = l * c i}
  have leR {i g} (h : g ∈ good i) : |(logDet g).toAdd| ≤ R := by
    obtain ⟨l,hl,e⟩ := h.2
    rw [e]
    exact hR ⟨_, mul_mem_mul hl (mem_range_self i),rfl⟩
  refine ⟨fun i => toAuto '' good i,_,?_,hK.image continuous_toAuto,?_,?_⟩
  · apply hD.trans (image_mono ?_)
    intro g hg
    exact ⟨initial ((bd g (.inl hg)).trans (min_le_left ..)),
      logDet g,mem_image_of_mem _ hg,by rw [hc,mul_one]⟩
  · rintro i _ ⟨g,hg,rfl⟩
    obtain ⟨γ,hγ⟩ := mahler g (leR hg) hg.1
    exact ⟨_,hγ,toAuto_rat_mul ..⟩
  · rintro i _ ⟨g,hg,rfl⟩
    obtain ⟨ℓ,hℓ,step⟩ := Solid.move (p:=p) hg.1 (hb g (leR hg))
    refine ⟨ℓ,hℓ,fun j k hk e safe => ⟨_,?_,toAuto_mul g (insertPrime k)⟩⟩
    obtain ⟨l,hl,el⟩ := hg.2
    refine ⟨step k safe ((bd _ (.inr ⟨k,hk,rfl⟩)).trans (min_le_right ..)),l,hl,?_⟩
    rw [map_mul,e,el,mul_assoc,mul_inv_cancel_left]
