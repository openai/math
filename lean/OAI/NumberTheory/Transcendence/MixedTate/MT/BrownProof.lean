module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Brown
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Forms
import OAI.NumberTheory.Transcendence.MixedTate.Tangential.Assoc

/-! # Motivic MZV period injectivity and image -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT.Brown

open Groups RSys Matrix Curves Hoffman PathSpan

lemma leLocal : overZ ≤ localMT rats := by intro _ _ _ _ x; exact x.1

lemma paths [Ensemble] [ChangeLaw] [FreeLine] (i : Integrality) (n : ℕ) :
    overZ (path n) := by
  apply (i.criterion ?_).mpr
  · intro a b d
    obtain ⟨q, e⟩ := liMatrix_adjacent n a b d
    exact ⟨q, e.symm⟩
  · let K := rats
    have := isAlg K bot_le
    have hp (i) : liPole 1 i ∈ K := by
      cases i
      · exact K.zero_mem
      · exact K.inv_mem K.one_mem
    apply Forms.of_system (K := K) bot_le
    refine pred_pathMatrix_tangent Forms.closed ?_ hp ⟨K.zero_mem, K.one_mem⟩
      ⟨K.one_mem, K.neg_mem K.one_mem⟩ n
    intro α _ _ p x y hp hx hy dx dy ne n
    let c : Config K :=
      { α := α
        p := ⟨fun i => ⟨p i, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩
        src := ⟨x.1, hx.1⟩
        tgt := ⟨y.1, hy.1⟩
        src_ne i e := (mem_poleDomain ..).mp dx i (congrArg Subtype.val e)
        tgt_ne i e := (mem_poleDomain ..).mp dy i (congrArg Subtype.val e)
        ne e := ne (congrArg Subtype.val e) }
    exact systems_path (algebraMap K ℂ) Ensemble.path c n _ (pathMatrix_isPathMatrix dx dy n)

lemma package.{v} [Ensemble] [ChangeLaw] [FreeLine] (i : Integrality) (e : Evaluation.{v}) :
    ∃ d : Package, d.Universal.{v} := by
  obtain ⟨u, s, h⟩ := ((e rats bot_le).2 _ i.closed leLocal).1
  choose v eq using fun n => (TMatrix.mem_bet_iff_mulVec ..).mp (liMatrix_straight .one n)
  exact ⟨⟨paths i, fun n => i.closed.dual (paths i n), v, fun n a => congrFun (eq n) a, u, s⟩, h⟩

namespace Package

variable (d : Package)

lemma valueAt (n : ℕ) (i : Word Bool n) :
    (d.wordAt n i).val = Hoffman.associator i.val := by
  let u := d.u.atObj _ (d.functions n)
  have map : GeneralLinearGroup.map periods.val.toRingHom u = glDual (path n).P :=
    congrArg (fun x : overZ.ComparisonIso ℂ => x.atObj _ (d.functions n)) d.specializes
  have entry (j) : ((u⁻¹).val j i).val = (path n).P i j := by
    change (GeneralLinearGroup.map periods.val.toRingHom (u⁻¹)).val j i = _
    rw [map_inv, map, ← map_inv, glDual_val, inv_inv]
    rfl
  rw [wordAt, ← d.straight]
  change periods.val _ = ∑ _, _
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  change d.dch n j • ((u⁻¹).val j i).val = _
  rw [entry, Rat.smul_def, mul_comm]

lemma value (w) : (d.word w).val = associator w :=
  d.valueAt _ ⟨w, le_rfl⟩

lemma coeff (h : Realization) (s) (a : Admissible s) : (d.zeta s).val = mzv s := by
  simp only [zeta, Subalgebra.coe_mul, Subalgebra.coe_pow, Subalgebra.coe_neg, Subalgebra.coe_one,
    value, h _ associator_kz s a]
  rw [← mul_assoc, ← mul_pow, neg_mul_neg, one_mul, one_pow, one_mul]

lemma rat (h : Realization) : d.brown = mzvAlgebra rats := by
  unfold brown mzvAlgebra
  congr 1
  ext z
  constructor
  · rintro ⟨s, a, rfl⟩
    exact ⟨s, a, (d.coeff h s a).symm⟩
  · rintro ⟨s, a, rfl⟩
    exact ⟨s, a, d.coeff h s a⟩

lemma sub : d.brown ≤ periods :=
  Algebra.adjoin_le (by rintro _ ⟨s, _, rfl⟩; exact (d.zeta s).property)

lemma base {K : IntermediateField ℚ ℂ} (hk : K ≤ qbar) :
    Set.range (evalOver hk (mzvAlgebra K)) = (mzvAlgebra qbar : Set ℂ) := by
  let := inQbar hk
  have : IsScalarTower K qbar ℂ := .of_algebraMap_eq (fun _ => rfl)
  have mono : mzvAlgebra K ≤ (mzvAlgebra qbar).restrictScalars K :=
    Algebra.adjoin_le (by
      intro x h
      change x ∈ Algebra.adjoin qbar {z | ∃ s, Admissible s ∧ (mzv s : ℂ) = z}
      exact Algebra.subset_adjoin h)
  apply Set.Subset.antisymm
  · rintro _ ⟨x, rfl⟩
    change _ ∈ mzvAlgebra qbar
    induction x with
    | add _ _ a b => rw [map_add]; exact add_mem a b
    | tmul u v =>
      rw [evalOver, Algebra.TensorProduct.lift_tmul]
      exact mul_mem ((mzvAlgebra _).algebraMap_mem u) (mono v.property)
  · intro x hx
    change x ∈ Algebra.adjoin _ _ at hx
    induction hx using Algebra.adjoin_induction with
    | mem z hz =>
      refine ⟨TensorProduct.tmul _ 1 ⟨z, Algebra.subset_adjoin hz⟩, ?_⟩
      rw [evalOver, Algebra.TensorProduct.lift_tmul, map_one, one_mul]
      rfl
    | algebraMap z =>
      refine ⟨TensorProduct.tmul _ z 1, ?_⟩
      rw [evalOver, Algebra.TensorProduct.lift_tmul, map_one, mul_one]
      rfl
    | add _ _ _ _ a b => exact (evalOver hk _).range.add_mem a b
    | mul _ _ _ _ a b => exact (evalOver hk _).range.mul_mem a b

end Package

public theorem MZVEvaluation.assemblyStep.{v} [Ensemble] [ChangeLaw] [FreeLine]
    (i : Integrality) (e : Evaluation.{v}) (h : Realization) : MZVEvaluation.{v} :=
  ⟨package i e, fun d =>
   { stable := fun n j => Subtype.ext ((d.valueAt n j).trans (d.value j.val).symm)
     coefficient := d.coeff h
     words := fun w => by rw [d.rat h, d.value]; exact Hoffman.associator_mem rats w
     sub := d.sub
     rat := d.rat h
     injective := ((e rats bot_le).2 _ i.closed leLocal).2 _ d.sub
     surjects := by rw [d.rat h]; exact Package.base bot_le }⟩

end OAI.NumberTheory.Transcendence.MixedTate.MT.Brown
