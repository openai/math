module

public import OAI.NumberTheory.Langlands.OC.Divisor.DivisorSingle
import OAI.NumberTheory.Langlands.WeightSum

/-!
# Pullback of divisors

Along finite extensions, a degree-preserving lattice-ordered group embedding.
-/

public section

noncomputable section

open Filter
open scoped Topology

namespace OAI.NumberTheory.Langlands.OC

namespace Divisor

variable {s : Scale} {F : LField} {m n : Divisor s F} {d e : Raw s F}


variable {E L : LField} (f : F →+* E)

/-! ### On representatives -/

lemma Raster.map {N : ℕ} {a : Point F} (ha : Raster N a) :
    Raster (F := E) N (fun w ↦ a (w.restrict f)) := by
  refine ⟨ha.finite.preimage' (f := fun w : Place E ↦ w.restrict f)
    (fun v _ ↦ v.finite_fiber _), fun w ↦ ?_⟩
  obtain ⟨x,hx⟩ := ha.values (w.restrict f)
  exact ⟨f x, (w.toPlace.abv_restrict f x).symm.trans hx⟩

lemma total_map {a : Point F} (ha : (Function.support a).Finite) :
    total (F := E) (fun w ↦ a (w.restrict f)) = total a := by
  classical
  let S := ha.toFinset
  have hz (v) (hv : v ∉ S) : a v = 0 := by simpa [S] using hv
  rw [total,total,tsum_eq_sum (s := S.biUnion (fun v ↦ v.over f)),
      Finset.sum_biUnion, tsum_eq_sum (s := S)]
  · refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [← v.sum_weight_over f, Finset.sum_mul]
    exact Finset.sum_congr rfl fun w hw ↦ by rw [(w.mem_over _ _).mp hw]
  · intro v hv
    rw [hz v hv,mul_zero]
  · intro v _ u _ hne
    exact Finset.disjoint_left.mpr fun w hv hu ↦
      hne (((w.mem_over _ _).mp hv).symm.trans ((w.mem_over _ _).mp hu))
  · intro w hw
    rw [hz,mul_zero]
    exact fun h ↦ hw (Finset.mem_biUnion.mpr ⟨_,h,(w.mem_over _ _).mpr rfl⟩)

abbrev rawMap (d : Raw s F) : Raw s E := fun i w ↦ d i (w.restrict f)

lemma Valid.map (hd : Valid d) : Valid (rawMap f d) := by
  obtain ⟨hr,C,hC⟩ := hd
  refine ⟨hr.mono (fun i h ↦ h.map _), C, ?_⟩
  filter_upwards [hr,hC] with i h h'
  exact (total_map f h.abs.finite).trans_le h'

private lemma degree {m' : Divisor s E} (h : Rep m d) (h' : Rep m' (rawMap f d)) :
    m'.deg = m.deg :=
  tendsto_nhds_unique h'.deg (h.deg.congr' <| h.valid.raster.mono fun _ hr ↦
    (total_map f hr.finite).symm)

lemma Rep.map (hm : Rep m d) : Rep (m.map f) (rawMap f d) := by
  have h1 := (hm.valid.map f).isRep
  have h2 : Rep (m.map f) (rawMap f m.rep) := (m.isRep.valid.map f).isRep
  have he := degree f (hm.sub m.isRep).abs (h1.sub h2).abs
  rw [sub_self,abs_zero,deg_zero,deg_abs_eq_zero,sub_eq_zero] at he
  exact he ▸ h1

/-! ### Algebra -/

@[simp] lemma deg_map (m : Divisor s F) : (m.map f).deg = m.deg :=
  degree f m.isRep (m.isRep.map f)

@[simp] lemma coeff_map (m : Divisor s F) (w : Place E) :
    (m.map f).coeff w = m.coeff (w.restrict f) :=
  tendsto_nhds_unique ((m.isRep.map f).coeff w) (m.isRep.coeff _)

@[simp] lemma map_zero' : (0 : Divisor s F).map f = 0 :=
  (Rep.zero.map f).unique .zero

@[simp] lemma map_neg' (m : Divisor s F) : (-m).map f = -(m.map f) :=
  (m.isRep.neg.map f).unique (m.isRep.map f).neg

@[simp] lemma map_add' (m n : Divisor s F) :
    (m + n).map f = m.map f + n.map f :=
  ((m.isRep.add n.isRep).map f).unique ((m.isRep.map f).add (n.isRep.map f))

@[simp] lemma map_sub' (m n : Divisor s F) :
    (m - n).map f = m.map f - n.map f :=
  ((m.isRep.sub n.isRep).map f).unique ((m.isRep.map f).sub (n.isRep.map f))

@[simp] lemma map_sup' (m n : Divisor s F) :
    (m ⊔ n).map f = m.map f ⊔ n.map f :=
  ((m.isRep.sup n.isRep).map f).unique ((m.isRep.map f).sup (n.isRep.map f))

@[simp] lemma map_inf' (m n : Divisor s F) :
    (m ⊓ n).map f = m.map f ⊓ n.map f :=
  ((m.isRep.inf n.isRep).map f).unique ((m.isRep.map f).inf (n.isRep.map f))

@[expose] def mapHom : Divisor s F →+ Divisor s E where
  toFun m := m.map f
  map_zero' := map_zero' _
  map_add' := map_add' _

@[simp] lemma map_sum' {ι : Type*} (S : Finset ι) (a : ι → Divisor s F) :
    (∑ i ∈ S, a i).map f = ∑ i ∈ S, (a i).map f :=
  map_sum (mapHom f) a S

@[simp] lemma map_inj : m.map f = n.map f ↔ m = n := by
  constructor
  · intro h
    rw [← sub_eq_zero, ← deg_abs_eq_zero, ← deg_map f]
    simp [abs, h]
  · rintro rfl
    rfl

@[simp] lemma map_le_map : m.map f ≤ n.map f ↔ m ≤ n := by
  rw [← inf_eq_left,← map_inf', map_inj, inf_eq_left]

@[simp] lemma map_nonneg : 0 ≤ m.map f ↔ 0 ≤ m := by rw [← map_zero' f, map_le_map]

lemma map_single (s : Scale) (v : Place F) (a : ℝ) :
    (single s v a).map f = ∑ w ∈ v.over f, single s w a := by
  apply ((rep_single s v a).map f).eq_sum_single (v.over f) (fun _ ↦ a)
  · intro w hw
    rw [coeff_map,(w.mem_over _ _).mp hw, coeff_single]
  · exact .of_forall fun i w h ↦ singleRaw_there v s a i _ ((w.mem_over _ _).not.mp h)

/-! ### Functoriality -/

@[simp] lemma map_id (m : Divisor s F) :
    m.map (E := F) (RingHom.id F) = m :=
  (m.isRep.map _).unique (m.isRep.congr <| .of_forall fun i ↦ funext fun v ↦ by
    simp [rawMap,Place.restrict_id])

lemma map_map (m : Divisor s F) (g : E →+* L) :
    (m.map f).map g = m.map (g.comp f) :=
  ((m.isRep.map f).map g).unique ((m.isRep.map (g.comp f)).congr <|
    .of_forall fun i ↦ funext fun v ↦ by simp [rawMap,Place.restrict_comp])

@[simp] lemma pull_self (m : Divisor s F) (h : F ≤ F) : m.pull h = m := by
  rw [pull,LField.incl_refl,map_id]

@[simp] lemma pull_pull (m : Divisor s F) (h : F ≤ E) (h' : E ≤ L) :
    (m.pull h).pull h' = m.pull (h.trans h') := by
  rw [pull,pull,pull,map_map,LField.incl_comp_incl]

end Divisor

end OAI.NumberTheory.Langlands.OC
