module

public import OAI.NumberTheory.RankCircuits.Assembly.Shell

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open Filter Real
open scoped Topology


open MeasureTheory Window

def stretch (d : ℝ) (n : ℤ) : Set ℝ := Set.Ioc (n*d) (n*d+d)

lemma stretch_unique {d : ℝ} (hd : 0 < d) (x : ℝ) : ∃! n, x ∈ stretch d n := by
  have e (n : ℤ) :
      x - n • d ∈ Set.Ioc 0 (0+d) ↔ x ∈ stretch d n := by
    simp only [stretch,Set.mem_Ioc,zsmul_eq_mul]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  simp_rw [← e]
  exact existsUnique_sub_zsmul_mem_Ioc hd x 0

lemma disjoint_stretch {d : ℝ} (hd : 0 < d) : Pairwise (Function.onFun Disjoint (stretch d)) :=
  fun _ _ h => Set.disjoint_left.mpr fun {x} hi hj => h ((stretch_unique hd x).unique hi hj)

namespace Shell

variable {d θ : ℝ} (S : Shell d θ)

def piece (n : ℤ) := S.μ.map (railShift (n*d) (n*θ))

private lemma marg (n : ℤ) :
    MeasurePreserving (fun z => (z.1,z.2.1)) (S.piece n)
      ((volume.restrict (stretch d n)).prod gauss) := by
  constructor
  · fun_prop
  have p := (measurePreserving_add_right volume (n*d)).restrict_preimage
    (s:=stretch d n) measurableSet_Ioc
  rw [show (· + n*d) ⁻¹' stretch d n = Set.Ioc 0 d by
    ext x; simp only [stretch,Set.mem_preimage,Set.mem_Ioc]
    constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith] at p
  rw [piece,Measure.map_map (by fun_prop) (by fun_prop)]
  exact ((p.prod (MeasurePreserving.id gauss)).comp (S.law n)).map_eq

def rail (hd : 0 < d) : Rail d θ where
  μ := Measure.sum S.piece
  marginal := by
    refine ⟨by fun_prop, ?_⟩
    rw [Measure.map_sum (by fun_prop)]
    simp_rw [(S.marg _).map_eq]
    have u : ⋃ n, stretch d n = Set.univ :=
      Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr (stretch_unique hd x).exists)
    rw [← Measure.prod_sum_left,← Measure.restrict_iUnion (disjoint_stretch hd) (fun _ => measurableSet_Ioc),
      u,Measure.restrict_univ]
  invariant := by
    refine ⟨by fun_prop, ?_⟩
    have e (n) : (S.piece n).map (railShift d θ) = S.piece (n+1) := by
      unfold piece
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      congr 1
      ext z <;> simp [railShift,add_mul,rot_rot,add_comm,add_left_comm]
    rw [Measure.map_sum (by fun_prop)]
    simp_rw [e]
    ext t ht
    rw [Measure.sum_apply _ ht, Measure.sum_apply _ ht]
    exact (Equiv.addRight (1:ℤ)).tsum_eq (fun i => S.piece i t)

lemma piece_strip (hd : 0 < d) (n : ℤ) {I : Set ℝ} (hi : MeasurableSet I)
    (h : I ⊆ stretch d n) :
    (S.piece n).restrict (Prod.fst ⁻¹' I) = (S.rail hd).strip I := by
  have : IsFiniteMeasure (S.piece n) := by unfold piece; infer_instance
  refine Measure.eq_of_le_of_measure_univ_eq
    (Measure.restrict_mono_measure (Measure.le_sum _ _) _) ?_
  have hf : MeasurePreserving Prod.fst (S.piece n) (volume.restrict (stretch d n)) :=
    let q := measurePreserving_fst.comp (S.marg n)
    q
  rw [Rail.strip_univ _ hi,Measure.restrict_apply_univ,
    hf.measure_preimage hi.nullMeasurableSet, Measure.restrict_apply hi,
    Set.inter_eq_left.mpr h]

end Shell

namespace Dust

variable {I : Type*} {d θ : ℝ} (B : Dust I d θ)

theorem rail_dominates (hd : 0 < d)
    {S : Shell d θ} (hS : B.Blended S)
    (n : ℤ) (a b : ℝ)
    (hsub : Set.Ioc a b ⊆ stretch d n)
    (f : RailPoint → ℝ) (hf : Continuous f)
    {C : ℝ} (hc : ∀ z, z.1 ∈ Set.Ioo a b → |f z| ≤ C)
    (A : I → ℝ) {K : ℝ} (hA : ∀ i, 0 ≤ A i ∧ A i ≤ K)
    (h : ∀ i, B.pos i + n*d ∈ Set.Ioo a b →
      B.sample (f ∘ railShift (n*d) (n*θ)) i ≤ A i) :
    ∫ z, f z ∂(S.rail hd).strip (Set.Ioc a b) ≤ B.avg.eval A := by
  have e : (S.rail hd).strip (Set.Ioc a b) = (S.rail hd).strip (Set.Ioo a b) := by
    apply Measure.restrict_congr_set
    exact (S.rail hd).fst.quasiMeasurePreserving.ae_eq_comp Ioo_ae_eq_Ioc.symm
  let T := railShift (n*d) (n*θ)
  have hp : MeasurePreserving T S.μ (S.piece n) := ⟨by unfold T; fun_prop,rfl⟩
  have hm := hp.restrict_preimage (measurable_fst (measurableSet_Ioo (a:=a) (b:=b)))
  have v (x : ℝ) :
      x + n*d ∈ Set.Ioo a b ↔ x ∈ Set.Ioo (a-n*d) (b-n*d) := by
    simp only [Set.mem_Ioo,sub_lt_iff_lt_add,lt_sub_iff_add_lt]
  rw [show T ⁻¹' (Prod.fst ⁻¹' Set.Ioo a b) =
    (Prod.fst ⁻¹' Set.Ioo (a-n*d) (b-n*d)) by ext; exact v _,
    S.piece_strip hd n measurableSet_Ioo (Set.Ioo_subset_Ioc_self.trans hsub)] at hm
  rw [e, ← int_map hm f hf.aestronglyMeasurable]
  refine B.dominates hS _ _ _ (hf.comp (continuous_railShift _ _))
    (fun z hz => hc _ ((v _).mpr hz)) A hA (fun i hi => h i ((v _).mpr hi))
