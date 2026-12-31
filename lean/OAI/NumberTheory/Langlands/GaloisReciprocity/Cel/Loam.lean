module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Tight

/-!
# Rough cell probabilities with finite price
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Reading Score ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}


section
namespace Loam

open Analysis.Langlands MeasureTheory.Langlands

abbrev Root (L : Lab) := ↥(MonoidHom.ker L.q.toMonoidHom)

local instance : CompactSpace (Root L) :=
  isCompact_iff_compactSpace.mp (isClosed_eq L.q.continuous continuous_const).isCompact

def peg (k : Root L) : TimeGroup L.G := (1,k.val)

@[fun_prop] lemma continuous_peg : Continuous (peg (L := L)) :=
  continuous_const.prodMk (continuous_subtype_val.comp continuous_subtype_val)

def clay (L : Lab) : Measure (TimeGroup L.G) := (haarProb (Root L)).map peg

instance : IsProbabilityMeasure (clay L) :=
  (Measure.isProbabilityMeasure_map_iff continuous_peg.measurable.aemeasurable).mpr inferInstance

set_option backward.isDefEq.respectTransparency.types false in
lemma clay_range : clay L (range peg)ᶜ = 0 := by
  rw [clay,Measure.map_apply continuous_peg.measurable
    (isCompact_range continuous_peg).measurableSet.compl]
  simp

variable {g : TimeGroup L.G → ℝ}

lemma apply (hg : Measurable g) (x) :
    measConv (clay L) g x = ∫ k, g ((peg k)⁻¹ * x) ∂haarProb (Root L) := by
  rw [clay,measConv_apply,integral_map continuous_peg.measurable.aemeasurable]
  exact (hg.comp (measurable_inv.mul_const x)).aestronglyMeasurable

lemma fixed (hg : Measurable g) (k : Root L) (x) :
    measConv (clay L) g (peg k * x) = measConv (clay L) g x := by
  rw [apply hg,apply hg]
  conv => lhs; rw [← integral_mul_left_eq_self _ k]
  have e (l) : peg (k*l) = peg k * peg l := Prod.ext (one_mul _).symm rfl
  simp [e,mul_assoc]

variable {U : Set Beat} {V : Set L.H}

lemma stay (h : support g ⊆ harbor U V) :
    support (measConv (clay L) g) ⊆ harbor U V := by
  intro x hx
  obtain ⟨_,⟨k,rfl⟩,⟨t,y⟩,hy,rfl⟩ := support_measConv clay_range g hx
  obtain ⟨ht,a,ha,rfl : _ = y⟩ := h hy
  refine ⟨show 1*t ∈ U by rwa [one_mul], k.val*a, ?_,rfl⟩
  change L.q (k.val*a) ∈ V
  rw [map_mul,show L.q k.val = 1 from k.property,one_mul]
  exact ha

lemma reads (hg : Measurable g) (h : support g ⊆ harbor U V) :
    Reads L.label (measConv (clay L) g) := by
  intro t x y e
  rw [Lab.label_eq] at e
  induction x using Lab.byAdmission <;> induction y using Lab.byAdmission
  · rename_i a b
    have eq : L.q a = L.q b := by simpa using e
    let k : Root L := ⟨a*b⁻¹, show L.q (a*b⁻¹) = 1 by simp [eq]⟩
    have ek : peg k * (t,b.val) = (t,a.val) := Prod.ext (one_mul _)
      (inv_mul_cancel_right (a : L.G) b)
    rw [←ek,fixed hg]
  · rename_i hy; simp [Lab.raw_of_notMem hy] at e
  · rename_i hx _; simp [Lab.raw_of_notMem hx] at e
  · have z x (hx : x ∉ L.A) : measConv (clay L) g (t,x) = 0 := by
      by_contra ne
      obtain ⟨_,a,_,rfl : _ = x⟩ := stay h ne
      exact hx a.property
    rw [z,z] <;> assumption

lemma harbor_mem (hU : U ∈ 𝓝 1) (hV : V ∈ 𝓝 1) :
    harbor U V ∈ 𝓝 1 := by
  apply prod_mem_nhds hU
  exact L.A.isOpen.isOpenMap_subtype_val.image_mem_nhds (x := (1:L.A))
    ((L.q.continuous.tendsto 1) (by simpa))

lemma raw (s : Oxide L) (hU : U ∈ 𝓝 1) (hV : V ∈ 𝓝 1) :
    ∃ f, IsSignal f ∧ 0 ≤ f ∧ s.E f ≠ ∞ ∧ 0 < (∫ x, f x ∂kappa L.G) ∧
      support (mulConv (kappa L.G) f f) ⊆ harbor U V := by
  obtain ⟨P,hP,Q,hQ,h⟩ := mem_nhds_prod_iff.mp
    ((continuous_mul.tendsto ((1,1) : TimeGroup L.G × TimeGroup L.G))
      (by simpa using harbor_mem hU hV))
  obtain ⟨f,hc,-,hk,hs,h1,hf,-,hfin⟩ := s.laws.cutoff {1} (interior (P ∩ Q))
    isCompact_singleton isOpen_interior
    (singleton_subset_iff.mpr (mem_interior_iff_mem_nhds.mpr (inter_mem hP hQ)))
  have hi := IsSignal.of_continuous hc hk
  refine ⟨_, hi,hf,hfin,integral_pos_of_integrable_nonneg_nonzero hc hi.integrable hf
    (x := 1) ?_, ?_⟩
  · rw [nhdsSet_singleton] at h1
    rw [h1.self_of_nhds]
    exact one_ne_zero
  · have hm := (subset_tsupport f).trans (hs.trans interior_subset)
    intro x hx
    obtain ⟨a,ha,b,hb,rfl⟩ := support_mulConv _ _ _ hx
    exact h (a := (a,b)) ⟨(hm ha).1,(hm hb).2⟩

lemma rough (s : Oxide L) (hU : U ∈ 𝓝 1) (hV : V ∈ 𝓝 1) :
    ∃ F, Sunny F ∧ s.price F ≠ ∞ ∧ 0 < ink F ∧ support (⇑F) ⊆ harbor U V := by
  obtain ⟨f,hi,hf,hfin,hpos,h⟩ := raw s hU hV
  have hout : ∃ K, IsCompact K ∧ clay L Kᶜ = 0 :=
    ⟨_,isCompact_range continuous_peg,clay_range⟩
  have hi' := hi.mulConv (μ := kappa L.G) hi
  have hj := hi'.measConv hout
  have r := reads hi'.measurable h
  have k := sunny_rich hj r (measConv_nonneg _ (mulConv_nonneg _ hf hf))
  refine ⟨_, k, ?_, ?_, ?_⟩
  · have e := s.laws.measure_conv hi hf hfin hi hf hfin _ inferInstance hout
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (by simp) hfin) hfin) e
  · rw [k.ink_eq]
    change 0 < ∫ x, measConv _ _ x ∂kappa L.G
    rw [integral_measConv hi', integral_mulConv hi hi]
    simpa using mul_pos hpos hpos
  · exact fun x hx => stay h (fun e => hx (Complex.ofReal_eq_zero.mpr e))

end Loam
end

public lemma Oxide.rough (s : Oxide L) : FindsDew (fun F => s.price F ≠ ∞) := by
  intro U hU V hV δ hδ
  have hi : toAdd ⁻¹' (Icc (-1 : ℝ) 1) ∈ 𝓝 1 :=
    show Icc (-1:ℝ) 1 ∈ 𝓝 0 from Icc_mem_nhds (by norm_num : (-1:ℝ)<0) (by norm_num)
  obtain ⟨G,hg,hfin,hpos,h⟩ := Loam.rough s (inter_mem hU hi) hV
  let c := (ink G)⁻¹
  have hc : 0 ≤ c := (inv_pos.mpr hpos).le
  have hs : support ⇑(c • G) ⊆ support ⇑G := by
    intro x hx e
    exact hx (by simp [e])
  refine ⟨_,?_,⟨hg.smul hc,?_⟩,fun _ hx => ⟨(h (hs hx)).1.2,mem_univ _⟩,?_⟩
  · beta_reduce
    rw [s.price_smul hg hc]
    exact ENNReal.mul_ne_top (by finiteness) hfin
  · rw [(hg.smul hc).ink_eq,map_smul]
    simp only [Pi.smul_apply,integral_const_mul,←hg.ink_eq,smul_eq_mul]
    exact inv_mul_cancel₀ hpos.ne'
  · intro x hx
    have e : (c • G) x = 0 := by
      by_contra hn
      have he := h (hs hn)
      exact hx ⟨he.1.1,he.2⟩
    rw [e,norm_zero]
    exact hδ.le

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
