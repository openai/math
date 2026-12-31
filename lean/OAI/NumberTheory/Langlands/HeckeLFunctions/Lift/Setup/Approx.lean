module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Packets
public import Mathlib.Algebra.Order.Algebra
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Topology.MetricSpace.Bounded

/-!
# Approximating presentations by one packet

For any finite real linear combination of generators we can approximate its
coefficients by rationals (depending on index). We pay small profile losses
to absorb that change; the valuation symbol can be kept the same by demanding
rapid approximation relative to the bills. Finally, we can ask that the change
in tensor entries tends to zero for any one seminorm. This will allow us to
work with genuinely rational entries in the detector inequality.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup

open Analysis.Langlands

open CategoryTheory FundamentalCurve Sites Forms Filter
open scoped Topology

variable {k : Type} [Field k] [Points k] {D : Display k} {P : Type}
variable {U : Setup D P} {X : D.Test} {s t : U.ord.S} {p q e d : P}
variable [AddCommGroup P] [Module ℝ P] [Lattice P] [U.Good]

namespace Row

variable {x x' : U.SquarePt X} {y y' : Trop k (U.dec X).Mer}

lemma zero : U.Row X s 0 0 0 0 :=
  row_iff.mpr ⟨0,0,.zero,.zero,by simp⟩

lemma res (h : U.Row X s p e x y) (a : s ≤ t) :
    U.Row X t p e x y := by
  obtain ⟨_,b,ha,hb,rfl⟩ := row_iff.mp h
  refine row_iff.mpr ⟨_,Trop.map (U.ord.res a X).hom b,ha,hb.res a,?_⟩
  rw [← trop_comp, res_toMer]

lemma add (h : U.Row X s p e x y) (h' : U.Row X s q d x' y') :
    U.Row X s (p+q) (e+d) (x+x') (y+y') := by
  obtain ⟨_,b,ha,hb,rfl⟩ := row_iff.mp h
  obtain ⟨_,b',ha',hb',rfl⟩ := row_iff.mp h'
  refine row_iff.mpr ⟨_,b+b',ha.add ha',hb.add hb',?_⟩
  rw [map_add,map_add,sub_add_sub_comm]

lemma smul (h : U.Row X s p e x y) (c : ℚ) :
    U.Row X s ((c:ℝ) • p) (|(c:ℝ)| • e) (c • x) (c • y) := by
  obtain ⟨_,b,ha,hb,rfl⟩ := row_iff.mp h
  refine row_iff.mpr ⟨_,c • b,ha.smul c,hb.smul c,?_⟩
  rw [map_smul,map_smul,smul_sub]

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma weaken (h : U.Row X s p e x y) (hq : U.ord.Fits s q)
    (hd : U.ord.Fits s d) (h' : |p-q| + e ≤ d) : U.Row X s q d x y := by
  obtain ⟨_,_,ha,hb,rfl⟩ := row_iff.mp h
  exact row_iff.mpr ⟨_,_,ha,hb.weaken hq hd h',rfl⟩

end Row

namespace Packet

variable {x x' : ℕ → U.SquarePt X} {y y' : (U.dec X).DSeq}

lemma zero : U.Packet X s 0 0 0 where
  fit := .zero
  ok := .zero
  rows := by
    obtain ⟨_,_,hp,ht⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
    refine ⟨0,le_rfl,.zero,_,hp,ht,fun i => ?_⟩
    rw [smul_zero]
    exact Row.zero

lemma res (h : U.Packet X s p x y) (a : s ≤ t) : U.Packet X t p x y where
  fit := h.fit.mono a
  ok := h.ok
  rows :=
    let ⟨_,hr,hf,_,hp,ht,h⟩ := h.rows
    ⟨_,hr,hf.mono a,_,hp,ht,fun i => (h i).res a⟩

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]

lemma add (h : U.Packet X s p x y) (h' : U.Packet X s q x' y') :
    U.Packet X s (p+q) (x+x') (y+y') where
  fit := h.fit.add h'.fit
  ok := h.ok.add h'.ok
  rows := by
    obtain ⟨_,hr,hf,ε,hp,ht,hx⟩ := h.rows
    obtain ⟨_,hr',hf',ε',_,ht',hx'⟩ := h'.rows
    refine ⟨_,add_nonneg hr hr', hf.add hf',fun i => ε i ⊔ ε' i,
      fun i => (hp i).trans_le le_sup_left, by simpa using ht.sup_nhds ht',fun i => ?_⟩
    refine ((hx i).add (hx' i)).weaken (h.fit.add h'.fit) ((hf.add hf').smul _) ?_
    rw [sub_self,abs_zero,zero_add,smul_add]
    gcongr
    · exact le_sup_left
    · exact le_sup_right

omit [IsOrderedAddMonoid P] in
lemma abs_smul_le (a : ℝ) (v : P) : |a • v| ≤ |a| • |v| := by
  have h : |(|a|) • v| ≤ |a| • |v| := abs_le'.mpr ⟨
    smul_le_smul_of_nonneg_left (le_abs_self v) (abs_nonneg _),
    by rw [← smul_neg]; exact smul_le_smul_of_nonneg_left (neg_le_abs v) (abs_nonneg _)⟩
  rcases le_total 0 a with ha|ha
  · simpa [abs_of_nonneg ha] using h
  · simpa [abs_of_nonpos ha] using h

lemma scale (h : U.Packet X s p x y) {c : ℝ} {r : ℕ → ℚ}
    (hc : Tendsto (fun i => (r i : ℝ)) atTop (𝓝 c)) :
    U.Packet X s (c • p) (fun i => r i • x i) (fun i => r i • y i) where
  fit := h.fit.smul c
  ok := h.ok.scale r
  rows := by
    obtain ⟨e,he,hf,ε,hp,ht,hx⟩ := h.rows
    refine ⟨_,add_nonneg (abs_nonneg p) he,h.fit.abs.add hf,
      fun i => |(r i:ℝ) - c| + (1 + |(r i:ℝ)|) * ε i,
      fun i => by have := hp i; positivity,?_,fun i => ?_⟩
    · simpa using ((hc.sub_const c).abs.add ((hc.abs.const_add 1).mul ht))
    · refine ((hx i).smul (r i)).weaken (h.fit.smul _) ((h.fit.abs.add hf).smul _) ?_
      have := hp i
      rw [← sub_smul, smul_smul, smul_add]
      refine (add_le_add_left (abs_smul_le ..) _).trans ?_
      gcongr
      · exact le_add_of_nonneg_right (by positivity)
      · dsimp only
        rw [add_mul, ← add_assoc]
        exact le_add_of_nonneg_left (by positivity)

end Packet

variable [IsOrderedAddMonoid P] [IsOrderedModule ℝ P] [HaveOmega k]

theorem packet_approx {t : VAt U.ts X} {d}
    (h : U.ext.Presented t p d) (ν : Seminorm ℝ (Square ℝ (U.dec X).O)) :
    ∃ s x y, U.Packet X s p x y ∧ (U.dec X).dsym y = d ∧
      ∃ v, (U.dec X).tsq v = t ∧
        Tendsto (fun i => ν ((U.dec X).stillQ (x i) - v i)) atTop (𝓝 0) := by
  refine presented_induction h ?_ ?_ ?_ ?_
  · intro _ _ x _ h
    exact ⟨_,_,_,h,rfl,fun i => (U.dec X).stillQ (x i),rfl,by simp⟩
  · exact ⟨⊥,_,_,.zero, Deco.dsym_zero _, 0,map_zero _,by simp⟩
  · intro _ _ _ _ _ _ h h'
    obtain ⟨s,_,_,h,rfl,v,rfl,hv⟩ := h
    obtain ⟨s',_,_,h',rfl,v',rfl,hv'⟩ := h'
    refine ⟨s ⊔ s',_,_, (h.res le_sup_left).add (h'.res le_sup_right),
      Deco.dsym_add h.ok h'.ok, v+v',map_add ..,?_⟩
    have hl := hv.add hv'
    rw [add_zero] at hl
    refine squeeze_zero (fun _ => apply_nonneg ν _) (fun i => ?_) hl
    rw [Pi.add_apply, map_add, Pi.add_apply, add_sub_add_comm]
    exact map_add_le_add ..
  · intro c _ _ _ h
    obtain ⟨_,x,_,h,rfl,v,rfl,hv⟩ := h
    obtain ⟨e,he⟩ := h.ok
    let z i := (U.dec X).stillQ (x i)
    let w i := ν (z i)
    obtain ⟨r,hr⟩ := exists_fast c (e ⊔ w)
    refine ⟨_,_,_,h.scale hr.lim,Deco.dsym_fast he (hr.le he.nonneg le_sup_left),
      c • v,map_smul ..,?_⟩
    have hw : 0 ≤ w := fun _ => apply_nonneg _ _
    have hl := (hr.le hw le_sup_right).err.abs.add (hv.const_mul ‖c‖)
    rw [abs_zero,mul_zero,add_zero] at hl
    refine squeeze_zero (fun _ => apply_nonneg _ _) (fun i => ?_) hl
    have hz := map_ratCast_smul (U.dec X).stillQ ℚ ℝ (r i) (x i)
    rw [Rat.cast_id] at hz
    dsimp only [Pi.smul_apply]
    rw [hz, ← sub_add_sub_cancel _ (c • ((U.dec X).stillQ (x i))), ← sub_smul, ← smul_sub]
    refine (map_add_le_add ..).trans ?_
    rw [map_smul_eq_mul,map_smul_eq_mul,abs_mul,abs_of_nonneg (hw i),Real.norm_eq_abs]

lemma packet_exists {t : VAt U.ts X} {d} (h : U.ext.Presented t p d) :
    ∃ s x y, U.Packet X s p x y ∧ (U.dec X).dsym y = d :=
  let ⟨_,_,_,hp,he,_⟩ := packet_approx h 0
  ⟨_,_,_,hp,he⟩

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup
