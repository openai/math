module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Patina.Brush
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.AlignOps

/-!
# Passage to the general reference comparison
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering

open Forms CategoryTheory HeckeLFunctions CompactlySupported

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {K : Kit k}
  [Points k]
  (m : Metering K) (d : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ)

open TimeGroup Permission Patina
open scoped PTensor

variable {U : Set K.G.Z} (hU : IsOpen U)
  {f : K.G.Z} (hf : f ∉ U)
  (p : C_c(K.G.Pt, ℝ))

local notation "pc" => pair U hU
local notation "Pg" => Dvs pc K.G.Pt
local notation "Πg" => K.g.powerOrders false K.s true pc
local notation "Fib" => K.H ⊗π[ℝ] K.H

variable [K.G.DivPull]

private lemma coat_alg {P A : Type}
    [AddCommGroup P] [Module ℝ P] [Lattice P] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    [AddCommGroup A] [Module ℝ A] [Lattice A]
    (g : A →ₗ[ℝ] P) (m : A →ₗ[ℝ] ℝ) (d : P) (s : P →ₗ[ℝ] P)
    (gm : Monotone g) (mm : Monotone m) (sm : Monotone s)
    {a : A} (ap : 0 ≤ a) :
    ∃ u, 0 ≤ u ∧ ∀ (b : A) (r : ℝ), |b| ≤ r • a →
      |g b - m b • d - s (g b - m b • d)| ≤ r • u := by
  let v := g a + m a • |d|
  have vp : 0 ≤ v := add_nonneg (by simpa using gm ap) <|
    smul_nonneg (by simpa using mm ap) (abs_nonneg d)
  refine ⟨v + s v, add_nonneg vp (by simpa using sm vp), fun b r cost => ?_⟩
  let t := g b - m b • d
  have tr (x y : P) : |x-y| ≤ |x| + |y| := by simpa [sub_eq_add_neg] using abs_add_le x (-y)
  rw [abs_le'] at cost
  have inside : |t| ≤ r • v := by
    unfold t v
    rw [smul_add]
    refine (tr _ _).trans (add_le_add ?_ ((abs_smul_le' ..).trans ?_))
    · rw [abs_le', ← map_neg, ← map_smul]
      exact ⟨gm cost.1, gm cost.2⟩
    · rw [smul_smul]
      refine smul_le_smul_of_nonneg_right ?_ (abs_nonneg _)
      exact abs_le'.mpr ⟨by simpa using mm cost.1, by simpa using mm cost.2⟩
  rw [smul_add]
  refine (tr _ _).trans (add_le_add inside ?_)
  rw [abs_le'] at inside
  rw [abs_le',← map_neg, ← map_smul]
  exact ⟨sm inside.1, sm inside.2⟩

-- The linear profile correction has order-bounded image on the value-bounded profiles.
omit [Points k] in
private lemma coat {C : Set K.G.Z} [CompactSpace C] (hc : C ⊆ U) :
    ∃ v : Pg, 0 ≤ v ∧
      ∀ (b : CcOn U), tsupport b.val ⊆ C →
        |rp K hU hf p b| ≤ ‖see C b.val‖ • v := by
  obtain ⟨f₀,ft,sub,pos,one⟩ := exists_cylTest_bump
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace C))
    (hU.mem_nhdsSet.mpr hc)
  let a : CcOn U := ⟨⟨⟨_,ft.continuous⟩, ft.hasCompactSupport⟩, sub⟩
  let g : CcOn U →ₗ[ℝ] Pg := (pc).graph _ PairIdx.two
  let d : Pg := (pc).unary _ (0:Fin 2) p
  let s := K.G.divPull (snap hU hf)
  have mono : Monotone g := by
    intro x y le
    refine ⟨le_rfl,fun q => ?_⟩
    obtain rfl : q = PairIdx.two := @Subsingleton.elim (PairIdx 2) _ _ _
    simp [g]; exact le
  have mu : Monotone (fun x : CcOn U => graphMu x.val) := by
    intro x y le
    simp only [graphMu_apply]
    exact MeasureTheory.integral_mono
      (x.val.continuous.integrable_of_hasCompactSupport x.val.hasCompactSupport)
      (y.val.continuous.integrable_of_hasCompactSupport y.val.hasCompactSupport) le
  have sm : Monotone s := K.G.divPull_mono _
  have ap : (0 : CcOn U) ≤ a := fun z => (pos z).1
  have : IsOrderedModule ℝ Pg := instIsOrderedModuleRealDvs pc _
  obtain ⟨v,hv,bound⟩ := coat_alg (A := CcOn U) (P := Pg) g
    (graphMu.comp (CcOn U).subtype) d s mono mu sm ap
  refine ⟨v,hv,fun b hb => ?_⟩
  let r := ‖see C b.val‖
  have cost : |b| ≤ r • a := by
    intro z
    change |b.val z| ≤ r * f₀ z
    by_cases e : b.val z = 0
    · rw [e,abs_zero]; exact mul_nonneg (norm_nonneg _) (pos z).1
    · have mem := hb (subset_tsupport _ e)
      rw [show f₀ z = 1 from subset_of_mem_nhdsSet one mem,mul_one]
      exact (see C b.val).norm_coe_le_norm ⟨z,mem⟩
  rw [rp_apply,tilt_apply,map_smul]
  exact bound b _ cost

open Sites Topology

-- Approximation and Aligns.closed on one compact.
variable {m}
omit [K.G.DivPull] in
private lemma tease {C : Set K.G.Z} [CompactSpace C]
    (c : K.H.TensorCriterion)
    (h : ∀ b : C_c(K.G.Z, ℝ), CylSmooth b →
      Schatten.IsTraceClass (graphOpR K.H b))
    (n : ℕ) [NeZero n] {D : Display k} {P : Type}
    [AddCommGroup P] [Module ℝ P] [Lattice P] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    (L : Orders D P) [L.Law] (X : D.Test) {χ : Bunch K.G.Z n} (F : Panel K χ X.base.unop)
    (vm : m.Valid)
    (g : Fib →L[ℝ] K.T n)
    (j : CcOn C →ₗ[ℝ] P)
    (v : P) (nonneg : 0 ≤ v) (bound : ∀ b, |j b| ≤ ‖see C b.val‖ • v)
    (s : L.S) (ρ : P) (hρ : 0 ≤ ρ) (hf : L.Fits s ρ)
    (l : ℝ) (hl : 0 < l)
    (seed : ∀ b : CcOn C, Brief l b.val → ∀ t, Hit K.H t b.val →
      Aligns L X F m s ρ (g t) (j b))
    (b : CcOn C) (sub : tsupport b.val ⊆ interior C) (t : Fib) (hit : Hit K.H t b.val) :
    Aligned L X F m (g t) (j b) := by
  let s' := s ⊔ L.support v
  have vf : L.Fits s' v := le_sup_right
  have fit := (hf.mono (show s ≤ s' from le_sup_left)).add vf
  have cost (b) : |j b| ≤ ‖see C b.val‖ • (ρ + v) := (bound b).trans
    (smul_le_smul_of_nonneg_left (le_add_of_nonneg_left hρ) (norm_nonneg _))

  let M : Submodule ℝ (Fib × C(C, ℝ)) := {
    carrier := {z | ∃ b, see C b.val = z.2 ∧ Aligns L X F m s' (ρ+v) (g z.1) (j b)}
    zero_mem' := ⟨0,by simp,by simpa using Aligns.zero (F := F) (m := m) (add_nonneg hρ nonneg) fit⟩
    add_mem' := by
      rintro a b ⟨x,hx,h⟩ ⟨y,hy,h'⟩
      exact ⟨x+y,by simp [hx,hy], by simpa using h.add h'⟩
    smul_mem' := by
      rintro r a ⟨x,hx,h⟩
      exact ⟨r • x,by simp [hx], by simpa using h.smul (cost x) r⟩ }
  have mem : (t, see C b.val) ∈ closure (M : Set (Fib × C(C, ℝ))) :=
    tenebrous c h _ _ hit hl C sub M fun d e brief u ok =>
      ⟨⟨d,e⟩, rfl, ((seed ⟨d,e⟩ brief u ok).res vm le_sup_left).mono fit
        (le_add_of_nonneg_right nonneg)⟩
  refine ⟨s',ρ+v,.closed (fun ε hε => ?_)⟩
  obtain ⟨⟨a,d⟩,⟨ha,hd⟩,e,rfl,he⟩ := mem_closure_iff.mp mem
    _ ((Metric.isOpen_ball.preimage g.continuous).prod Metric.isOpen_ball)
    ⟨Metric.mem_ball_self hε,Metric.mem_ball_self hε⟩
  refine ⟨_,_,he, (Metric.mem_ball.mp ha).le,?_⟩
  rw [← map_sub]
  apply (cost _).trans (smul_le_smul_of_nonneg_right ?_ (add_nonneg hρ nonneg))
  simpa [dist_eq_norm] using (Metric.mem_ball.mp hd).le

omit [K.G.DivPull] in
private lemma tease_on {C : Set K.G.Z} [CompactSpace C]
    (c : K.H.TensorCriterion)
    (h : ∀ b : C_c(K.G.Z, ℝ), CylSmooth b →
      Schatten.IsTraceClass (graphOpR K.H b))
    (n : ℕ) [NeZero n] {D : Display k} {P : Type}
    [AddCommGroup P] [Module ℝ P] [Lattice P] [IsOrderedAddMonoid P] [IsOrderedModule ℝ P]
    (L : Orders D P) [L.Law] (X : D.Test) {χ : Bunch K.G.Z n} (F : Panel K χ X.base.unop)
    (vm : m.Valid)
    (g : Fib →L[ℝ] K.T n)
    (hc : C ⊆ U) (j : CcOn U →ₗ[ℝ] P)
    (v : P) (nonneg : 0 ≤ v) (bound : ∀ b : CcOn U, tsupport b.val ⊆ C → |j b| ≤ ‖see C b.val‖ • v)
    (s : L.S) (ρ : P) (hρ : 0 ≤ ρ) (hf : L.Fits s ρ)
    (l : ℝ) (hl : 0 < l)
    (seed : ∀ b : CcOn U, Brief l b.val → tsupport b.val ⊆ C → ∀ t, Hit K.H t b.val →
      Aligns L X F m s ρ (g t) (j b))
    (b : CcOn U) (sub : tsupport b.val ⊆ interior C) (t : Fib) (hit : Hit K.H t b.val) :
    Aligned L X F m (g t) (j b) := by
  let i : CcOn C →ₗ[ℝ] CcOn U :=
    Submodule.inclusion fun _ e => (CcOn.mem_iff.mp e).trans hc
  exact tease c h n L X F vm g (j.comp i) v nonneg (fun b => bound (i b) b.property)
    s ρ hρ hf l hl (fun b br => seed (i b) br b.property)
    ⟨b.val,sub.trans interior_subset⟩ sub t hit

/-- After subtracting the reference, balanced matched graph pieces are aligned. -/
lemma revere [(Πg).Law] (vm : m.Valid) (c : K.H.TensorCriterion)
    (h : ∀ b : C_c(K.G.Z, ℝ), CylSmooth b →
      Schatten.IsTraceClass (graphOpR K.H b))
    (sh : m.ShortRefs p)
    (b : CcOn U) (t : Fib) (hit : Hit K.H t b.val) :
    Aligned (K.g.powerOrders false K.s true pc) (K.g.board false true _)
      (K.full (K.ord 2)) m (rt K hU hf t) (rp K hU hf p b) := by
  have : IsOrderedModule ℝ Pg := instIsOrderedModuleRealDvs pc _
  obtain ⟨C,hC,sub,hc⟩ := exists_compact_between b.val.hasCompactSupport hU b.property
  have := isCompact_iff_compactSpace.mp hC
  obtain ⟨l,hl,a⟩ := sh
  obtain ⟨s,ρ,hρ,fit,cmp⟩ := a hU hf C hC hc
  obtain ⟨v,vp,bound⟩ := coat hU hf p hc
  exact tease_on (U := U) (P := Pg) (χ := K.ord 2) c h 2 Πg (K.g.board false true _)
    (K.full (K.ord 2)) vm
    (rt K hU hf) hc (rp K hU hf p) v vp bound s ρ hρ fit l hl (by exact cmp) b sub t hit

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering
