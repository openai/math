module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Lattices.PresentationLattice
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Cell
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Subquotient
import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.LatticeEquivalence

/-!
# Freezing the loom

Port (semi-mechanical; includes close copies) from
PeriodRelations/Schanuel/Cloud/TensorBound/{Spun, Literal, Accurate, TensorArrows, Sandwich,
UniformMatrixPatching} and ../Cell to p-adic case. Reusing the valuation-independent
parts as well as the p-adic cloud of PadicSchanuel.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Kronecker
open scoped Classical

open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice

variable [HasFullValueGroup]

/-! ## Finite interchange principle -/

section

namespace TensorBound

variable {X Y : Type} [Fintype X] [Fintype Y]

/-- Extensive PP output volume. -/
abbrev netₚ (b : ValuedVolumeData) (p : PP X) : ℝ :=
  p.gen.totalₚ b - p.cond.totalₚ b

/-- Interchange defectₚ on a pair of PP presentations. -/
def defectₚ (b : ValuedVolumeData) (p : PP X) (q : PP Y) : ℝ :=
  netₚ b (p.prod q) - Fintype.card Y * netₚ b p - Fintype.card X * netₚ b q

/-- Extensive estimates on all pairs. -/
structure Boundsₚ (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  lower (b : ValuedVolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (q : PP Y) :
    -defectₚ b p q ≤ C * (b.t + p.portLayout.rad + q.portLayout.rad) * p.size * q.size
  upper (b : ValuedVolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (q : PP Y)
      {s t d e : ℝ} (hp : p.gen.Small s d) (hq : q.gen.Small t e) :
    defectₚ b p q ≤ C * (b.t + p.portLayout.rad + q.portLayout.rad + s + t) * d * e

end TensorBound
open TensorBound

/-- Finite interchange principle. The defectₚ is nonnegative up to a
controlled error. And nonpositive too for small presentations, up to
an error controlled by their smallness certificates.

The exactness assertion is elementary (one factor has no equations).
Cf. MH §B5: there it is precisely the coherence version in the limit
that makes tensoring by PP useful. We can descend from this finite
quantitative version. -/
class ValuedInterchange : Prop where
  bounds : ∃ C : ℝ, Boundsₚ C
  exact_left (b : ValuedVolumeData) {X Y : Type} [Fintype X] [Fintype Y] (g : Gen X) (q : PP Y) :
    defectₚ b g.pp q = 0
  exact_right (b : ValuedVolumeData) {X Y : Type} [Fintype X] [Fintype Y] (p : PP X) (g : Gen Y) :
    defectₚ b p g.pp = 0

end

/-! ## Literal -/

section

namespace ValuedColumnCost

variable {m n k l : PortLayout} {t : ℝ}

lemma kron {E : Matrix n.port m.port ℂ} {F : Matrix l.port k.port ℂ}
    {a b : ℝ} (h : ValuedColumnCost t m n E a) (g : ValuedColumnCost t k l F b) :
    ValuedColumnCost t (m.prod k) (n.prod l) (E ⊗ₖ F) (a+b) := by
  refine ⟨add_nonneg h.nonneg g.nonneg, ?_, ?_⟩
  · refine (h.tp.tmul g.tp).pull
      (f := fun z : (n.port × l.port) × m.port × k.port =>
         ((z.1.1,z.2.1),(z.1.2,z.2.2))) ?_
    intro s x y i
    exact ⟨⟨fun _ e => (i.1 _ e).1, fun _ e => (i.2 _ e).1⟩,
      fun _ e => (i.1 _ e).2, fun _ e => (i.2 _ e).2⟩
  · rw [add_div, Real.exp_add]
    exact h.op.kronecker g.op

lemma perm [DecidableEq m.port] (e : m.port ≃ n.port)
    (h : m.net.Local n.net e) : ValuedColumnCost t m n (e.pmat ℂ) 0 := by
  exact PeriodBounds.ValuationType.Low.perm (f := .frost .full) e h

end ValuedColumnCost

namespace ValuedPresentation

variable {ι : Type} {W : ValuedEnvironment ι} {d e f : Bulk ι} {X Y Z T : Frame ι}

/-- An inexpensive change of layout mapping solutions. -/
lemma lit_of_solution {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y} {M : Mats Y X}
    (σ : ∀ i, (p.pp i).portLayout.port ≃ (q.pp i).portLayout.port)
    (hl : ∀ i, (p.pp i).portLayout.net.Local (q.pp i).portLayout.net (σ i))
    (hs : ∀ i v x, (p.pp i).Sol v x →
      (q.pp i).Sol (v ∘ (σ i).symm) (M i *ᵥ x)) :
    p.Lit q M := by
  refine lit_of_cost_zero (fun i => ⟨_, ValuedColumnCost.perm (σ i) (hl i), ?_⟩)
  intro v x h
  rw [Equiv.pmat_mulVec]
  exact hs i v x h

/-- Lifting a literal arrow through the tensor product. -/
lemma Lit.prod_left [ValuedArrowLaws] {p : ValuedPresentation W d X} {r : ValuedPresentation W d Z} {M : Mats Z X}
    (h : p.Lit r M) (q : ValuedPresentation W e Y) :
    (p.prod q).Lit (r.prod q) (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  obtain ⟨a,ha,h⟩ := h
  refine ⟨a,ha,h.mono ?_⟩
  rintro i ⟨E,hE,hs⟩
  exact ⟨_, add_zero (a i) ▸ hE.kron (ValuedArrowLaws.identity (q.pp i).portLayout),
    hs.prod_left (q.pp i)⟩

lemma lit_swap (p : ValuedPresentation W d X) (q : ValuedPresentation W e Y) (g : W.Fits (d*e) f) (k : W.Fits (e*d) f) :
    ((p.prod q).rescale g).Lit ((q.prod p).rescale k)
      (fun i => (Equiv.prodComm (X i) (Y i)).pmat ℂ) := by
  refine lit_of_solution (fun _ => Equiv.prodComm ..) (fun _ _ _ _ h => ⟨h.2,h.1⟩) ?_
  intro i v x hs
  rw [Equiv.pmat_mulVec]
  exact (PP.sol_prod_swap (p.pp i) (q.pp i) v x).mp hs

lemma Lit.prod_right [ValuedArrowLaws] {p : ValuedPresentation W d X} {r : ValuedPresentation W d Z} {M : Mats Z X}
    (h : p.Lit r M) (q : ValuedPresentation W e Y) :
    (q.prod p).Lit (q.prod r) (fun i => (1 : Matrix (Y i) _ ℂ) ⊗ₖ M i) := by
  have g := W.fits_refl (e*d)
  have k : W.Fits (d*e) (e*d) := Pace.fits_of_eq (by ext; simp [mul_comm])
  have h' := (lit_swap r q k g).comp (((h.prod_left q).rescale k).comp (lit_swap q p g k))
  apply Lit.congr h'
  apply Eventually.of_forall
  intro i
  rw [Equiv.pmat_mul, Equiv.mul_pmat]
  ext ⟨y,z⟩ ⟨y',x⟩
  exact mul_comm (M i z x) ((1 : Matrix (Y i) _ ℂ) y y')

lemma Lit.prod [ValuedArrowLaws] {p : ValuedPresentation W d X} {r : ValuedPresentation W d Z} {M : Mats Z X}
    {q : ValuedPresentation W e Y} {s : ValuedPresentation W e T} {N : Mats T Y}
    (h : p.Lit r M) (k : q.Lit s N) :
    (p.prod q).Lit (r.prod s) (fun i => M i ⊗ₖ N i) := by
  simpa only [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one] using
    (k.prod_right r).comp (h.prod_left q)

lemma lit_pull_prod {p : ValuedPresentation W d Z} {q : ValuedPresentation W e Y}
    {M : Mats Z X} {h : ∀ i, Inj (M i)} {r : ValuedPresentation W (d*e) T}
    {N : Mats (X.prod Y) T} :
    r.Lit ((p.pull X M h).prod q) N ↔
    r.Lit (p.prod q) (fun i => (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) * N i) := by
  simp only [Lit, prod_pp, pull_pp, PP.Action, PP.sol_prod, PP.sol_pull,
    ← mulVec_mulVec, PP.toCol_kron]
  rfl

variable [ValuedArrowLaws]

lemma lit_guard_prod {p : ValuedPresentation W d X} {s : ValuedPresentation W d Z} {q : ValuedPresentation W e Y}
    {M : Mats Z X} {r : ValuedPresentation W (d*e) T} {N : Mats (X.prod Y) T} :
    r.Lit ((p.guardAlong s M).prod q) N ↔
    r.Lit (p.prod q) N ∧
      r.Lit (s.prod q) (fun i => (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) * N i) := by
  constructor
  · intro h
    refine ⟨?_, ((guardAlong_lit_right p s M).prod_left q).comp h⟩
    simpa using ((guardAlong_lit_left p s M).prod_left q).comp h
  rintro ⟨h,k⟩
  rw [guardAlong, lit_pull_prod]
  have a := ((lit_rows.mpr ⟨lit_one p, lit_zero p s⟩).prod_left q).comp h
  have b := ((lit_rows.mpr ⟨lit_zero s p, lit_one s⟩).prod_left q).comp k

  apply (a.add b).congr
  refine .of_forall fun i => ?_
  rw [Pi.add_apply, ← Matrix.mul_assoc, ← Matrix.add_mul, ← mul_kronecker_mul,
    Matrix.mul_one, ← add_kronecker]
  simp [fromRows_mul]
  congr 2
  ext (x|x) <;> simp

end ValuedPresentation

end

/-! ## Accurate -/

section

open OAI.Analysis

/-- A frame has bounded dimension at the scale. -/
def DimFitsₚ {ι : Type} (W : ValuedEnvironment ι) (d : Bulk ι) (X : Frame ι) : Prop :=
  ∃ x, Tendsto (fun i => X.dim i / d i) W.U (𝓝 x)

variable {ι : Type} {W : ValuedEnvironment ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

lemma DimFitsₚ.reg (W : ValuedEnvironment ι) (R : Reg ι) : DimFitsₚ W R.bulk R :=
  W.fits_refl R.bulk

namespace ValuedPresentation

def density (p : ValuedPresentation W d X) (i : ι) : ℝ :=
  (p.pp i).totalₚ (W.bell i) / d i

/-- The intensive volume with an extra factor: relative dimension
of a different frame at its scale. -/
def cross (p : ValuedPresentation W d X) (e : Bulk ι) (Y : Frame ι) : OAI.Analysis.RealGerm W.U :=
  trim W.U (fun i => (Y.dim i / e i) * p.density i)

lemma cross_reg (p : ValuedPresentation W d X) (R : Reg ι) : p.cross R.bulk R = p.vol := by
  simp [cross, div_self (R.dim_pos _).ne']
  rfl

/-- A pair whose tensor-product volume equals the expected one. -/
def Accurate (p : ValuedPresentation W d X) (q : ValuedPresentation W e Y) : Prop :=
  (p.prod q).vol = p.cross e Y + q.cross d X

lemma cross_congr {p p' : ValuedPresentation W d X} (hy : DimFitsₚ W e Y) (h : p.vol = p'.vol) :
    p.cross e Y = p'.cross e Y := by
  obtain ⟨a,ha⟩ := hy
  have h : trim W.U p.density = trim W.U p'.density := h
  rw [trim_eq_iff] at h
  rw [cross, cross, trim_eq_iff]
  simpa only [mul_sub, mul_zero] using ha.mul h

lemma cross_defect [ValuedLatticeLaws] (p : ValuedPresentation W d X) (r : ValuedPresentation W d Z)
    (hy : DimFitsₚ W e Y) (M : Mats Z X) :
    (p.merge r M).cross e Y + (p.guardAlong r M).cross e Y =
      p.cross e Y + r.cross e Y := by
  obtain ⟨a,ha⟩ := hy
  have h : trim W.U (p.merge r M).density + trim W.U (p.guardAlong r M).density =
      trim W.U p.density + trim W.U r.density :=
    ValuedLatticeLaws.valid.defect ..
  rw [← trim_add, ← trim_add, trim_eq_iff] at h
  unfold cross
  rw [← trim_add, ← trim_add, trim_eq_iff]
  simpa only [mul_sub, mul_add, mul_zero] using ha.mul h

lemma defect_vol (p : ValuedPresentation W d X) (q : ValuedPresentation W e Y) :
    trim W.U (fun i => TensorBound.defectₚ (W.bell i) (p.pp i) (q.pp i) / (d i * e i)) =
    (p.prod q).vol - (p.cross e Y + q.cross d X) := by
  rw [vol, cross, cross, ← trim_add, ← trim_sub]
  apply congrArg (trim _)
  ext i
  simp only [prod_pp, Bulk.mul_apply, density, TensorBound.defectₚ]
  rw [div_mul_div_comm, div_mul_div_comm, mul_comm (e i), sub_div, sub_div,
    sub_add_eq_sub_sub]
  rfl

omit [HasFullValueGroup] in
/-- Version of Accurate's private `trim_nonpos_aux` (there an Arch
price schedule `Env` was implicit input; here factored out). -/
lemma _root_.OAI.NumberTheory.Transcendence.Schanuel.Presentation.Pace.trim_two_nonpos {W : Pace ι}
    {p d' e' k : ι → ℝ} {C : ℝ}
    (hd : W.Mild (fun i => d' i / d i))
    (he : W.Mild (fun i => e' i / e i))
    (hk : W.Mild (fun i => k i / W.eps i)) (hc : 0 ≤ C)
    (h : ∀ᶠ i in W.U, 0 ≤ d' i ∧ 0 ≤ e' i ∧
      p i ≤ C * k i * d' i * e' i / (d i * e i)) :
    trim W.U p ≤ 0 := by
  have hd₁ := hd.max (W.mild_const 0)
  have he₁ := he.max (W.mild_const 0)
  have hk₁ := hk.const_mul hc
  have t := (((hk₁.mul hd₁ (fun _ => le_max_right ..)).mul he₁
    (fun _ => le_max_right ..)).max (W.mild_const 0)).tendsto (fun _ => le_max_right ..)
  rw [← trim_zero t]
  apply trim_mono
  filter_upwards [h] with i hi
  rw [max_eq_left (div_nonneg hi.1 (d.pos i).le), max_eq_left (div_nonneg hi.2.1 (e.pos i).le)]
  refine hi.2.2.trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_left ..) (W.eps_pos i).le)
  apply le_of_eq
  rw [← mul_assoc, ← mul_assoc, mul_left_comm (W.eps i) C,
    mul_div_cancel₀ _ (W.eps_pos i).ne']
  ring

private lemma pair_mild (p : ValuedPresentation W d X) (q : ValuedPresentation W e Y) :
    W.Mild (fun i => ((W.bell i).t + (p.pp i).portLayout.rad + (q.pp i).portLayout.rad) / W.eps i) := by
  simp only [add_div]
  exact Pace.Mild.add (Pace.Mild.add ((W.mild_const 1).of_le
    (fun i => (div_le_one (W.eps_pos i)).mpr (W.t_le i))) p.rad) q.rad

variable [ValuedInterchange]

lemma le_vol_prod (p : ValuedPresentation W d X) (q : ValuedPresentation W e Y) :
    p.cross e Y + q.cross d X ≤ (p.prod q).vol := by
  rw [← sub_nonneg, ← defect_vol, ← neg_nonpos, ← trim_neg]
  obtain ⟨C,h⟩ := ValuedInterchange.bounds
  refine Pace.trim_two_nonpos p.size q.size (pair_mild p q) h.nonneg (.of_forall fun i =>
    ⟨(p.pp i).size_nonneg, (q.pp i).size_nonneg, ?_⟩)
  rw [← neg_div]
  exact div_le_div_of_nonneg_right (h.lower ..) (mul_pos (d.pos i) (e.pos i)).le

lemma accurate_small (p : ValuedPresentation W d X) (q : ValuedPresentation W e Y)
    {a b m n : ι → ℝ}
    (ha : W.Mild (fun i => a i / W.eps i)) (hm : W.Mild (fun i => m i / d i))
    (hp : ∀ᶠ i in W.U, (p.pp i).gen.Small (a i) (m i))
    (hb : W.Mild (fun i => b i / W.eps i)) (hn : W.Mild (fun i => n i / e i))
    (hq : ∀ᶠ i in W.U, (q.pp i).gen.Small (b i) (n i)) : p.Accurate q := by

  refine le_antisymm ?_ (le_vol_prod p q)
  rw [← sub_nonpos, ← defect_vol]
  obtain ⟨C,h⟩ := ValuedInterchange.bounds
  have hk := ((pair_mild p q).add ha).add hb
  simp only [← add_div] at hk
  refine Pace.trim_two_nonpos hm hn hk h.nonneg ?_
  filter_upwards [hp,hq] with i s t
  exact ⟨s.size_nonneg,t.size_nonneg,div_le_div_of_nonneg_right
    (h.upper _ _ _ s t) (mul_pos (d.pos i) (e.pos i)).le⟩

lemma accurate_gen_left (g : ∀ i, Gen (X i)) {hs hr} (q : ValuedPresentation W e Y) :
    (ofGen (d := d) X g hs hr).Accurate q := by
  unfold Accurate
  rw [← sub_eq_zero, ← defect_vol]
  simp [ValuedInterchange.exact_left]

lemma accurate_gen_right (p : ValuedPresentation W d X) (g : ∀ i, Gen (Y i)) {hs hr} :
    p.Accurate (ofGen (d := e) Y g hs hr) := by
  unfold Accurate
  rw [← sub_eq_zero, ← defect_vol]
  simp [ValuedInterchange.exact_right]

variable [ValuedLatticeLaws]

/-- Arrows out of a pair with expected volume tensor to arrows. -/
lemma prod_lat_arrow {p : ValuedPresentation W d X} {q : ValuedPresentation W e Y} {r : ValuedPresentation W d Z} {s : ValuedPresentation W e T}
    {M : Mats Z X} {N : Mats T Y} (ha : p.Accurate q)
    (hx : DimFitsₚ W d X) (hy : DimFitsₚ W e Y)
    (h : p.lat.Arrow r.lat M) (k : q.lat.Arrow s.lat N) :
    (p.prod q).lat.Arrow (r.prod s).lat (fun i => M i ⊗ₖ N i) := by
  obtain ⟨t,h₁,h₂,hv⟩ := (lat_arrow.mp h).shrink
  obtain ⟨u,k₁,k₂,kv⟩ := (lat_arrow.mp k).shrink
  refine lat_arrow.mpr (Arrow.of_shrink ?_ (h₂.prod k₂) ?_)
  · simpa using! h₁.prod k₁
  · rw [ha, ← cross_congr hy hv, ← cross_congr hx kv]
    exact le_vol_prod ..

end ValuedPresentation

end

/-! ## Subquotients -/

section

variable {ι : Type} {W : ValuedEnvironment ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

variable [ValuedLatticeLaws]

namespace ValuedPresentation

lemma prod_pull (p : ValuedPresentation W d Z) (q : ValuedPresentation W e Y)
    (X : Frame ι) (M : Mats Z X) (h : ∀ i, Inj (M i))
    (k : ∀ i, Inj (M i ⊗ₖ (1 : Matrix (Y i) _ ℂ))) :
    ((p.pull X M h).prod q).lat =
    (p.prod q).lat.pull (X.prod Y) _ k := by
  apply eq_of_forall_le_iff
  intro x
  obtain ⟨r,rfl⟩ := x.exists_rep
  constructor
  · intro h
    rw [ValuedLattice.le_pull]
    exact (((p.pull_lit ..).prod_left q).lat_arrow).pre h
  · rw [ValuedLattice.le_pull, lat_arrow]
    intro h
    obtain ⟨s,sr,h,v⟩ := h.shrink
    refine lat_le.mpr (Arrow.of_shrink sr ?_ v.ge)
    rw [lit_pull_prod]
    simpa

lemma prod_guard (p : ValuedPresentation W d X) (s : ValuedPresentation W d Z) (q : ValuedPresentation W e Y)
    (M : Mats Z X) :
    ((p.guardAlong s M).prod q).lat =
    (p.prod q).lat.guardAlong (s.prod q).lat
      (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  rw [← guardAlong_lat]
  have e (u : ValuedPresentation W (d*e) (X.prod Y)) :
      u.Lit ((p.guardAlong s M).prod q) 1 ↔
      u.Lit ((p.prod q).guardAlong (s.prod q) (fun i => M i ⊗ₖ 1)) 1 := by
    rw [lit_guard_prod, lit_guardAlong]
  exact le_antisymm ((e _).mp (lit_one _)).lat_le ((e _).mpr (lit_one _)).lat_le

lemma prod_merge (p : ValuedPresentation W d X) (s : ValuedPresentation W d Z) (q : ValuedPresentation W e Y)
    (hy : DimFitsₚ W e Y) (M : Mats Z X)
    (a : p.Accurate q) (b : s.Accurate q)
    (g : (p.guardAlong s M).Accurate q) (m : (p.merge s M).Accurate q) :
    ((p.merge s M).prod q).lat =
    (p.prod q).lat.merge (s.prod q).lat
      (fun i => M i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) := by
  symm
  apply OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.eq_of_le_of_vol
  · rw [ValuedLattice.merge_le]
    refine ⟨((lit_merge_left ..).prod_left q).lat_arrow, ?_⟩
    simpa using! ((lit_merge_right p s M).prod_left q).lat_arrow

  · rw [eq_sub_of_add_eq (ValuedLattice.defect ..), ← prod_guard]
    rw [le_sub_iff_add_le, vol_lat, vol_lat, vol_lat, vol_lat,
      m, g, a, b, add_add_add_comm, cross_defect p s hy,
      add_comm (q.cross d Z), add_add_add_comm]

lemma prod_push_aux (p : ValuedPresentation W d X) (q : ValuedPresentation W e Y) (hy : DimFitsₚ W e Y)
    (Z : Frame ι) (M : Mats Z X) (hm : ∀ i, Surj (M i))
    (N : Mats X Z) (hn : ∀ i, Inj (N i)) (h : ∀ i, M i * N i = 1)
    (a : p.Accurate q)
    (b : (p.pull Z N hn).Accurate q)
    (g : (p.guardAlong (p.pull Z N hn) M).Accurate q)
    (m : (p.merge (p.pull Z N hn) M).Accurate q) :
    ((p.push Z M hm).prod q).lat =
    (p.prod q).lat.push (Z.prod Y) (fun i => M i ⊗ₖ 1)
      (fun i => (hm i).kron Surj.one) := by
  have hi i : Inj (N i ⊗ₖ (1 : Matrix (Y i) _ ℂ)) :=
    (hn i).kron Inj.one
  rw [← ValuedLattice.merge_pull _ _ _ _ _ hi (by intro i; simp [← mul_kronecker_mul, h]),
    ← prod_pull (h := hn), ← prod_merge _ _ _ hy _ a b g m]
  have l₁ : (p.push Z M hm).Lit (p.merge (p.pull Z N hn) M) 1 := by
    rw [push_lit]
    simpa using lit_merge_left p (p.pull Z N hn) M
  have l₂ : (p.merge (p.pull Z N hn) M).Lit (p.push Z M hm) 1 := by
    rw [merge_lit]
    exact ⟨by simpa using lit_push p Z M hm,
      by simpa [h] using! (lit_push p Z M hm).comp (pull_lit p Z N hn)⟩

  apply le_antisymm
  · simpa using! (l₁.prod_left q).lat_arrow
  · simpa using! (l₂.prod_left q).lat_arrow

/-- At register scales, convenience spelling `prodR` (with
`(R.prod S).bulk` instead of `R.bulk * S.bulk`). -/
@[implicit_reducible]
def prodR (p : ValuedPresentation W R.bulk R) (q : ValuedPresentation W S.bulk S) :
    ValuedPresentation W (R.prod S).bulk (R.prod S) :=
  (p.prod q).rescale (Pace.fits_of_eq (R.bulk_prod S).symm)

lemma Accurate.vol_prodR {p : ValuedPresentation W R.bulk R} {q : ValuedPresentation W S.bulk S}
    (a : p.Accurate q) :
    OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.vol (p.prodR q).lat = OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.vol p.lat + OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.vol q.lat := by
  rw [vol_lat, vol_lat, vol_lat]
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      ((p.prod q).rescale (Pace.fits_of_eq h)).vol = p.vol + q.vol from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  exact a.trans (by rw [cross_reg, cross_reg])

end ValuedPresentation

end

/-! ## Sandwich -/

section

variable {ι : Type} {W : ValuedEnvironment ι} {d e f : Bulk ι} {X Y Z T : Frame ι} {R S : Reg ι}

variable [ValuedLatticeLaws]

namespace ValuedPresentation

lemma lit_prodR {p p' : ValuedPresentation W R.bulk R} {q q' : ValuedPresentation W S.bulk S}
    (h : p.Lit p' 1) (k : q.Lit q' 1) :
    (p.prodR q).Lit (p'.prodR q') 1 := by
  change (p.prod q).Lit (p'.prod q') 1
  simpa using! h.prod k

omit [ValuedLatticeLaws] in
private lemma dial (a b t : ℝ) (X Y : Type) [DecidableEq X] [DecidableEq Y] :
    dilationₚ t a X ⊗ₖ dilationₚ t b Y = dilationₚ t (a+b) (X × Y) := by
  simp only [dilationₚ, smul_kronecker, kronecker_smul, smul_smul,
    one_kronecker_one, add_div, HasFullValueGroup.exp_add]
  rw [mul_comm]

private lemma lit_reverse (p : ValuedPresentation W d X) (a : ℝ) :
    (p.shift a).Lit p (fun i => dilationₚ (W.t i) (-a) _) := by
  rw [shift, push_lit]
  simpa only [dilation_compₚ, add_neg_cancel, dilation_zeroₚ] using! lit_one p

lemma lit_shift_prodR (p : ValuedPresentation W R.bulk R) (q : ValuedPresentation W S.bulk S) (a b : ℝ) :
    ((p.shift a).prodR (q.shift b)).Lit ((p.prodR q).shift (a+b)) 1 := by
  have h : ((p.shift a).prodR (q.shift b)).Lit (p.prodR q)
      (fun i => dilationₚ (W.t i) (-a + -b) _) := by
    simpa only [dial] using! (lit_reverse p a).prod (lit_reverse q b)
  have k := (lit_push (p.prodR q) _ _
    (fun i => Surj.dilationₚ (W.t i) (a+b) _)).comp h
  simpa only [dilation_compₚ, ← neg_add, neg_add_cancel, dilation_zeroₚ] using! k

variable [ValuedInterchange]

lemma le_vol_prodR (p : ValuedPresentation W R.bulk R) (q : ValuedPresentation W S.bulk S) :
    OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.vol p.lat + OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.vol q.lat ≤ OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.vol (p.prodR q).lat := by
  rw [vol_lat,vol_lat,vol_lat]
  suffices ∀ (d : Bulk ι) (h : R.bulk * S.bulk = d),
      p.vol + q.vol ≤ ((p.prod q).rescale (Pace.fits_of_eq h)).vol from
    this _ (R.bulk_prod S).symm
  rintro _ rfl
  simpa only [cross_reg] using! le_vol_prod p q

lemma call_prodR_le (p : ValuedPresentation W R.bulk R) (q : ValuedPresentation W S.bulk S)
    {p' : ValuedPresentation W R.bulk R} {q' : ValuedPresentation W S.bulk S}
    (h : p'.Accurate q') (a b : ℝ) :
    OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.call (p.prodR q).lat (p'.prodR q').lat (a+b) ≤
      OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.call p.lat p'.lat a + OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.call q.lat q'.lat b := by
  simp only [OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.call, OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.gap_eq_inf]
  rw [h.vol_prodR, sub_add_sub_comm]
  apply sub_le_sub_left
  rw [← shift_lat, ← shift_lat, ← shift_lat,
    ← ValuedLattice.guardAlong_one p'.lat, ← ValuedLattice.guardAlong_one q'.lat,
    ← guardAlong_lat, ← guardAlong_lat]
  apply le_trans (le_vol_prodR ..)
  refine OAI.NumberTheory.Transcendence.Schanuel.ShiftedLattice.vol_mono (le_inf ?_ ?_)
  · exact (lit_prodR (guardAlong_lit_left ..) (guardAlong_lit_left ..)).lat_le
  · exact ((lit_prodR (guardAlong_lit_right ..) (guardAlong_lit_right ..)).post
      (lit_shift_prodR ..)).lat_le

end ValuedPresentation

end

/-! ## Small -/

section

open OAI.Analysis
variable {ι : Type} {W : ValuedEnvironment ι} {d e : Bulk ι} {X Y : Frame ι}

namespace ValuedPresentation

variable {p : ValuedPresentation W d X} {q : ValuedPresentation W d Y}

/-- Small witness with mildly growing budgets. -/
def Small (p : ValuedPresentation W d X) : Prop :=
  ∃ a m : ι → ℝ,
    W.Mild (fun i => a i / W.eps i) ∧
    W.Mild (fun i => m i / d i) ∧
    ∀ᶠ i in W.U, (p.pp i).Small (a i) (m i)

namespace Small

lemma push (h : p.Small) (Y : Frame ι) (M : Mats Y X) (hs : ∀ i, Surj (M i)) :
    (p.push Y M hs).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm,h.mono fun i hi => hi.push _ (hs i)⟩

lemma pull (h : q.Small) (X : Frame ι) (M : Mats Y X) (hs : ∀ i, Inj (M i)) :
    (q.pull X M hs).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  exact ⟨a,m,ha,hm,h.mono fun i hi => hi.pull _ (hs i)⟩

lemma sum (h : p.Small) (k : q.Small) : (p.sum q).Small := by
  obtain ⟨a,m,ha,hm,h⟩ := h
  obtain ⟨b,n,hb,hn,k⟩ := k
  refine ⟨_,_,?_,?_,(h.and k).mono fun _ hi => hi.1.sum hi.2⟩
  · refine ((ha.max hb).add ((p.rad.max q.rad).const_mul
      (show 0 ≤ 4 * Real.log 2 by positivity))).of_le fun i => le_of_eq ?_
    simp only [max_div_div_right (W.eps_pos i).le]
    ring
  · simpa only [add_div] using hm.add hn

lemma merge (h : p.Small) (k : q.Small) (M : Mats Y X) : (p.merge q M).Small :=
  (h.sum k).push _ _ _

lemma guardAlong (h : p.Small) (k : q.Small) (M : Mats Y X) : (p.guardAlong q M).Small :=
  (h.sum k).pull _ _ _

end Small
end ValuedPresentation

end

section
open ShiftedLattice OAI.Analysis
variable {ι : Type} {W : ValuedEnvironment ι} {d e : Bulk ι} {X Y Z : Frame ι}

namespace ValuedPresentation

variable {R S : Reg ι}

lemma Small.accurate [ValuedInterchange] {p : ValuedPresentation W d X} {q : ValuedPresentation W e Y}
    (h : p.Small) (k : q.Small) : p.Accurate q := by
  obtain ⟨_,_,ha,hm,h⟩ := h
  obtain ⟨_,_,hb,hn,k⟩ := k
  exact accurate_small p q ha hm h hb hn k

variable [ValuedLatticeLaws] [ValuedInterchange]

lemma Small.prod_push {p : ValuedPresentation W d X} {q : ValuedPresentation W e Y}
    (h : p.Small) (k : q.Small) (hy : DimFitsₚ W e Y)
    (Z : Frame ι) (M : Mats Z X) (hm : ∀ i, Surj (M i)) :
    ((p.push Z M hm).prod q).lat =
    (p.prod q).lat.push (Z.prod Y) (fun i => M i ⊗ₖ 1)
      (fun i => (hm i).kron Surj.one) := by
  obtain ⟨N,hn,r⟩ := split_surj M hm
  have s := h.pull Z N hn
  exact prod_push_aux p q hy Z M hm N hn r (h.accurate k) (s.accurate k)
    ((h.guardAlong s M).accurate k) ((h.merge s M).accurate k)

end ValuedPresentation

end

end OAI.NumberTheory.Transcendence.Schanuel.Presentation
