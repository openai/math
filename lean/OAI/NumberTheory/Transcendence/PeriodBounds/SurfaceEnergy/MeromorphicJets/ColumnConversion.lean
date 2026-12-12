module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets.ModeProduct

/-!
# Imprints convert the two families (graph, extra columns)
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets

open SurfaceMetric Set Filter Metric
open scoped Topology

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]

open Real (exp log)
open MatrixApprox

open Line

variable [IsSurface S] {x : S} {z : ℂ}
variable {ι : Type} {P : ι → Port S} {s : Seed S ι} {i j : ι}
variable {t : Scope S} {f g h : S → ℂ} {L : Line S}
variable {p m n : ℕ}

variable {q l k : ℕ} {C : ℝ} {a : S → ℂ}

lemma Seal.at_x (ha : Seal t P x p q C a) (g : Glass L t x) :
    (bare S).Low a x p := by
  have h := (delta_zpow g.focus p).low
  rw [zpow_natCast] at h
  simpa using (ha.near.mono (show (p:ℤ) ≤ _ by omega)).add h

lemma PoleBounds.mul (ha : PoleBounds (bare S) P q a) (hf : PoleBounds L P k f) (hn : k+q ≤ n) :
    PoleBounds L P n (a*f) :=
  ⟨fun i => ((ha.port i).mul (hf.port i)).mono (by omega),
   fun y h => (ha.away _ h).mul (hf.away _ h)⟩

variable [CompactSpace S]

namespace Sound

variable (H : Sound s P) (ht : t.Ready s P) (hx : x ∈ wet P)
include H ht hx

lemma surge_port (j : Fin p) (i : ι) :
    s.line.Low (s.surge t x j) (P i).center (-k) :=
  ((H.surge ht hx j).2 _ (wet_ne hx i).symm).safe.mono (by omega)

lemma surge_cargo :
    s.cargo P l k (s.surge t x) = Matrix.fromRows 0 (s.tide P t p l x) := by
  ext (i|i) j
  · exact (H.surge_port ht hx (k := 0) j i.1).zero (H.chart _) (H.frame _)
      (show -(i.2.val:ℤ)-1 < _ by omega)
  · exact H.surge_cf ht hx i j

lemma surge_low (j : Fin p) :
    s.line.Low (s.surge t x j) x (-p) :=
  ((H.surge ht hx j).step (step_polar (ht.coord x hx) (ht.frame x hx) _) (by omega)).low.mono
    (by have := j.rev.isLt; omega)

lemma cast_surge_low (ha : Seal t P x p q C a) (j : Fin p) :
    PoleBounds s.line P q (a * s.surge t x j) := by
  refine ⟨fun i => ?_,fun y hy => ?_⟩
  · simpa using (ha.low.port i).mul (H.surge_port ht hx (k := 0) j i)
  obtain rfl|hne := eq_or_ne x y
  · exact ((ha.at_x (ht.glass hx)).mul (H.surge_low ht hx j)).mono (by omega)
  · exact (ha.low.away y hy).mul ((H.surge ht hx j).2 y hne.symm).safe

lemma cast_surge_cf (ha : Seal t P x p q C a) (i j : Fin p) :
    t.C x i.val (a * s.surge t x j) = (1 : Matrix (Fin p) (Fin p) ℂ) i j := by
  have g := ht.glass hx
  have hl := H.surge_low ht hx j
  have h := (ha.near.mul hl).zero g.focus g.frame (i := i.val) (by omega)
  rw [sub_mul,map_sub,sub_eq_zero] at h
  have hd : delta t.height x ^ p = mono t.height x 1 p := by rw [mono,mul_one,zpow_natCast]
  rw [h,hd,cf_eq,ls_mul g.focus g.frame (step_mono g.focus bare_frame _).mero hl.mero,
    ls_mono g.focus bare_frame,HahnSeries.coeff_single_mul,one_mul,← cf_eq,
    (H.surge ht hx j).cf_neg g.focus g.frame (by omega), Matrix.one_apply]
  apply if_congr _ rfl rfl
  rw [Fin.val_rev]
  omega

variable [Fintype ι] [DecidableEq ι]

lemma cast_tide (ha : Seal t P x p q C a) (hn : q ≤ n) (hm : m+q ≤ l) :
    s.extra P t p m n x * imprint P a m n l k * Matrix.fromRows 0 (s.tide P t p l x) =
      Matrix.fromRows 0 1 := by
  rw [Matrix.mul_assoc,← H.surge_cargo ht hx,
    H.imprint_cargo ha.low.port (H.surge_port ht hx) hm]
  exact H.extra_cargo ht hx (fun j => (H.cast_surge_low ht hx ha j).mono hn)
    (H.cast_surge_cf ht hx ha)

lemma cast_graph (ha : Seal t P x p q C a) (hn : k+q ≤ n) (hm : m+q ≤ l) :
    s.extra P t p m n x * imprint P a m n l k * s.graph P l k = 0 := by
  rw [Matrix.mul_assoc, ← H.cargo_graph,
    H.imprint_cargo ha.low.port (fun j => (H.column_low j).port) hm,
    H.extra_cargo ht hx (fun j => ha.low.mul (H.column_low j) hn) (A := 0) ?_]
  · ext (i|i) j <;> rfl
  · intro i j
    have g := ht.glass hx
    exact ((ha.at_x g).mul ((H.column_low j).away x (wet_ne hx))).zero g.focus g.frame (by omega)

end Sound

open Matrix

variable [Fintype ι] [DecidableEq ι]

omit [CompactSpace S] [IsSurface S] in
lemma factor {α : Type} {N : Matrix α (Raw ι l k) ℂ}
    (h : N * s.graph P l k = 0) :
    N = N.toCols₂ * s.obst P l k := by
  rw [← fromCols_toCols N, Seed.graph, fromCols_mul_fromRows, Matrix.mul_one] at h
  rw [Seed.obst, mul_fromCols, Matrix.mul_one, Matrix.mul_neg,
    ← eq_neg_of_add_eq_zero_left h,fromCols_toCols]

omit [CompactSpace S] [DecidableEq ι] in
lemma factor_tide {N : Matrix ((ι × Fin m) ⊕ Fin p) (Raw ι l k) ℂ}
    (h : N * fromRows 0 (s.tide P t p l x) = fromRows 0 1) :
    N.toCols₂ * s.tide P t p l x = fromRows 0 1 := by
  rwa [← fromCols_toCols N,fromCols_mul_fromRows,Matrix.mul_zero,zero_add] at h

omit [CompactSpace S] [IsSurface S] in
lemma factor_extra {B : Matrix (Raw ι m n) (Fin p) ℂ}
    (h : s.extra P t p m n x * B = fromRows 0 1) :
    s.jets P t p n x * B.toRows₁ = 1 := by
  rw [Seed.extra, fromRows_mul, fromRows_ext_iff] at h
  have h := h.2
  rwa [← fromRows_toRows B,fromCols_mul_fromRows,Matrix.zero_mul,add_zero] at h

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeromorphicJets
