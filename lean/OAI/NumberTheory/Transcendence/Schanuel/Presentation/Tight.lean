module

public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.RowSpace
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Volume
public import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Unitary
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Motion
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Scale

/-!
# Tight presentation resources

The teleportation budget grows like Euclidean distance from
hub to a farthest site, times log dimension, plus a controlled error.
-/

@[expose] public noncomputable section

open Function Filter Matrix OAI.NumberTheory.Transcendence.Tensor
open scoped Topology Matrix.Norms.L2Operator Kronecker
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Schanuel.Presentation

open ThermalPrice TensorBound
open scoped ComplexConjugate
variable {X Y Z I A B : Type} {a b : ℝ}

namespace TensorBound

def far (m : PortLayout) (h : ℝ) : ℝ := Real.sqrt (h^2 + m.rad^2)

lemma far_mono {m n : PortLayout} (k : m.rad ≤ n.rad) (h : ℝ) : far m h ≤ far n h := by
  unfold far
  have := m.rad_nonneg
  gcongr

lemma le_far (m : PortLayout) (h : ℝ) : h ≤ far m h :=
  Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))

lemma tends_far (m : PortLayout) : Tendsto (fun h => far m h - h) atTop (𝓝 0) :=
  Side.tends_sq _

lemma tp_mul [Fintype X] [Fintype Y] [Fintype Z]
    {M : Matrix X Y ℂ} {N : Matrix Y Z ℂ}
    {L : Layout Plane X} {K : Layout Plane Y} {J : Layout Plane Z}
    (h : TP (L.prod K) (vec M) a) (k : TP (K.prod J) (vec N) b) :
    TP (L.prod J) (vec (M * N)) (a+b) :=
  ((h.tmul k).pull (M := (L.prod J).prod K)
    (f := fun p => ((p.1.1,p.2), p.2, p.1.2))
    (fun _ _ _ r => ⟨⟨r.1.1,r.2⟩, r.2, r.1.2⟩)).contract

end TensorBound

namespace Gen

/-- Conjugate resource. -/
@[implicit_reducible] def shadow (g : Gen X) : Gen X where
  portLayout := g.portLayout
  mat := g.mat.map conj
  surj v := by
    obtain ⟨u,hu⟩ := g.surj (conj ∘ v)
    refine ⟨conj ∘ u, funext fun x => ?_⟩
    simpa [mulVec, dotProduct] using congrArg conj (congrFun hu x)

@[simp] lemma shadow_shadow (g : Gen X) : g.shadow.shadow = g := by
  cases g
  simp [shadow, Matrix.map_map]
  ext; simp

lemma shadow_prod (g : Gen X) (k : Gen Y) :
    (g.prod k).shadow = g.shadow.prod k.shadow := by
  unfold shadow prod
  congr 1
  ext; exact map_mul conj _ _

variable [Fintype X] [Fintype Y]

/-- A tight resource, with an additive allowance a (in nats·distance units). -/
structure Thread (g : Gen X) (a : ℝ) : Prop where
  nonneg : 0 ≤ a
  fresh : OrthonormalRows g.mat
  tp (s : Side) {h : ℝ} (hh : 0 < h) :
    TP (g.portLayout.scene (s.hub h) X) (vec g.mat)
      (far g.portLayout h * bits X + a / Real.log 2)

variable {g : Gen X}

lemma Thread.mono (t : g.Thread a) (h : a ≤ b) : g.Thread b :=
  ⟨t.nonneg.trans h,t.fresh,fun s _ hh => (t.tp s hh).mono (by gcongr)⟩

lemma thread_empty [IsEmpty X] (g : Gen X) : g.Thread 0 :=
  ⟨le_rfl,OrthonormalRows.empty,fun _ _ _ => (TP.zero _ _).congr (fun x => isEmptyElim x.1)⟩

lemma Thread.shadow (t : g.Thread a) : g.shadow.Thread a := by
  refine ⟨t.nonneg,?_,fun s _ hh => tp_hom (t.tp s hh) conj⟩
  rw [fresh_iff]
  ext x y
  simpa [Gen.shadow, Matrix.mul_apply, Matrix.one_apply] using
    congrArg conj (congr_fun (congr_fun t.fresh.eq x) y)

lemma thread_pulse [Nonempty X] [DecidableEq X] (net : Layout ℝ X) :
    (pulse net).Thread 0 := by
  refine ⟨le_rfl,OrthonormalRows.one,fun s h _ => ?_⟩
  let g := pulse net
  rw [zero_div, add_zero]
  have d y (hy : y ∈ net.supp) : dist (s.hub h) (wall y) ≤ far g.portLayout h := by
    rw [Side.dist_hub_wall, ← sq_abs y]
    unfold far
    gcongr
    exact g.portLayout.le_rad ((g.portLayout.mem_sites y).mpr (.inr hy))
  exact (tp_motion_le net (fun _ => s.hub h) wall d).pull (f := id)
    (fun _ _ _ r => ⟨(Layout.rel_map ..).mpr (fun _ e => by simp [r.1 e.symm]), r.2⟩)

lemma Thread.prod {k : Gen Y} (t : g.Thread a) (u : k.Thread b) :
    (g.prod k).Thread (a+b) := by
  have nn := add_nonneg t.nonneg u.nonneg
  rcases isEmpty_or_nonempty X with _|_
  · exact (thread_empty _).mono nn
  rcases isEmpty_or_nonempty Y with _|_
  · exact (thread_empty _).mono nn
  refine ⟨nn,t.fresh.kron u.fresh,fun s h hh => ?_⟩
  have c := tp_kron (t.tp s hh) (u.tp s hh)
  rw [PortLayout.scene]
  change TP ((Layout.atom _ _).prod (g.portLayout.prod k.portLayout).bank) _ _
  rw [PortLayout.prod_bank]
  refine TP.mono (c.pull (f := id)
    (fun _ _ _ r => ⟨⟨fun e => congrArg Prod.fst (r.1 e),
      fun e => congrArg Prod.snd (r.1 e)⟩, r.2⟩)) ?_

  rw [add_add_add_comm, add_div, bits_prod, mul_add]
  exact add_le_add_left (add_le_add
    (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_prod_l ..) h) (bits_nonneg X))
    (mul_le_mul_of_nonneg_right (far_mono (PortLayout.rad_prod_r ..) h) (bits_nonneg Y))) _

lemma Thread.push (t : g.Thread a) {U : Matrix Y X ℂ}
    (hu : OrthonormalRows U) (e : Fintype.card Y = Fintype.card X) :
    (g.push U hu.surj).Thread a := by
  refine ⟨t.nonneg,hu.mul t.fresh,fun s h hh => ?_⟩
  rw [bits_eq, e, ← bits_eq]
  exact (tp_mul (tp_site _ U) (t.tp s hh)).mono (zero_add _).le

lemma Thread.rows (t : g.Thread a) (f : Y → X) (hf : Injective f)
    (e : Fintype.card Y = Fintype.card X) :
    (g.rows f hf).Thread a := by
  refine ⟨t.nonneg,t.fresh.rows hf,fun s h hh => ?_⟩
  rw [bits_eq, e, ← bits_eq]
  exact (t.tp s hh).pull (M := g.portLayout.scene (s.hub h) Y) (f := fun x => (f x.1,x.2))
    (fun _ _ _ r => ⟨fun he => congrArg f (r.1 he),r.2⟩)
