module

public import OAI.NumberTheory.Transcendence.Curves.Cover.Defs
public import OAI.NumberTheory.Transcendence.Arith.Galois

/-!
# Trace kit

Abstract arithmetic paths interface used in the finite-cover package of measurement.
In particular, it records the path-dependence needed to read the finite packets
and their periods at the Gauss point (paper 1 §B, §N, §V, §T). The kit
ultimately used comes from the profinite fundamental groupoid of the base,
but this interface lets consumers avoid its dependencies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MeasureET

open Curves


/-- A geometric point of the base line. -/
structure TracePt (L : Line ℚ) where
  Ω : Type
  [field : Field Ω]
  [charZero : CharZero Ω]
  [closed : IsAlgClosed Ω]
  x : Ω
  ok : Polynomial.aeval x L.d ≠ 0

attribute [instance] TracePt.field TracePt.charZero TracePt.closed

namespace TracePt

variable {L : Line ℚ} {a : ℚ}

abbrev rat (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosed Ω] (ha : L.d.eval a ≠ 0) :
    TracePt L where
  Ω := Ω
  x := a
  ok := by
    rw [← eq_ratCast (algebraMap ℚ Ω), Polynomial.aeval_algebraMap_apply]
    simpa

/-- Morphism of geometric points over the base, in ring direction. -/
@[ext] structure Hom (y z : TracePt L) where
  f : y.Ω →+* z.Ω
  map_x : f y.x = z.x

instance (y z : TracePt L) : CoeFun (y.Hom z) (fun _ => y.Ω → z.Ω) := ⟨fun h => h.f⟩

def Hom.id (y : TracePt L) : y.Hom y := ⟨.id _, rfl⟩
def Hom.comp {y z w : TracePt L} (j : z.Hom w) (i : y.Hom z) : y.Hom w :=
  ⟨j.f.comp i.f, by rw [RingHom.comp_apply, i.map_x, j.map_x]⟩

def gal (ha : L.d.eval a ≠ 0) (σ : GQ) : (rat qbar ha).Hom (rat qbar ha) :=
  ⟨σ.toRingEquiv.toRingHom, map_ratCast _ a⟩

abbrev Root (y : TracePt L) (n : ℕ) := {v : y.Ω // v ^ n = y.x}

abbrev Fiber (y : TracePt L) (A : Cover L) := A.Fiber (algebraMap ℚ y.Ω) y.x

end TracePt

/-- Traces of arithmetic paths from a base point `a` over Q,
including how they transport radicals. In use, the line omits zero. -/
structure TraceKit (L : Line ℚ) (a : ℚ) where
  ha : L.d.eval a ≠ 0
  /-- To be the profinite group of arithmetic loops. -/
  Γ : Type 1
  [group : Group Γ]
  [top : TopologicalSpace Γ]
  [isTopGroup : IsTopologicalGroup Γ]
  [compact : CompactSpace Γ]
  gal : Γ →* GQ
  continuous_gal : Continuous gal
  sectionGal : GQ →* Γ
  gal_sectionGal (σ : GQ) : gal (sectionGal σ) = σ
  rootAct (n : ℕ) [NeZero n] : Γ →* Equiv.Perm ((TracePt.rat qbar ha).Root n)
  locallyConstant_rootAct (n : ℕ) [NeZero n] : IsLocallyConstant (rootAct n)
  /-- Paths from the base point. -/
  Arrow : TracePt L → Type 1
  nonempty (y) : Nonempty (Arrow y)
  /-- Precompose with a loop. -/
  pre {y} : Arrow y → Γ → Arrow y
  pre_one {y} (g : Arrow y) : pre g 1 = g
  pre_mul {y} (g : Arrow y) (s t : Γ) : pre g (s*t) = pre (pre g s) t
  bijective_pre {y} (g : Arrow y) : Function.Bijective (pre g)
  /-- Change endpoint (including the action of field automorphisms). -/
  changePt {y z} : y.Hom z → Arrow y → Arrow z
  change_id {y} (g : Arrow y) : changePt (.id _) g = g
  change_comp {y z w} (i : y.Hom z) (j : z.Hom w) (g : Arrow y) :
    changePt (j.comp i) g = changePt j (changePt i g)
  change_pre {y z} (i : y.Hom z) (g : Arrow y) (s) :
    changePt i (pre g s) = pre (changePt i g) s
  /-- Embedding of algebraic numbers determined by a path. -/
  inc {y} : Arrow y → qbar →+* y.Ω
  inc_pre {y} (g : Arrow y) (s) (t : qbar) : inc (pre g s) t = inc g (gal s t)
  inc_change {y z} (i : y.Hom z) (g : Arrow y) (t : qbar) :
    inc (changePt i g) t = i (inc g t)
  /-- Transport a root of X along a path. -/
  root {y} (g : Arrow y) (n : ℕ) [NeZero n] : ((TracePt.rat qbar ha).Root n) ≃ y.Root n
  root_pre {y} (g : Arrow y) (s) (n) [NeZero n] (t) :
    root (pre g s) n t = root g n (rootAct n s t)
  root_change {y z} (i : y.Hom z) (g : Arrow y) (n) [NeZero n] (t) :
    (root (changePt i g) n t).val = i (root g n t)
  root_mul {y} (g : Arrow y) (n) [NeZero n] (s : qbar) (hs : s ^ n = 1)
      (t u) (hu : u.val = s * t.val) :
    (root g n u).val = inc g s * (root g n t).val
  root_pow {y} (g : Arrow y) (m n) [NeZero m] [NeZero n] (k) (h : n = m * k)
      (t : (TracePt.rat qbar ha).Root n) (u : (TracePt.rat qbar ha).Root m) (hu : u.val = t.val ^ k) :
    (root g m u).val = (root g n t).val ^ k
  /-- Constant path. -/
  start : Arrow (TracePt.rat qbar ha)
  inc_start (t : qbar) : inc start t = t
  root_start (n) [NeZero n] (t) : root start n t = t
  change_start (σ) : changePt (TracePt.gal ha σ) start = pre start (sectionGal σ)

namespace TraceKit

attribute [instance] group top isTopGroup compact nonempty
attribute [simp] pre_one change_id inc_start root_start gal_sectionGal

variable {L : Line ℚ} {a : ℚ} (K : TraceKit L a)

abbrev base := TracePt.rat qbar K.ha
abbrev Root := K.base.Root

theorem rootAct_sectionGal (σ : GQ) (n) [NeZero n] (t) :
    (K.rootAct n (K.sectionGal σ) t).val = σ t.val := by
  have := K.root_change (TracePt.gal _ σ) K.start n t
  rwa [change_start, root_pre, root_start, root_start] at this

theorem rootAct_mul (r : K.Γ) (n) [NeZero n] (s : qbar) (hs : s ^ n = 1)
    (t u) (hu : u.val = s * t.val) :
    (K.rootAct n r u).val = K.gal r s * (K.rootAct n r t).val := by
  have := K.root_mul (K.pre K.start r) n s hs t u hu
  rwa [root_pre, root_pre, root_start, root_start, inc_pre, inc_start] at this

theorem bijective_change {y z : TracePt L} (i : y.Hom z) : Function.Bijective (K.changePt i) := by
  obtain ⟨g⟩ := K.nonempty y
  have h : Function.Bijective (K.changePt i ∘ K.pre g) := by
    simp_rw [Function.comp_def, change_pre]
    exact K.bijective_pre _
  exact ((K.bijective_pre _).of_comp_iff _).mp h

/-- Realization of a finite Γ-set by an algebraic cover. -/
structure SheetTrace {I : Type} (act : K.Γ →* Equiv.Perm I) (A : Cover L) where
  atPath {y} (g : K.Arrow y) : I ≃ y.Fiber A
  pre {y} (g : K.Arrow y) (s : K.Γ) (u : I) :
    atPath (K.pre g s) u = atPath g (act s u)
  changePt {y z : TracePt L} (i : y.Hom z) (g : K.Arrow y) (u : I) (t : A) :
    (atPath (K.changePt i g) u).val t = i ((atPath g u).val t)
  realize_end (f : I → I) (hf : ∀ s u, f (act s u) = act s (f u)) :
    ∃ m : A →ₐ[L.R] A, ∀ y (g : K.Arrow y) u,
      Cover.pull m (atPath g u).val = (atPath g (f u)).val

end TraceKit

end OAI.NumberTheory.Transcendence.MeasureET
