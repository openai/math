module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.DeckMark
public import OAI.NumberTheory.Langlands.Harmonic.KernelE
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Powers.PowersKernel
import OAI.NumberTheory.Langlands.Hyper.SplitProof

/-!
# Divisor class detection on the quotient
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift Hyper

variable {k : Type} [Field k] [Points k] {G : Ground}

variable {H : Harmonic G.K} {A : Album k G H}
  {P Q R : Permission G.Z}

open Harmonic PTensor CompactlySupported
variable {d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ} {d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ}

/-- Transverse naturality of kernels via geometry
(as opposed to via weights as in `Powers.PowersKernel`). -/
lemma Plays.natural_of_recital (p : A.Plays d₀ d) (r : ∀ P, Recital (p.prepared P)) :
    H.NaturalKernel G d := by
  have := p.divisor
  have := p.omega
  let N : Cutoff := ⟨2,le_rfl⟩
  constructor
  intro P Q f l x h
  -- For a class in top, identify it there, pull back and identify again.
  apply ((r P).kernel N _ _).mpr
  exact (A.moveH_c₁ N f (p.prepared Q).good _ _).symm.trans
    ((congrArg (A.moveH N f) (((r Q).kernel N l x).mp h)).trans
      (p.move_play N f x))

namespace Dance

open LinearAlgebra.Langlands

variable {Γ Δ : Type} [Group Γ] [Group Δ]
  (r : A.Dance P Γ) (s : A.Dance Q Δ)

variable (N : Cutoff) (E : Twist Γ)

variable [G.DivPull] [HaveOmega k]

section

variable (p : A.Powers d₀)

local notation "M" => H.palette G.Pt P N
local notation "T" => Trial.complex (A.trial P)

variable (x : r.Bg N E 2)

def bar : TwistBy E ((H.B N P.n).gr.piece 2) :=
  (TwistBy.twistEquiv E _ x.val).codRestrict _ ((r.base N).homog_slice E x)

local notation "l" => r.send E (r.sigma N E x)
local notation "seq" => p.trio.downE r E

lemma tied (X) (y : (seq).fiber l X) (v) :
    (y.val.1.down • r.bar N E x v,y.val.2 v) ∈ (M).tie T (r.up X) := by
  change (T).p _ _ = (M).σ _
  rw [map_smul]
  exact congrArg ULift.down (DFunLike.congr_fun y.prop v)

set_option backward.isDefEq.respectTransparency.types false in
def note (X) : (seq).fiber l X →ₗ[ℂ] TwistBy E ((M).tie T (r.up X)) where
  toFun y := ((y.val.1.down • r.bar N E x).prod y.val.2).codRestrict _
    (r.tied N E p x X y)
  map_add' y z := LinearMap.ext fun v => Subtype.ext
    (Prod.ext (add_smul y.val.1.down z.val.1.down (r.bar N E x v)) rfl)
  map_smul' c y := LinearMap.ext fun v => Subtype.ext
    (Prod.ext (mul_smul c y.val.1.down (r.bar N E x v)) rfl)

def mat (X) : (seq).fiber l X →ₗ[ℂ] (r.W N E).obj X :=
  TwistBy.post ((M).knot T (r.up X)) ∘ₗ r.note N E p x X

lemma mat_nat {X Y} (u : X ⟶ Y) (y) :
    (r.W N E).res u (r.mat N E p x Y y) =
      r.mat N E p x X ((seq).fiberRes l u y) := by
  refine LinearMap.ext fun v => ?_
  let g := r.deck.tag u
  exact (M).bridge_knot T (fiber N (r.hop u))
    (r.note N E p x Y y (v.comp (E.act g)))
    (r.note N E p x X ((seq).fiberRes l u y) v)
    (by
      change H.pullB (le_refl N) (r.sub g) (y.val.1.down • leftSlice (v.comp (E.act g)) x.val) = _
      rw [map_smul]
      exact congrArg (y.val.1.down • ·) ((r.base N).pull_slice E x g v))
    rfl

lemma mat_high (X y) :
    ((r.W N E).dg X).Homog 1 (r.mat N E p x X y) :=
  (TwistBy.homog E _ _ _).mpr fun v => (M).homog_knot T _ (r.note N E p x X y v)

def witness : (seq).Comparison l ((p.gradeTwo N).entryE r E) (r.bgCycle N E 2 x) where
  h := r.mat N E p x
  natural := r.mat_nat N E p x
  homog := r.mat_high N E p x
  dh X y := LinearMap.ext fun v =>
    ((M).d_knot T _ (r.note N E p x X y v)).trans
      (congrArg Neg.neg (map_smul ((A.score N P).sections.app (r.up X)) y.val.1.down _))
  kernel X y := LinearMap.ext fun v =>
    (M).ker_knot T _ (r.note N E p x X ((seq).fiberIn l X y) v)
      (y v) (zero_smul ℂ _) rfl

lemma mark_sigma (w : Whole (A.D P).J) :
    r.mark N E p (r.sigma N E x) = r.bgClass N E w 2 x :=
  (r.witness N E p x).formula.trans (r.bgClass_eq ..).symm

end

variable (p : A.Plays d₀ d)

lemma c₁_of_kernel (v : r.Div E) (y : r.Out E 2)
    (h : H.KernelE d v.val y.val) :
    r.c₁ N E p.toPowers v = r.swing N E p 2 y := by
  obtain ⟨x,rfl⟩ := (r.quotient N E p.presented 2).surjective y
  rw [swing_present, ← r.mark_sigma N E p.toPowers x]
  change r.mark N E _ (r.ch E v) = _
  rw [← sub_eq_zero,← map_sub]
  refine r.mark_zero _ _ _ _ (fun l => ?_)
  rw [p.cures_eq]
  exact ((p.prepared P).match_iff N (r.bar N E x l) (v.val l)).mpr
    (by have t := h l; rw [present_slice] at t; exact t)

omit [G.DivPull] [HaveOmega k] in
include p in
lemma out_of_kernel (v : r.Div E) (y)
    (h : H.KernelE d v.val y) : y ∈ r.Out E 2 := by
  let := p.nt
  have := splitResult
  exact KernelE.invariant p.trace h (fun g => r.φ g)
    (fun g => Complexif.map (G.divPull (r.φ g))) E.act
    (fun g => (p.natural_of_recital p.recital).kernelPull (r.φ g))
    v.prop

variable [SplitResult]

lemma kernel_res_iff (v : r.Div E) (y : r.Out E 2) :
    H.KernelE d v.val y.val ↔
      r.res N E (r.c₁ N E p.toPowers v) = r.res N E (r.swing N E p 2 y) := by
  rw [res_eq_iff]
  simp_rw [hear_c₁,hear_swing]
  exact forall_congr' fun _ => (p.recital P).kernel N _ _

lemma kernel_iff (v : r.Div E) (y : r.Out E 2) :
    H.KernelE d v.val y.val ↔
      r.c₁ N E p.toPowers v = r.swing N E p 2 y :=
  ⟨r.c₁_of_kernel N E p v y,
   fun h => (r.kernel_res_iff N E p v y).mpr (congrArg _ h)⟩

lemma detect (v : r.Div E) (y : r.Out E 2) :
    r.res N E (r.c₁ N E p.toPowers v) = r.res N E (r.swing N E p 2 y) ↔
      r.c₁ N E p.toPowers v = r.swing N E p 2 y :=
  (r.kernel_res_iff N E p v y).symm.trans (r.kernel_iff ..)

lemma res_zero_iff (v : r.Div E) :
    r.res N E (r.c₁ N E p.toPowers v) = 0 ↔ r.c₁ N E p.toPowers v = 0 := by
  simpa only [map_zero] using r.detect N E p v 0

open Schatten

lemma c₁_up_iff (v : r.Div E) :
    r.res N E (r.c₁ N E p.toPowers v) ∈ r.upstairsTop N E 2 ↔
      ∀ l j, IsTraceClass (graphOp H (P.edgeC G.Pt j (v.val l))) := by
  rw [res_top_iff]
  simp_rw [hear_c₁]
  exact forall_congr' fun _ => (p.recital P).top N _

lemma res_c₁_top (v : r.Div E) :
    r.res N E (r.c₁ N E p.toPowers v) ∈ r.upstairsTop N E 2 ↔
      r.c₁ N E p.toPowers v ∈ r.top N E 2 := by
  constructor
  · rw [r.c₁_up_iff N E p v, ← H.exists_kernelE_iff d p.trace]
    rintro ⟨y,h⟩
    rw [r.c₁_of_kernel N E p v ⟨y,r.out_of_kernel E p v y h⟩ h]
    exact r.swing_top ..
  · exact Internal.Upper.pull_top _ r.incl.lifts

lemma c₁_top (v : r.Div E) :
    r.c₁ N E p.toPowers v ∈ r.top N E 2 ↔
      ∀ l j, IsTraceClass (graphOp H (P.edgeC G.Pt j (v.val l))) :=
  (r.res_c₁_top N E p v).symm.trans (r.c₁_up_iff N E p v)

end Dance
end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
