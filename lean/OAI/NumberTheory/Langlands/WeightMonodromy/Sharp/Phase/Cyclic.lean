module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Sharp.Pitch
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sharp.Witness.Blunt
public import OAI.NumberTheory.Langlands.WDOps
public import OAI.NumberTheory.Langlands.FRep.OpenKer
import OAI.NumberTheory.Langlands.WD.PureOps
import OAI.NumberTheory.Langlands.WeilRepresentationWeights
import OAI.NumberTheory.Langlands.RootsBasic

/-!
# Sharpness by cyclic shift with phase
-/

@[expose] public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Sharp

noncomputable section

open Filter Topology WeilDegree

variable {k : Type} [Field k] {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]
variable {n m : ℕ}

namespace Phase

variable (r : Phase k W n m)

def op (g : W) : Module.End k (ZMod n → k) where
  toFun x i := r.c g i * x (i + deg g)
  map_add' _ _ := funext fun _ => mul_add ..
  map_smul' a _ := funext fun _ => mul_left_comm _ a _

lemma op_apply (g) (x) (i) : r.op g x i = r.c g i * x (i + deg g) := rfl

lemma op_one {g} (hc : ∀ i, r.c g i = 1) (hd : (deg g : ZMod n) = 0) : r.op g = 1 :=
  LinearMap.ext fun x => funext fun i => by rw [op_apply, hc, hd, add_zero, one_mul]; rfl

variable [NeZero n]

def rep : FRep k W := FRep.of (W := ZMod n → k) {
  toFun := r.op
  map_one' := r.op_one r.trivial.self_of_nhds (by simp)
  map_mul' g h := LinearMap.ext fun x => funext fun i => by
    rw [Module.End.mul_apply, op_apply, op_apply, op_apply, mul, deg_mul, Int.cast_add,
      add_assoc, mul_assoc]
}

lemma dim : r.rep.dim = n := by
  change Module.finrank k (ZMod n → k) = _
  rw [Module.finrank_fintype_fun_eq_card, ZMod.card]

lemma ok : r.rep.OpenKer := by
  have h : ∀ᶠ g : W in 𝓝 1, deg g = 0 := (isOpen_inertia W).mem_nhds (inertia W).one_mem
  exact FRep.openKer_iff_eventually.mpr ((r.trivial.and h).mono fun g hg =>
    r.op_one hg.1 (by rw [hg.2, Int.cast_zero]))

lemma turn : r.rep.ρ (frob W ^ n) = 1 := by
  have hc (j : ℕ) (i) : r.c (frob W ^ j) i = 1 := by
    induction j with
    | zero => rw [pow_zero]; exact r.trivial.self_of_nhds i
    | succ j ih => rw [pow_succ, mul, frob_one, ih, one_mul]
  exact r.op_one (hc n) (by simp)

variable [CharZero k]

def pair : WD k W := WD.ofZero r.rep r.ok

lemma distinct (g) (hd : deg g = 0) (hg : r.c g 0 ≠ 1) :
    ¬ r.pair.Iso (blank k W n m).pair := by
  rintro ⟨e⟩
  let b := blank k W n m
  let x : r.pair := fun _ => 1
  have h : b.pair.r.ρ g = 1 := b.op_one (fun _ => rfl) (by simp [hd])
  have he : r.pair.r.ρ g x = x := by
    apply e.toLinearEquiv.injective
    change e _ = e x
    rw [e.intertwine, h, Module.End.one_apply]
  have hi : r.c g 0 * 1 = 1 :=
    congrArg (fun y : ZMod n → k => y 0) he
  rw [mul_one] at hi
  exact hg hi

variable [IsAlgClosed k]

lemma pure : r.pair.Pure 0 := by
  have hg : deg (frob W ^ n) ≠ 0 := by simp [NeZero.ne n]
  refine WD.pureFor_ofZero.mpr ((FRep.weighs_iff r.ok hg).mpr ?_)
  have : r.rep.roots (frob W ^ n) = r.rep.roots 1 := by
    simp [FRep.roots, FRep.charpoly, turn]
  rw [this, FRep.roots_one_group, mul_zero, zero_div, Real.rpow_zero]
  intro x hx
  rw [(Multiset.mem_replicate.mp hx).2]
  exact Scale.one _

lemma sharp (h : Modulus n m) (hr : ∃ g, deg g = 0 ∧ r.c g 0 ≠ 1) : Witness k W n := by
  let b := blank k W n m
  obtain ⟨w, hd, hw⟩ := hr
  refine ⟨r.pair, b.pair, r.pure, b.pure, r.dim, b.dim, rfl, rfl, r.turn, b.turn,
    ?_, r.distinct w hd hw⟩
  intro g hg hn
  obtain ⟨u, hu, hc⟩ := r.rescale h g (deg g).toNat (by omega) (by omega)
  refine ⟨LinearEquiv.piCongrRight (fun i => LinearEquiv.smulOfNeZero k k _ (hu i)),
    fun x => funext fun i => ?_⟩
  change u i * (r.c g i * (show ZMod n → k from x) (i + deg g)) =
    1 * (u (i + deg g) * (show ZMod n → k from x) (i + deg g))
  rw [← mul_assoc, ← hc, one_mul, ← Int.cast_natCast, Int.toNat_of_nonneg hg.le]
