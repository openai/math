module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Bin.Localize

/-!
## The lattice of finite-charge cut germs

We use an unquotiented ultraproduct. The upper band threshold
(zero) is optimal at the lower cut; the charge of a cut is the
corresponding regret divided by Kt. The tangent lattice consists
of cut sequences with finite limiting charge and bounded register
depth.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

section Limits

omit [FlagTheory.{u}] in
lemma tendsto_avg {J : Type*} [Fintype J] {B : Type*} {u : Filter B} {f : J → B → ℝ} {a : J → ℝ}
    (h : ∀ i, Tendsto (f i) u (𝓝 (a i))) :
    Tendsto (fun b => 𝔼 i, f i b) u (𝓝 (𝔼 i, a i)) := by
  simp only [Finset.expect]
  exact (tendsto_finsetSum _ (fun i _ => h i)).const_mul _

variable {B : Type*} {u : Ultrafilter B} {f g k : B → ℝ} {a b : ℝ}
omit [FlagTheory.{u}]

lemma converges_bounded (h : ∀ᶠ x in (u : Filter B), a ≤ f x ∧ f x ≤ b) :
    ∃ z, Tendsto f u (𝓝 z) := by
  obtain ⟨z,-,hz⟩ := isCompact_Icc (a := a) (b := b) |>.ultrafilter_le_nhds (u.map f)
    (le_principal_iff.mpr h)
  exact ⟨_,hz⟩

lemma converges_between (hl : Tendsto g u (𝓝 a)) (hr : Tendsto k u (𝓝 b))
    (h : ∀ x, g x ≤ f x ∧ f x ≤ k x) :
    ∃ z, Tendsto f u (𝓝 z) := by
  obtain ⟨a',ha⟩ := exists_lt a
  obtain ⟨b',hb⟩ := exists_gt b
  refine converges_bounded (a := a') (b := b') ?_
  filter_upwards [hl.eventually (le_mem_nhds ha), hr.eventually (ge_mem_nhds hb)]
    with x l r using ⟨l.trans (h x).1, (h x).2.trans r⟩

lemma ultr_eq {l : Filter B} [l.NeBot]
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (h : ∀ x, f x = g x) :
    a = b := tendsto_nhds_unique (hf.congr h) hg

end Limits

namespace Bin
variable (b : Bin D)

def m (l : Option ι) (x : L) : ℝ := b.X.μ l x - b.X.μ l b.I.fst

@[simp] lemma m_fst (l) : b.m l b.I.fst = 0 := sub_self _

lemma m_mono (l) : Monotone (b.m l) :=
  fun _ _ h => sub_le_sub_right ((b.X.strict _).monotone h) _

lemma m_nn (l) {x} (hx : x ∈ b.I) : 0 ≤ b.m l x :=
  sub_nonneg.mpr ((b.X.strict _).monotone hx.1)

lemma m_root : b.m none b.I.snd = 1 := b.norm

lemma btotal_le : b.I.d b.X.game.b ≤ 1 :=
  b.band.upper_zero.trans_eq b.norm

lemma btotal_ge : 1 - K p * b.t ^ 4 ≤ b.I.d b.X.game.b := by
  refine le_trans ?_ b.band.lower
  rw [b.norm, mul_one, mul_neg, sub_eq_neg_add]
  exact add_one_le_exp _

lemma value_le : b.X.game.value b.I ≤ 1 :=
  b.X.game.value_le b.I b.norm.le b.btotal_le

def g (x : L) := b.X.game.obj 0 x - b.X.game.obj 0 b.I.fst

lemma g_eq (x) : b.g x = b.m none x - 𝔼 i, b.m (some i) x := by
  simp [g, m, Game.obj, Lab.game_a, Lab.game_b, Finset.expect_sub_distrib]
  ring

def charge (x : L) := b.g x / (K p * b.t)

lemma charge_sub : Submod b.charge := by
  intro x y
  unfold charge g
  rw [← add_div, ← add_div, sub_add_sub_comm, sub_add_sub_comm (b.X.game.obj _ x)]
  exact div_le_div_of_nonneg_right (sub_le_sub_right (b.X.game.obj_sub 0 x y) _)
    (mul_pos (K_pos p) b.pos).le

lemma charge_nn {x} (hx : x ∈ b.I) : 0 ≤ b.charge x :=
  div_nonneg (sub_nonneg.mpr (b.band.high.le hx)) (mul_pos (K_pos p) b.pos).le

@[simp] lemma charge_fst : b.charge b.I.fst = 0 := by simp [charge, g]

lemma charge_snd : b.charge b.I.snd ≤ b.t ^ 3 := by
  rw [charge, div_le_iff₀ (mul_pos (K_pos p) b.pos)]
  change b.I.d (b.X.game.obj 0) ≤ _
  rw [Game.d_obj, mul_zero, exp_zero, one_mul, b.norm]
  linarith [b.btotal_ge]

end Bin

namespace Frame
variable (r : Frame D)

abbrev u : Filter (Bin D) := r.ultra

lemma lim_left : Tendsto (fun b => b.charge b.I.fst) r.u (𝓝 0) :=
  tendsto_const_nhds.congr (fun b => b.charge_fst.symm)

lemma lim_right : Tendsto (fun b => b.charge b.I.snd) r.u (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun b => b.charge_nn b.I.snd_mem) (fun b => b.charge_snd)
  simpa using r.lim.pow 3

@[ext] structure Tan where
  val : Bin D → L
  mem (b) : val b ∈ b.I
  depth : ∀ᶠ n in atTop, ∀ b, val b ∈ D.box (b.j n)
  finite : ∃ z, Tendsto (fun b => b.charge (val b)) r.u (𝓝 z)

def h (x : r.Tan) := limUnder r.u (fun b => b.charge (x.val b))

lemma lim_h (x : r.Tan) : Tendsto (fun b => b.charge (x.val b)) r.u (𝓝 (r.h x)) :=
  tendsto_nhds_limUnder x.finite

namespace Tan
variable {r}

lemma inj : Function.Injective (@Tan.val _ _ _ _ _ _ _ r) := fun _ _ h => Tan.ext h

instance : PartialOrder r.Tan := PartialOrder.lift val inj

lemma le_iff {x y : r.Tan} : x ≤ y ↔ ∀ b, x.val b ≤ y.val b := Iff.rfl

instance : Min r.Tan where
  min x y := {
    val := x.val ⊓ y.val
    mem b := b.I.inf_mem (x.mem b) (y.mem b)
    depth := by
      filter_upwards [x.depth, y.depth] with n hx hy b
      exact (D.box _).inf_mem (hx b) (hy b)
    finite := by
      refine converges_between (tendsto_const_nhds (x := 0)) ((r.lim_h x).add (r.lim_h y))
        (fun b => ⟨b.charge_nn (b.I.inf_mem (x.mem b) (y.mem b)), ?_⟩)
      exact le_of_add_le_of_nonneg_left (b.charge_sub ..)
        (b.charge_nn (b.I.sup_mem (x.mem b) (y.mem b)))
  }

instance : Max r.Tan where
  max x y := {
    val := x.val ⊔ y.val
    mem b := b.I.sup_mem (x.mem b) (y.mem b)
    depth := by
      filter_upwards [x.depth, y.depth] with n hx hy b
      exact (D.box _).sup_mem (hx b) (hy b)
    finite := by
      refine converges_between (tendsto_const_nhds (x := 0)) ((r.lim_h x).add (r.lim_h y))
        (fun b => ⟨b.charge_nn (b.I.sup_mem (x.mem b) (y.mem b)), ?_⟩)
      exact le_of_add_le_of_nonneg_right (b.charge_sub ..)
        (b.charge_nn (b.I.inf_mem (x.mem b) (y.mem b)))
  }

instance : Lattice r.Tan :=
  Function.Injective.lattice val inj Iff.rfl Iff.rfl (fun _ _ => rfl) (fun _ _ => rfl)

instance : IsModularLattice r.Tan :=
  ⟨fun {_} y {_} h b => (sup_inf_assoc_of_le (y.val b) (h b)).le⟩

instance : BoundedOrder r.Tan where
  bot := ⟨fun b => b.I.fst, fun b => b.I.fst_mem,
    .of_forall (fun n b => b.left n), _, r.lim_left⟩
  top := ⟨fun b => b.I.snd, fun b => b.I.snd_mem,
    .of_forall (fun n b => b.right n), _, r.lim_right⟩
  bot_le x b := (x.mem b).1
  le_top x b := (x.mem b).2

@[simp] lemma val_inf (x y : r.Tan) (b) : (x ⊓ y).val b = x.val b ⊓ y.val b := rfl
@[simp] lemma val_sup (x y : r.Tan) (b) : (x ⊔ y).val b = x.val b ⊔ y.val b := rfl
@[simp] lemma val_bot (b) : (⊥ : r.Tan).val b = b.I.fst := rfl
@[simp] lemma val_top (b) : (⊤ : r.Tan).val b = b.I.snd := rfl

end Tan

lemma h_nn (x) : 0 ≤ r.h x :=
  ge_of_tendsto' (r.lim_h x) (fun b => b.charge_nn (x.mem b))

@[simp] lemma h_bot : r.h ⊥ = 0 := r.lim_left.limUnder_eq
@[simp] lemma h_top : r.h ⊤ = 0 := r.lim_right.limUnder_eq

lemma h_sub : Submod r.h := fun x y =>
  le_of_tendsto_of_tendsto' ((r.lim_h _).add (r.lim_h _)) ((r.lim_h _).add (r.lim_h _))
    fun b => b.charge_sub (x.val b) (y.val b)

lemma lim_g (x : r.Tan) : Tendsto (fun b => b.g (x.val b)) r.u (𝓝 0) := by
  have h := (r.lim_h x).mul (r.lim.const_mul (K p))
  rw [mul_zero, mul_zero] at h
  exact h.congr fun b => div_mul_cancel₀ _ (mul_pos (K_pos p) b.pos).ne'

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
