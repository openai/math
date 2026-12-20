module

public import OAI.NumberTheory.ShaFiniteness.Thermal.Tangent.Rank

/-!
## The fresh probe inside the tangent lattice

Probe cuts have zero charge. More generally restricting *inside*
any older tangent interval they pull back all ranks in proportion
to their length.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Thermal
open OAI.NumberTheory.HeckeWeil.AR Real Filter
open scoped Topology BigOperators

universe u
variable {p : Param} {ι : Type} [Fintype ι] [FlagTheory.{u}] {L : Type u} [RankLat L]
  {D : Input p ι L}

namespace Bin
variable (b : Bin D) (n : ℕ) {U : L}

/-- Gate the probe cut to the bin. -/
def gate (U : L) := b.I.res (D.copy (b.j n) U)

lemma gate_mem (U : L) : b.gate n U ∈ b.I := b.I.res_mem _

@[simp] lemma gate_bot : b.gate n ⊥ = b.I.fst := by simp [gate]
@[simp] lemma gate_top : b.gate n ⊤ = b.I.snd := by simp [gate]

lemma gate_mono : Monotone (b.gate n) :=
  b.I.res_mono.comp (D.copy _).toOrderIso.monotone

lemma gate_box (hu : U ∈ D.base) {k} (h : n < k) : b.gate n U ∈ D.box (b.j k) :=
  (D.box _).sup_mem (b.left _) ((D.box _).inf_mem
    (D.single_box (b.inc h) (D.copy_on_base hu _)) (b.right _))

lemma disjoint : Disjoint (Set.Iio (b.j n)) {b.j n} := by simp

lemma factor (l) {I : Seg L} (hl : I.fst ∈ D.box (b.j n)) (hr : I.snd ∈ D.box (b.j n))
    (hu : U ∈ D.base) :
    b.X.μ l (I.res (D.copy (b.j n) U)) - b.X.μ l I.fst = I.d (b.X.μ l) * len U := by
  rw [← (D.copy (b.j n)).len_eq U]
  exact mass_res D.S (b.disjoint n) (b.supp n l) hl hr
    (D.copy_on_base hu _) (b.X.cap l) (α_ne p l)

lemma m_gate (hu : U ∈ D.base) (l) :
    b.m l (b.gate n U) = b.m l b.I.snd * len U :=
  b.factor n l (b.left n) (b.right n) hu

lemma charge_gate (hu : U ∈ D.base) :
    b.charge (b.gate n U) = b.charge b.I.snd * len U := by
  simp only [charge, g_eq, b.m_gate n hu, ← Finset.expect_mul, ← sub_mul]
  rw [mul_div_right_comm]

end Bin

namespace Frame
variable (r : Frame D) (n : ℕ) {U V : L}

lemma lim_gate (hu : U ∈ D.base) :
    Tendsto (fun b => b.charge (b.gate n U)) r.u (𝓝 0) := by
  simp_rw [Bin.charge_gate _ n hu]
  simpa using r.lim_right.mul_const (len U)

end Frame

namespace Input
variable (D)

omit [Fintype ι]

def hull (U : L) := sInf {V | V ∈ D.base ∧ U ≤ V}

lemma hull_mem (U) : D.hull U ∈ D.base :=
  D.base.sInfClosed' (fun _ h => h.1)

lemma hull_eq {U} (hu : U ∈ D.base) : D.hull U = U :=
  le_antisymm (sInf_le (show _ ∈ {V | V ∈ D.base ∧ U ≤ V} from ⟨hu,le_rfl⟩))
    (le_sInf fun _ h => h.2)

lemma hull_mono : Monotone D.hull := fun _ _ h =>
  sInf_le_sInf fun _ hv => ⟨hv.1, h.trans hv.2⟩

end Input

namespace Frame
variable (r : Frame D) (n : ℕ) {U V : L}

/-- Lift probe cuts into the bin; on cuts outside the probe use their upper hull. -/
def gate (U : L) : r.Tan where
  val b := b.gate n (D.hull U)
  mem b := b.gate_mem ..
  depth := (eventually_gt_atTop n).mono fun _ h b => b.gate_box n (D.hull_mem U) h
  finite := ⟨_, r.lim_gate n (D.hull_mem U)⟩

lemma val_gate (hu : U ∈ D.base) (b) : (r.gate n U).val b = b.gate n U :=
  congrArg (b.gate n) (D.hull_eq hu)

lemma gate_mono : Monotone (r.gate n) :=
  fun _ _ h b => b.gate_mono n (D.hull_mono h)

@[simp] lemma gate_bot : r.gate n ⊥ = ⊥ := by
  ext; rw [r.val_gate n D.base.bot_mem, Bin.gate_bot, Tan.val_bot]

@[simp] lemma gate_top : r.gate n ⊤ = ⊤ := by
  ext; rw [r.val_gate n D.base.top_mem, Bin.gate_top, Tan.val_top]

@[simp] lemma h_gate (U) : r.h (r.gate n U) = 0 :=
  (r.lim_gate n (D.hull_mem U)).limUnder_eq

lemma ν_gate (l) (hu : U ∈ D.base) :
    r.ν l (r.gate n U) = r.ν l ⊤ * len U := by
  refine ultr_eq (r.lim_ν _ _) ((r.lim_ν _ _).mul_const _) fun b => ?_
  rw [r.val_gate n hu, b.m_gate n hu, Tan.val_top]

/-- The segment is supported strictly before the probe register. -/
def Early (I : Seg r.Tan) := ∀ b,
  (r.raw I b).fst ∈ D.box (b.j n) ∧ (r.raw I b).snd ∈ D.box (b.j n)

lemma eventually_early (I : Seg r.Tan) : ∀ᶠ n in atTop, r.Early n I :=
  (I.fst.depth.and I.snd.depth).mono fun _ h b => ⟨h.1 b, h.2 b⟩

lemma val_res_gate (I : Seg r.Tan) (hu : U ∈ D.base) (b) :
    (I.res (r.gate n U)).val b = (r.raw I b).res (D.copy (b.j n) U) := by
  change (r.raw I b).res ((r.gate n U).val b) = _
  rw [r.val_gate n hu, Bin.gate, Seg.res_res (r.raw_le I b)]

variable {r n} {I : Seg r.Tan}

lemma Early.ν_res (e : r.Early n I) (l) (hu : U ∈ D.base) :
    r.ν l (I.res (r.gate n U)) - r.ν l I.fst = I.d (r.ν l) * len U := by
  refine ultr_eq ((r.lim_ν _ _).sub (r.lim_ν _ _)) ((r.lim_inc _ _).mul_const _) fun b => ?_
  rw [r.val_res_gate n I hu, Bin.m, Bin.m, sub_sub_sub_cancel_right]
  exact b.factor n l (e b).1 (e b).2 hu

lemma Early.sup (e : r.Early n I) (hu : U ∈ D.base) (hv : V ∈ D.base) :
    I.res (r.gate n (U ⊔ V)) = I.res (r.gate n U) ⊔ I.res (r.gate n V) := by
  ext b
  rw [r.val_res_gate n I (D.base.sup_mem hu hv), Tan.val_sup,
    r.val_res_gate n I hu, r.val_res_gate n I hv, OrderIso.map_sup]
  exact res_probe_sup D.S (b.disjoint n) (e b).2 (D.copy_on_base hu _) (D.copy_on_base hv _)

lemma Early.gap (e : r.Early n I) (l) (hu : U ∈ D.base) (hv : V ∈ D.base) :
    (r.ν l).gap (I.res (r.gate n U)) (I.res (r.gate n V)) = I.d (r.ν l) * gap U V := by
  rw [Val.gap_eq_sup, ← e.sup hu hv, gap_eq_sup, mul_sub, ← e.ν_res l (D.base.sup_mem hu hv),
    ← e.ν_res l hv, sub_sub_sub_cancel_right]

lemma Early.d1 (e : r.Early n I) (l) (hu : U ∈ D.base) (hv : V ∈ D.base) :
    (r.ν l).d1 (I.res (r.gate n U)) (I.res (r.gate n V)) = I.d (r.ν l) * d1 U V := by
  rw [Val.d1_eq, e.gap l hu hv, e.gap l hv hu, d1_eq, mul_add]

end Frame
end OAI.NumberTheory.ShaFiniteness.Thermal
