module

public import OAI.NumberTheory.ShaAV.SF.Jets.MatrixKit
public import OAI.NumberTheory.ShaFiniteness.Arch.Control
public import OAI.NumberTheory.ShaFiniteness.Op.Inverse
public import OAI.NumberTheory.ShaFiniteness.Op.PortCoeff

/- Modified from ShaFiniteness.Arch.Frame; see also credits in ShaFiniteness. -/

@[expose] public section
noncomputable section

open OAI.NumberTheory.RankCircuits NSA Pas

namespace OAI.NumberTheory.ShaFiniteness.Arch
open Jets

variable {u : ParamV}

structure FrameV (D : ActDataV u) (d : ℕ) where
  point : D.S ⟶ᵢ fixed (u.Grid d)
  raw : Op D.S D.K Gate

variable {D : ActDataV u} {d : ℕ}

namespace FrameV

variable (F : FrameV D d) (g : u.Grid d → Gate)

structure Valid (c : ℝ) : Prop where
  nonneg : 0 ≤ c
  unit : IsUnit F.raw
  pure : F.raw.Pure
  int : F.raw.Integral
  bdd : F.raw.Bdd (D.n * std c)

def gates : D.S ⟶ᵢ fixed Gate := ★[p := F.point](g ∘ p)

def bend : Op D.S D.K Gate := Op.control (F.gates g)

def test := F.bend g⁻¹ * F.raw * F.bend g

lemma bend_supported {s : Set Gate} (h : ∀ q, g q ∈ s) :
    (F.bend g).Supported s := by
  unfold bend gates
  rw [Op.supported_control_iff]
  generalize F.point = p
  standardize
  exact fun _ => h _

lemma bend_unit : IsUnit (F.bend g) := Op.unit_control _

lemma bend_cost : (F.bend g).cost D.n = 0 := Op.cost_control ..

lemma bend_inverse : Ring.inverse (F.bend g) = F.bend g⁻¹ := by
  rw [bend, Op.inverse_control, bend]
  congr 1
  unfold gates
  generalize F.point = p
  standardize; rfl

lemma bend_commute (p : IPred D.S) : Commute (F.bend g) (Op.mask p) :=
  Op.control_mask_commute _ _

lemma coeff_test (x y : D.S) (a : Hy Gate) :
    (F.test g).coeff x y a =
    F.raw.coeff x y ((F.gates g⁻¹ x)⁻¹ * (a * (F.gates g y)⁻¹)) := by
  rw [test,bend,bend,Op.coeff_mul_control,Op.coeff_control_mul]

lemma bend_good [NeZero d] : (F.bend g).Good D.n := by
  apply (Op.binary_control _).good
  exact ⟨_, Set.finite_range g, F.bend_supported g (Set.mem_range_self (f := g))⟩

lemma bend_twoWay [NeZero d] : TwoWay D.n (F.bend g) :=
  ⟨F.bend_unit g, (F.bend_good g).rat, by rw [bend_inverse]; exact (F.bend_good _).rat⟩

namespace Valid

variable {F} {c : ℝ} (h : F.Valid c)
include h

private lemma aux : F.raw.Good D.n ∧ F.raw.cost D.n ≤ c := by
  apply h.bdd.good h.pure.supp h.int _ h.nonneg
  rw [mul_comm, mul_div_cancel_right₀ _ (Op.cast_pos D.large).ne']
  exact HasSt.of_std _

lemma good : F.raw.Good D.n := h.aux.1

lemma cost : F.raw.cost D.n ≤ c := h.aux.2

lemma test_supported {H : Subgroup Gate} {g : u.Grid d → Gate}
    (hg : ∀ q, g q ∈ H) : (F.test g).Supported H := by
  have hi : (F.bend g⁻¹).Supported H := F.bend_supported _ fun q => H.inv_mem (hg q)
  exact (hi.mul_subgroup (h.pure.supported_subgroup H)).mul_subgroup (F.bend_supported _ hg)

variable [NeZero d]

lemma test_good : (F.test g).Good D.n :=
  ((F.bend_good _).mul h.good).mul (F.bend_good g)

lemma test_cost : (F.test g).cost D.n ≤ c := by
  refine (((F.bend_good _).mul h.good).cost_mul_le (F.bend_good g)).trans ?_
  rw [bend_cost, add_zero]
  refine ((F.bend_good _).cost_mul_le h.good).trans ?_
  rw [bend_cost, zero_add]
  exact h.cost

lemma eligible {H : Subgroup Gate} {g : u.Grid d → Gate}
    (hg : ∀ q, g q ∈ H) : Eligible D.n H (F.test g) where
  unit := ((F.bend_unit _).mul h.unit).mul (F.bend_unit g)
  rat := (h.test_good g).rat
  supp := h.test_supported hg
  inv_supp := (h.test_supported hg).inverse
  factor := ⟨_,_,_, F.bend_twoWay _, F.bend_twoWay _, h.good.rat, h.pure, h.unit, rfl⟩

end Valid

variable (J : ArchKitV D.arena) {j k : ℕˢ}

@[internal] def readPoint {S : Obj.{0}} (p : HP S (HCoordV u d j)) : S ⟶ᵢ fixed (u.Grid d) :=
  ★(fun i => (p.get i).1)

def tor (p : HP D.S (HCoordV u d j)) (t : u.Γ) : FrameV D d where
  point := readPoint p
  raw := Op.inflate p (J.torOp d j t)

def formal (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (axis : Fin u.dim) : FrameV D d where
  point := readPoint (hpSub p hpFst)
  raw := Op.inflate p (J.formalOp d j k axis)

variable [NeZero d]

lemma inflate_twist (p : HP D.S (HCoordV u d j)) (hp : F.point = readPoint p) :
    Op.inflate p (twistV u d j g) = F.bend g := by
  rw [bend, gates, twistV, Op.inflate_control]
  congr 1
  standardize with hp
  rw [hp]
  rfl

lemma tor_eq (p : HP D.S (HCoordV u d j)) (t : u.Γ) :
    Op.inflate p (J.torTest d j t g) = (tor J p t).test g := by
  rw [ArchKitV.torTest, Op.inflate_mul, Op.inflate_mul,
    inflate_twist (tor J p t) _ _ rfl, inflate_twist (tor J p t) _ _ rfl]
  rfl

lemma formal_eq (p : HP D.S (HCoordV u d j ×ᵢ HFin k)) (axis : Fin u.dim) :
    Op.inflate p (J.formalTest d j k axis g) = (formal J p axis).test g := by
  rw [ArchKitV.formalTest, Op.inflate_mul, Op.inflate_mul, ← Op.inflate_subport,
    ← Op.inflate_subport, inflate_twist (formal J p axis) _ _ rfl,
    inflate_twist (formal J p axis) _ _ rfl]
  rfl

end FrameV
end OAI.NumberTheory.ShaFiniteness.Arch
