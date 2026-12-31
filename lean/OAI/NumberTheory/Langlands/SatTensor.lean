module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ArithTensor

/-!
# Saturation and degree on rectangles and crosses
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

theorem Sb.ker_tensor_proj {C : Ac} [Abel C] [SemTensor C] [TensorRightExact C]
    {X Y : C} (U : Sb X) (V : Sb Y) :
    (U.proj ⊗ₐ V.proj).ker = U.tensor ⊤ ⊔ (⊤ : Sb X).tensor V := by
  have k₁ : (X ◁ₐ V.proj).ker = (⊤ : Sb X).tensor V :=
    ((top_tensor ..).trans ((tLeft_rightExact X).sub_eq_ker_proj V)).symm
  have k₂ : (U.proj ▷ₐ V.quot).ker = U.tensor ⊤ :=
    ((tensor_top ..).trans ((tRight_rightExact V.quot).sub_eq_ker_proj U)).symm
  have h : (X ◁ₐ V.proj).push (U.tensor ⊤) = U.tensor ⊤ := by
    rw [Sb.push_tensor, Mor.aid_push, Mor.push_top, V.proj_epic.range]
  rw [← wl_seq_wr, Mor.ker_seq, k₂, ← h, Mor.pull_push, k₁]

end OAI.NumberTheory.Langlands

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith

open scoped Ac

variable {R : Arith}

theorem monic_tensor {X X' Y Y' : R.C} [IsBundle X] [IsBundle Y']
    {f : Mor X X'} {g : Mor Y Y'} (hf : f.Monic) (hg : g.Monic) :
    (f ⊗ₐ g).Monic := by
  rw [← wl_seq_wr]
  exact ((R.exact_left X).map_monic hg).seq ((R.exact_right Y').map_monic hf)

theorem isBundle_quot_inf {X : R.C} (U V : Sb X)
    (hu : IsBundle U.quot) (hv : IsBundle V.quot) :
    IsBundle (U ⊓ V).quot := by
  simpa only [bip.ker_lift, Sb.ker_proj] using R.isBundle_quot_ker (bip.lift U.proj V.proj)

theorem isBundle_quot_cross {X Y : R.C} (U : Sb X) (V : Sb Y)
    (hu : IsBundle U.quot) (hv : IsBundle V.quot) :
    IsBundle (U.tensor ⊤ ⊔ (⊤ : Sb X).tensor V).quot := by
  rw [← Sb.ker_tensor_proj]
  exact R.isBundle_quot_ker _

theorem isBundle_quot_tensor {X Y : R.C} [IsBundle X] [IsBundle Y] (U : Sb X) (V : Sb Y)
    (hu : IsBundle U.quot) (hv : IsBundle V.quot) :
    IsBundle (U.tensor V).quot := by
  rw [U.tensor_eq_inf_of_monic V ((R.exact_right V.quot).map_monic U.incl_monic),
    (R.exact_right Y).sub_eq_ker_proj, (R.exact_left X).sub_eq_ker_proj]
  apply isBundle_quot_inf
  · let : IsBundle (tRight Y U.quot) := inferInstanceAs (IsBundle (U.quot ⊗ₒ Y))
    exact R.isBundle_quot_ker _
  · let : IsBundle (tLeft X V.quot) := inferInstanceAs (IsBundle (X ⊗ₒ V.quot))
    exact R.isBundle_quot_ker _

theorem deg_sb_tensor {X Y : R.C} [IsBundle X] [IsBundle Y] (U : Sb X) (V : Sb Y) :
    R.deg (U.tensor V).obj = R.rk U.obj * R.deg V.obj + R.deg U.obj * R.rk V.obj := by
  rw [Sb.tensor, R.deg_range_of_monic (monic_tensor U.incl_monic V.incl_monic), R.deg_tensor]

namespace Bundle

variable {A B : R.Bundle} {X : A.Cut} {Y : B.Cut}

theorem IsSat.tensor {U : Sb A.obj} {V : Sb B.obj} (hx : A.IsSat X U) (hy : B.IsSat Y V) :
    (A.tensor B).IsSat (X.tensor Y) (U.tensor V) :=
  ⟨by rw [fiber_tensor, hx.1, hy.1], isBundle_quot_tensor U V hx.2 hy.2⟩

theorem IsSat.cross {U : Sb A.obj} {V : Sb B.obj} (hx : A.IsSat X U) (hy : B.IsSat Y V) :
    (A.tensor B).IsSat (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y)
      (U.tensor ⊤ ⊔ (⊤ : Sb A.obj).tensor V) :=
  ⟨by rw [fiber_sup, fiber_tensor, fiber_tensor, fiber_top, fiber_top, hx.1, hy.1],
    isBundle_quot_cross U V hx.2 hy.2⟩

variable (hx : A.Rational X) (hy : B.Rational Y)
include hx hy

theorem Rational.sat_tensor :
    (A.tensor B).sat (X.tensor Y) = (A.sat X).tensor (B.sat Y) :=
  (hx.isSat.tensor hy.isSat).sat_eq

theorem Rational.cross :
    (A.tensor B).Rational (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) :=
  (hx.isSat.cross hy.isSat).rational

theorem Rational.sat_cross :
    (A.tensor B).sat (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) =
      (A.sat X).tensor ⊤ ⊔ (⊤ : Sb A.obj).tensor (B.sat Y) :=
  (hx.isSat.cross hy.isSat).sat_eq

theorem d_tensor :
    (A.tensor B).d (X.tensor Y) = A.d X * ↑(R.rank Y.obj) + B.d Y * ↑(R.rank X.obj) := by
  rw [(hx.tensor hy).d_eq, hx.d_eq, hy.d_eq, hx.sat_tensor hy, deg_sb_tensor,
    ← rank_fiber, ← rank_fiber, hx.fiber_sat, hy.fiber_sat, mul_comm, add_comm,
    EReal.coe_add,
    EReal.coe_mul, EReal.coe_mul]

theorem d_cross :
    (A.tensor B).d (X.tensor ⊤ ⊔ (⊤ : A.Cut).tensor Y) +
      (A.tensor B).d (X.tensor Y) =
      (A.tensor B).d (X.tensor ⊤) + (A.tensor B).d ((⊤ : A.Cut).tensor Y) := by
  rw [(hx.cross hy).d_eq, (hx.tensor hy).d_eq,
    (hx.tensor B.rational_top).d_eq, (A.rational_top.tensor hy).d_eq,
    hx.sat_cross hy, hx.sat_tensor hy, hx.sat_tensor B.rational_top,
    A.rational_top.sat_tensor hy, sat_top, sat_top, ← EReal.coe_add, ← EReal.coe_add]
  have := hy.isSat.2
  rw [Sb.tensor_eq_inf_of_monic (A.sat X) (B.sat Y)
    ((R.exact_right _).map_monic (A.sat X).incl_monic),
    ← Sb.tensor_top, ← Sb.top_tensor, R.deg_sup_add_deg_inf]

end Bundle
end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
