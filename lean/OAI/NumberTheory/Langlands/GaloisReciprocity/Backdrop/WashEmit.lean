module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Wash
public import OAI.NumberTheory.Langlands.GaloisReciprocity.KilnAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop.Emit
public import OAI.NumberTheory.Langlands.FundamentalCurve.SourceAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.PostKernel
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic
import OAI.NumberTheory.Langlands.Profile.Jordan.JordanOps

/-!
# Peeling emitted sections by washing

Template: connecting the intrinsic estimate with a peeler from the kiln.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop

open scoped Ac Topology
open ArithmeticIntersections Arith FundamentalCurve WireSys Seat Filter Wash

private theorem cylJP (R : Arith) [R.NeutralTensor]
    {X : R.N} (p : R.wires.pred X) (Y : R.N) :
    R.wires.ten.cyl Y p = R.genTensor.cyl (X := R.ofN X) (R.ofN Y) p := by
  erw [wires_cyl, genTensor_cyl]
  rfl

private theorem lcylJP (R : Arith) [R.NeutralTensor]
    (X : R.N) {Y : R.N} (p : R.wires.pred Y) :
    R.wires.ten.lcyl X p = R.genTensor.lcyl (Y := R.ofN Y) (R.ofN X) p := by
  erw [wires_lcyl, genTensor_lcyl]
  rfl

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {c : Backdrop T} {A : T.Atlas} [A.Valid]
    {d e : ℝ} (hd : 0 ≤ d) (he : 0 ≤ e) {C : B.R.N}

private theorem dust_eq (M : (c.seat A).Seam d e) (F : Profile c.sky.G)
    (z : (c.seat A).Ecut (B.R.ofN C) d) (w : (c.seat A).Ecut (B.R.ofN C) e) :
    dust B.R.wires (L := A.wire hd) (R := A.wire he) (X := C)
      (M.multiplier F) M.D M.N z.ofDual w.ofDual / M.m = M.defect F z w := by
  simp only [dust, TensorPP.rect, TensorPP.cyl13, TensorPP.cyl12, cylJP, lcylJP]
  rfl

variable [LevelSourceAPI] [B.Valid] [T.Valid] [SecondCountableTopology T.K]

private theorem kernel_mem (c : Backdrop T) (A : T.Atlas) [A.Valid] (F : Profile c.sky.G) :
    T.D.sub.mem (X := A.wire hd) ((c.seat A).l.kernel d F) := by
  have h : (c.seat A).l.kernel d F = A.label.kernel d (F.pull c.q.proj) :=
    A.labelValid.kernel_post A.tapeValid _ c.q.proj_surjective d F
  rw [h]
  exact A.isTape.mem_kernel hd _

private theorem diagonal_mem {M : (c.seat A).Seam d e} (hm : M.Valid) :
    T.D.sub.mem (X := A.wire hd ⊗ₒ A.wire he) M.D := by
  let L : T.Level := .full
  exact (L.mem_iff_core (Y := A.wire hd ⊗ₒ A.wire he) _).mpr
    (L.sample_action.core_clear (B.R.neutral_ofN _) hm.clear)

omit [B.R.NeutralTensor] in
private theorem rank_n [A.Unit] {M : (c.seat A).Seam d e} (hm : M.Valid) : rk M.N = M.m := by
  have h := (A.isTape.lie c.q).source_good
  have hle : M.B.mass ≤ e := by rw [hm.mass]; exact sub_le_self _ hm.pos.le
  calc
    rk M.N = A.tape.mult * (e - M.B.mass) := h.rk_ker_of_le hle
    _ = M.m := by rw [hm.mass, sub_sub_cancel, A.mult, one_mul]

private theorem ash_le {M : (c.seat A).Seam d e} (hm : M.Valid) (F : Profile c.sky.G) :
    ash B.R.wires (L := A.wire hd) (R := A.wire he)
      (M.multiplier F) M.D M.N / M.m ≤ M.leak F 0 := by
  have h0 : (c.seat A).l.kernel e 0 = ⊤ :=
    (A.isTape.lie c.q).source_good.ker_zero he
  rw [ash, ← TensorPP.rect_top, ← TensorPP.top_rect, wires_rect, wires_rect,
    Seam.leak, h0]
  apply div_le_div_of_nonneg_right _ hm.pos.le
  exact gap_anti_right (sup_le_sup le_rfl (Sb.tensor_mono le_top le_rfl)) _

variable [GammaAPI] [ActiveAPI] [HaveTiltTrick] [ChargeTensorAPI] [A.Unit]

theorem peelsSections_of_kilned {P : (c.seat A).Peeler}
    (hk : c.Kilned A P) (hp : P.Valid) : c.PeelsSections A P := by
  constructor
  intro x y hxy C Y d e he' F hF
  have hed : e ≤ d := sub_nonneg.mp (F.mass_nonneg.trans hF)
  have he : 0 ≤ e := he'.le
  have hd : 0 ≤ d := he.trans hed
  obtain ⟨f, hfire, hf, hf'⟩ := hk he' hed
  have hw := hp he' hed
  let M := P.seam d e
  let S (i) : T.unary.pred (A.wire hd) :=
    ⟨(M i).multiplier F, kernel_mem hd c A _⟩
  let D (i) : T.unary.pred (A.wire hd ⊗ₒ A.wire he) :=
    ⟨(M i).D, diagonal_mem hd he (hw.seam i)⟩
  let N (i) : T.unary.pred (A.wire he) :=
    ⟨(M i).N, kernel_mem he c A _⟩
  let z : T.unary.pred (A.wire hd ⊗ₒ C) :=
    ⟨(c.emit A x y Y d).ofDual, mem_emit _ _ hd _⟩
  let w : T.unary.pred (A.wire he ⊗ₒ C) :=
    ⟨(c.emit A x y Y e).ofDual, mem_emit _ _ he _⟩
  let j := T.axis x
  have hz : j z = A.Γ y hd Y :=
    (T.enter_incl x z).symm.trans (enter_emit _ _ hxy hd _)
  have hew : j w = A.Γ y he Y :=
    (T.enter_incl x w).symm.trans (enter_emit _ _ hxy he _)

  have hpos : ∀ i, 0 < (M i).m := fun i => (hw.seam i).pos
  have hr : ∀ i, rk (j (N i)) = (M i).m := by
    intro i
    rw [j.rk_app, ← T.D.sub.incl.rk_app]
    exact rank_n (hw.seam i)
  have hdis : ∀ i, A.kernel y he (f i) ⊓ j (N i) = ⊥ := by
    intro i
    rw [show j (N i) = _ from (T.enter_incl x (N i)).symm]
    exact (hfire i).disjoint x y hxy
  have hD : ∀ i, A.Γ y hd (A.kernel y he (f i)) = j (D i) :=
    fun i => ((hfire i).sections x y hxy).trans (T.enter_incl x (D i))
  have ha : Tendsto (fun i => ash (T.prod Bool) (j (S i)) (j (D i)) (j (N i)) / (M i).m)
      atTop (𝓝 0) := by
    have hl := hw.leak hF (H := 0) (by simpa using he') Profile.Jordan.zero
    refine squeeze_zero (fun i => div_nonneg (gap_nonneg ..) (hpos i).le) ?_ hl
    intro i
    rw [ash_app, ← ash_app T.D.sub.incl]
    exact ash_le hd he (hw.seam i) F

  have h := wash A y hd he Y _ f _ _ _ hpos hr (fun _ => T.axis_const hxy.symm _)
    hdis hD hf hf' ha
  unfold Peeler.Carries
  refine h.congr (fun i => ?_)
  rw [← hz, ← hew, dust_app, ← dust_app T.D.sub.incl]
  exact dust_eq hd he (M i) F (c.emit A x y Y d) (c.emit A x y Y e)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Backdrop
