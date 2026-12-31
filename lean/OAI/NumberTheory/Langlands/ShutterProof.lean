module

public import OAI.NumberTheory.Langlands.FundamentalCurve.AJ.Shutter
import OAI.NumberTheory.Langlands.FundamentalCurve.SceneWire
import OAI.NumberTheory.Langlands.RankPP.RankLip
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DarkDegree
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Saturation
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.CapacityBasic

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BundleMap
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.FormTransport
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
public import OAI.NumberTheory.Langlands.AF.SubVia

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GenForm

/-! # Shutter formula -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.AJ

open Filter ArithmeticIntersections Arith Tower Vertical
open scoped Ac Topology
variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
    {ι : Type} [Finite ι] {y : ι} {L : T.Level}
    {X Y : B.R.N}

-- Allow using both w.val (e.g. via w.property) and NNReal.toReal w
attribute [local instance_reducible] NNReal.toReal


namespace Shutter

public theorem complete_of_le {R : Arith} [R.Coherent] {X : R.C} {u v : Sb X} {w : ℝ}
    (h : u ≤ v) (hr : R.rk v.obj = R.rk u.obj) (hu : R.capacity w u.obj = R.chi w u.obj) :
    R.capacity w v.obj = R.chi w v.obj := by
  have e : ShortExactA (Sb.ofLE h) (Sb.ofLE h).range.proj :=
    ⟨Sb.ofLE_monic _, Mor.exact_range _, Sb.proj_epic _⟩
  have r := R.rk_exact e
  have : IsTorsion (Sb.ofLE h).range.quot := (R.rk_eq_zero).mp (by linarith)
  refine le_antisymm ((R.capacity_short w e).trans ?_) (R.chi_le_capacity ..)
  rw [hu,R.capacity_torsion, chi, chi, R.deg_exact e, hr]
  linarith

public theorem sup_capacity {R : Arith} [R.Coherent] {u : R.UnitForm} (hu : u ≤ 0)
    (D : R.Bundle) {x : D.Cut} (hx : D.Rational x) {w : ℝ}
    (hc : R.capacity w (D.dark u).obj = R.chi w (D.dark u).obj) :
    R.capacity w (D.dark u ⊔ D.sat x).obj =
    R.capacity w (D.dark u).obj - u.deg * rk x := by
  have hr : R.rk (D.dark u ⊔ D.sat x).obj = R.rk (D.dark u).obj := by
    rw [D.rk_dark hu]
    rw [← D.fiber_top_iff_rk,D.fiber_sup,D.fiber_dark hu,top_sup_eq]
  rw [complete_of_le le_sup_left hr hc,hc,chi,chi,hr]
  have r : R.rk (D.sat x).obj = rk x := by
    rw [← D.rank_fiber, hx.fiber_sat]
    rfl
  have d := R.deg_sup_add_deg_inf (D.dark u) (D.sat x)
  rw [← D.eclipse_sat hu _ hx.isSat.2,Form.deg_eclipse hu,r] at d
  linarith

variable (i : Side y) (f : Profile L.K) {S : Scene y L .loss} (hs : S.Good)
open _root_.MeasureTheory

omit [B.R.NeutralTensor] [Finite ι] in section

public theorem val :
    (shutter L i f).pat.val i = -(f.pull L.proj).toFun := by
  simp only [shutter, Label.loss, ite_true]
  rfl

public theorem loss :
    (shutter L i f).pat.loss i = f.pull L.proj := by
  ext z
  rw [Pattern.loss_apply, val, Pi.neg_apply, neg_neg, sup_eq_left]
  exact (f.pull L.proj).nonneg z

public theorem zero_val {j} (h : j ≠ i) : (shutter L i f).pat.val j = 0 := by
  simp only [shutter, Label.loss, ite_eq_right h]
  funext z
  exact neg_zero

public theorem zero_loss {j} (h : j ≠ i) : (shutter L i f).pat.loss j = 0 := by
  ext z
  rw [Pattern.loss_apply, zero_val i f h,Pi.zero_apply,neg_zero,sup_idem]
  rfl

end

include hs in
public theorem degree :
    (S.line (shutter L i f)).deg = -f.mass := by
  rw [hs.lines.weight, Pattern.weight, finsum_eq_single _ i]
  · simp only [val, Pi.neg_apply, integral_neg]
    exact congrArg Neg.neg (f.mass_pull _ L.proj_surjective)
  · intro j h
    simp only [zero_val i f h, Pi.zero_apply, integral_zero]

include hs in
public theorem nonpos : S.line (shutter L i f) ≤ 0 := by
  rw [← hs.lines.zero,hs.lines.le_iff]
  exact fun j => Eventually.of_forall ((shutter L i f).negative (by simp) j)

public theorem mass (X : B.R.N) :
    (T.prod ι).mass X = S.R.rk (S.bundle X).obj := by
  rw [WireSys.mass, ← S.top_seen,S.rk_seen]
  rw [Sb.rk_top]
  exact Bundle.rank_eq_rk _

section
variable [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveVertical]
  {A : T.Atlas} [A.Valid] {w : NNReal}

private theorem zero_kernel (j : Side y) : A.kernel j.val w.property 0 = ⊤ := by
  have a := A.verticalLaws j.val
  have b := a.ready (w := w) (f := 0) (Profile.mass_zero.trans_le w.coe_nonneg)
  rw [← a.kernel]
  have e := b.rk_kernel
  rw [← Profile.mass, Profile.mass_zero, sub_zero, ← b.mass] at e
  exact eq_of_le_of_rk_ge le_top (le_of_eq e.symm)

attribute [local instance] sideFin in
private theorem mask_eq :
    mask A w.property (shutter L i f).pat.loss =
      A.kernel i.val w.property (f.pull L.proj) := by
  rw [mask]
  apply le_antisymm
  · rw [← loss i f]
    exact Finset.inf_le (Finset.mem_univ i)
  · apply Finset.le_inf
    intro j _
    by_cases h : j = i
    · rw [h,loss]
    · rw [zero_loss i f h,zero_kernel]
      exact le_top

variable [A.Unit] {q : Looking A S} (g : Receives A S q)

variable {r : ι} {j : Arc (T.prod ι) A.tapeWire T.Z}
  (a : A.JetArc r i j)

include g a
omit [A.Unit] in
public theorem denominator (h : 0 < (w : ℝ)) (X) :
    q w (shade S i f X) = j.den w (f.pull L.proj) X := by
  rw [shade,g.loss h,mask_eq,Arc.den,a.kernel]

include hs
public theorem complete (hw : (f.pull L.proj).mass ≤ w) (hp : 0 < (w : ℝ)) (X) :
    S.R.capacity w (shade S i f X).obj = S.R.chi w (shade S i f X).obj := by
  have h := nonpos i f hs
  have d : S.R.deg (S.bundle X).obj = 0 := (hs.wire_flat X).deg
  rw [← g.rank hp, denominator i f g a hp, (a.ready hw).rk_den,
      ← Profile.mass, f.mass_pull _ L.proj_surjective,
      a.mult,Atlas.Unit.mult,mass (S := S), chi, shade, Bundle.deg_dark _ h,
      Bundle.rk_dark _ h, degree i f hs,d]
  ring

variable {x : (S.bundle X).Cut} (hx : (S.bundle X).Rational x)
  {z : (T.prod ι).pred X} (hz : T.d r z ≠ ⊥) (hr : rk z = rk (S.see x))

include hx hr

private theorem rank_eq (hw : (f.pull L.proj).mass ≤ w) (hp : 0 < (w : ℝ)) :
    rk (q w (shade S i f X ⊔ (S.bundle X).sat x)) =
      rk (j.wCut w (f.pull L.proj) z) := by
  let := hs.coherent
  have c := sup_capacity (nonpos i f hs) (S.bundle X) hx (complete i f hs g a hw hp X)
  rw [(a.ready hw).rk_wCut,g.rank hp,
      shade,c, degree i f hs, ← denominator i f g a hp, g.rank hp,
      a.mult,Atlas.Unit.mult, ← Profile.mass, f.mass_pull _ L.proj_surjective,hr,S.rk_seen, shade]
  ring

include hz

/-- Width recovery. More generally one can swap active axis before taking arc,
as long as the section inputs and ranks agree. -/
public theorem window
    (sec : ∀ w : NNReal, A.sections r w.property z = A.sections y w.property (S.see x))
    (hw : (f.pull L.proj).mass ≤ w) (hp : 0 < (w : ℝ)) :
    q w (shade S i f X ⊔ (S.bundle X).sat x) = j.wCut w (f.pull L.proj) z := by
  let e := shade S i f X ⊔ (S.bundle X).sat x
  let c (v) := j.wCut v (f.pull L.proj) z

  -- Carry forward, then use that both q and c contain sections + denominator.
  apply eq_of_le_of_rk_ge _ (rank_eq i f hs g a hx hr hw hp).ge
  apply gap_nonpos.mp
  apply le_of_tendsto_of_tendsto tendsto_const_nhds (a.exhaust (f.pull L.proj) hz)
  filter_upwards [eventually_gt_atTop w] with v hv
  let p : Nat.Primes := ⟨2,Nat.prime_two⟩
  have h := hw.trans (NNReal.coe_lt_coe.mpr hv).le
  have hv' := hp.trans (NNReal.coe_lt_coe.mpr hv)
  have tr := a.transport hw hv.le p
  have carry := (T.prod ι).map_le_iff.mp (g.radix hp hv p e)
  calc
    gap (q w e) (c w) ≤ gap (q v e) (c v) := by
      rw [show c w = (T.prod ι).pre _ (c v) from (tr.pre _).symm]
      exact le_trans (gap_mono_left carry _) ((T.prod ι).gap_pre ..)
    _ = gap (c v) (q v e) := by
      rw [gap_eq,gap_eq,sup_comm]
      exact congrArg (_ - ·) (rank_eq i f hs g a hx hr h hv').symm
    _ ≤ dist (c v) (A.sections r v.property z ⊔ j.den v (f.pull L.proj) X) := by
      rw [dist_eq_rdist]
      refine le_trans (gap_anti_right ?_ _) (gap_le_rdist ..)
      rw [sec, ← g.sections hv' hx, ← denominator i f g a hv']
      exact sup_le (g.mono hv' X le_sup_right) (g.mono hv' X le_sup_left)

end

include hs in
public theorem slice
    [B.Valid] [T.Valid] [SecondCountableTopology T.K] [HaveDiagLength]
    {A : T.Atlas} [A.Valid] [A.Unit] {q : Looking A S} (g : Receives A S q) : Slice A S q where
  denominator i f _ hw :=
    denominator i f g (A.diagArcLaws i.property).toJetArc (f.mass_nonneg.trans_lt hw)
  complete i f _ hw :=
    complete i f hs g (A.diagArcLaws i.property).toJetArc
      ((f.mass_pull _ L.proj_surjective).trans_le hw.le) (f.mass_nonneg.trans_lt hw)
  window i f _ hw _ _ hx :=
    window i f hs g (A.diagArcLaws i.property).toJetArc hx ((hs.rat_seen _).mp hx)
      rfl (fun _ => rfl) ((f.mass_pull _ L.proj_surjective).trans_le hw.le)
      (f.mass_nonneg.trans_lt hw)

end Shutter
end OAI.NumberTheory.Langlands.FundamentalCurve.AJ

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMap
open scoped Ac
variable {R S : Arith} {C : Ac} [Tensor C] {F : TFun C R.B} {G : TFun C S.B}
  (m : BasedMap F G) {X : C}

public theorem umbra {u : R.UnitForm} (hu : u ≤ 0) :
    m.c.subVia (m.ciso X) ((F.bundle X).shadow (u +ᵥ (F.bundle X).form)) =
      (G.bundle X).shadow (m.unitForm u +ᵥ (G.bundle X).form) := by
  have h := Form.vadd_neg_le_self hu (F.bundle X).form
  rw [← Bundle.range_fromForm _ h, AF.subVia,m.exactC.sub_range, ← Mor.range_seq]
  have k := ((G.bundle X).shadow_reframe
    (m.bundle (u +ᵥ (F.bundle X).form).rep) (m.giso X)
    (m.c.map ((F.bundle X).fromForm h) ≫ₐ (m.ciso X).hom) (by
      rw [Bundle.map_seq (B := m.bundle (F.bundle X)),m.bundle_map,
        Bundle.map_fromForm,m.g.map_aid]
      exact Mor.aid_seq (m.giso X).hom)).2
  rw [← k]
  change (G.bundle X).shadow ((m.form _).reframe _) = _
  have g : ((m.bundle (F.bundle X)).form).reframe (m.giso X) = (G.bundle X).form :=
    S.reframe_gen_iso (m.iso.app _)
  rw [m.form_vadd,m.form_bundle,Form.vadd_reframe,g]

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedMap
