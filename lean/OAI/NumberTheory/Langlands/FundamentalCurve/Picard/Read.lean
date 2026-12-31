module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Error
public import OAI.NumberTheory.Langlands.FundamentalCurve.Picard.Rides
public import OAI.NumberTheory.Langlands.FundamentalCurve.Restored
public import OAI.NumberTheory.Langlands.FundamentalCurve.StabCompat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.ContinuousMonoidHom.Desc
import OAI.NumberTheory.Langlands.HeckeCharacterProduct
import OAI.NumberTheory.Langlands.PicardAssembly
import OAI.NumberTheory.Langlands.PicardQuotient
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.MulHaarFinite

/-!
# Reading sensor displacements along motions
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Picard

open Langlands

open Langlands.ArithmeticIntersections Sensors _root_.Filter Langlands.TimeGroup

variable {B : Base} [B.Valid] [B.R.Ambient]
  (T : Tower B) [T.Valid] (F : GField)

def Ripple : Prop :=
  ∀ (q : LieQuotient T.K) (X : B.R.N) (x : B.R.wires.pred X),
    (T.motion q).D.sub.mem x →
    ∀ ε > (0 : ℝ), ∃ k > (0 : ℝ), ∀ p ∈ (T.motion q).retained,
      ∀ e (a : ℕ), ∀ d > 0, d ≤ k * logPrime p →
        rays (B.R.ofN X) e d x
          ((T.motion q).D.eval ((T.motion q).alpha p e ^ a) x) ≤ d * ε

structure Animate (B : Base) (F : GField) : Prop where
  action : (branch B F).Action
  family {f : Family B F} {c C} :
    0 < C → f.Valid c C → (branch B F).IsCoreFamily f.register (after f)

variable {T F}

omit [B.Valid] in
private lemma turn (h : Animate B F) {X : B.R.N}
    {y : TimeGroup (PicZero F) → (B.R.ofN X).Cut}
    (hy : (branch B F).IsCoreFamily _ y) (u : TimeGroup (PicZero F)) :
    (branch B F).D.sub.mem (X := X) (y u) ∧
    ∀ z, (branch B F).D.eval (X := X) z (y u) = y (u * z) := by
  refine ⟨(h.action.D_mem _).mpr (hy.core u), fun z => ?_⟩
  rw [h.action.D_eval]
  simpa using (h.action.eq_act (hy.translate u) z).symm

lemma Animate.injective (h : Animate B F) (sensors : Sensors.Picard) :
    Function.Injective (branch B F).D.fiber.action.act := by
  intro g k eq
  by_contra ne
  obtain ⟨C, hC, s⟩ := sensors F (Additive.ofMul (k⁻¹ * g)) (by
    change k⁻¹ * g ≠ 1
    exact mt inv_mul_eq_one.mp (Ne.symm ne))
  obtain ⟨f, hf⟩ := s B inferInstance
  let X : B.R.N := ⟨f.register, hf.neutral⟩
  obtain ⟨hy, move⟩ := turn h (X := X) (h.family (zero_lt_one.trans_le hC) hf) (1, k⁻¹)
  have E := move (1, g)
  have E' := move (1, k)
  rw [WireSys.SubRightAct.eval_of_mem _ _ hy] at E E'
  change (branch B F).D.action.act (1,g) = (branch B F).D.action.act (1,k) at eq
  rw [eq, E'] at E
  simp only [Prod.mk_mul_mk, one_mul, inv_mul_cancel] at E
  exact hf.sep E.symm

variable [HaveStabCompat] [T.Restores]
  {b : ZF T.K F.base →ₜ* TimeGroup (PicZero F)}

omit [B.R.Ambient] in
private lemma retarget (ht : TimePreserving b)
    {q : LieQuotient T.K} {p} (hp : p ∈ (T.motion q).retained)
    {w : FinPlace F} (hw : w.q = p)
    {z} (hz : z ∈ frobs T.K F.base w)
    {e} (he : e ∈ cell B F p w) :
    ∃ y, b y = (Multiplicative.ofAdd (logPrime p), (b z).2) ∧
      map q.proj (ZF.subtype T.K F.base y) = (T.motion q).alpha p e := by
  obtain ⟨zt, x, px, dx⟩ := hz
  have zt' : z.1 = Multiplicative.ofAdd (logPrime p) := by rw [hw] at zt; exact zt
  obtain ⟨u, eu⟩ := (PlacePt.place_eq_place F.base x (T.primePt p e)).mp <|
    px.trans ((HaveStabCompat.place_eq_sector T p e F).trans
      (congrArg Place.finite he)).symm
  let y := u * z * u⁻¹
  have yt : y.1 = Multiplicative.ofAdd (logPrime p) := by
    change u.1 * z.1 * u.1⁻¹ = _
    rw [mul_comm u.1, mul_inv_cancel_right, zt']
  have byz : b y = b z := by
    unfold y
    rw [ map_mul, map_mul, map_inv, mul_comm (b u), mul_inv_cancel_right]
  refine ⟨y, Prod.ext ((ht.fst y).trans yt) (by rw [byz]), Prod.ext yt ?_⟩
  change q.proj (ZF.subtype T.K F.base y).2 = (T.motion q).h p e
  rw [Tower.Restores.motion_h_eq q hp]
  have hg := (T.mem_restored q p).mp
    (Tower.Restores.motion_retained_subset q hp)
  refine (hg.displacement_eq (T.rational_primePt p e) ?_).symm
  rw [FinPlace.q_rat, (show (FinPlace.ratEquiv.symm p).p = p from
    FinPlace.ratEquiv.apply_symm_apply p)]
  change (Multiplicative.ofAdd (logPrime p), _) ∈ _
  rw [← yt]
  change ZF.subtype T.K F.base y ∈ _
  rw [← eu, PlacePt.mem_D]
  rw [PlacePt.mem_DF, PlacePt.mem_D] at dx
  unfold y
  rw [map_mul, map_mul, map_inv, mul_smul, inv_smul_smul, mul_smul, dx]

variable [TowerCompletionAPI]

private lemma echo (h : Animate B F) (hb : Rides T F (branch B F) b)
    (ripple : Ripple T) :
    Echo B (F := F) fun w g => ∃ z ∈ frobs T.K F.base w, (b z).2 = g := by
  intro f c C hC hf ε hε
  let X : B.R.N := ⟨f.register, hf.neutral⟩
  let u : TimeGroup (PicZero F) := (1, c.toMul)
  obtain ⟨q, hq⟩ := hb.level
  obtain ⟨hy, move⟩ := turn h (X := X) (h.family hC hf) u
  have yq := hq hy
  obtain ⟨k, hk, hit⟩ := ripple q X _ yq ε hε
  refine ⟨k, hk, eventually_mem_set.mpr (Tower.Valid.level q).retained_mem |>.mono ?_⟩
  rintro p hp w hw _ ⟨z,hz,rfl⟩ e he a d hd ds
  have qw : w.q = p := by
    obtain ⟨rfl, -, e⟩ := (crown_iff w).mp hw
    exact e
  obtain ⟨y, byz, my⟩ := retarget hb.time hp qw hz he
  have m := hb.rides (y ^ a) hy
  rw [(T.complete.quotient q).eval _ yq, move] at m
  change after f _ =
    (T.motion q).D.eval (X := X) (map q.proj (ZF.subtype T.K F.base (y ^ a))) _ at m
  rw [map_pow, byz, map_pow, map_pow, my] at m
  have est := hit p hp e a d hd ds
  rw [← m] at est
  exact est

lemma read_split [B.R.Grouping] [B.R.GroupingEval]
    (h : Animate B F) (hb : Rides T F (branch B F) b) (r : Lens B)
    (sensors : Sensors.Picard) (ripple : Ripple T)
    (ret : (B.artin F).retained ∈ cosparse) :
    ∀ᶠ p in cosparse, ∀ w : FinPlace F, w.p = p → w.q = p →
      ∀ z ∈ frobs T.K F.base w, (b z).2 = PicZero.prime w := by
  filter_upwards [ret, error_exact _ r inferInstance sensors (echo h hb ripple)]
    with p hp h w e q z hz
  subst p
  exact h w ((crown_iff w).mpr ⟨rfl, hp, q⟩) _ ⟨z,hz,rfl⟩

theorem split_samples [B.R.Grouping] [B.R.GroupingEval] [LocalReciprocity]
    (h : Animate B F) (hb : Rides T F (branch B F) b) (r : Lens B)
    (sensors : Sensors.Picard) (ripple : Ripple T)
    (ret : (B.artin F).retained ∈ cosparse)
    (η : IdeleClass F →ₜ* Circle) (un : ∀ v, Unram T.K F.base η v) :
    ∃ l : ZF T.K F.base →ₜ* Circle, Samples η l := by
  have ker : (PicZero.joint F).ker ≤ η.ker := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := (PicZero.joint_eq_one F x).mp hx
    let f := η.comp (IdeleClass.mk F)
    change f a = 1
    rw [← ((Idele.hasProd_single a).map f f.continuous).tprod_eq]
    refine (tprod_congr (g := fun _ => 1) ?_).trans tprod_one
    rintro (v|w)
    · apply (unram_iff T.K F.base η v).mp (un v)
      rw [← Idele.time_single, ← Idele.mem_modOne_iff_time]
      exact Idele.finiteUnits_le_modOne F
        ((Idele.single_mem_finiteUnits v _).mpr ((Idele.mem_finiteUnits.mp ha).1 v))
    · change f (Idele.single w.toPlace (a w.toPlace)) = 1
      rw [(Idele.mem_finiteUnits.mp ha).2 w, map_one, map_one]
  obtain ⟨g, hg⟩ := ContinuousMonoidHom.exists_descAlong _ _
    (PicZero.isOpenQuotientMap_joint F).isQuotientMap ker
  refine ⟨g.comp b, ?_⟩
  filter_upwards [read_split h hb r sensors ripple ret] with p hp w hw hq Q z hz
  rw [← hg]
  apply congrArg g
  rw [PicZero.joint_apply, Q.time_locClass]
  refine Prod.ext (hb.time.fst _) ?_
  have fro : z.val ∈ frobs T.K F.base w :=
    ⟨by rw [hq]; exact hz, Q.pt, Q.place, z.property⟩
  change (b z.val).2 = PicZero.mk F (Q.locClass z)
  rw [hp w hw hq _ fro]
  obtain ⟨a, ha⟩ := Q.range_locClass.le (Set.mem_range_self z)
  rw [← Q.time_locClass, ← ha, IdeleClass.time_single, localTime_na,
    FinPlace.resCard_comp, hq] at hz
  have pos : 0 < logPrime p := Real.log_pos (by exact_mod_cast p.property.one_lt)
  have ho : (ordInt a.val : ℝ) = 1 :=
    mul_right_cancel₀ pos.ne' (by rw [one_mul]; exact hz)
  rw [← ha, PicZero.mk_single_finite w, show ordInt a.val = 1 by exact_mod_cast ho, zpow_one]

end OAI.NumberTheory.Langlands.FundamentalCurve.Picard
