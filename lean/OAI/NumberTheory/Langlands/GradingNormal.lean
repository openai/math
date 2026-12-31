module

public import OAI.NumberTheory.Langlands.Win.Copy.RawCopy
public import OAI.NumberTheory.Langlands.Win.RawFlow
public import OAI.NumberTheory.Langlands.GradeSys.Pad
public import OAI.NumberTheory.Langlands.Flow
import Mathlib.Tactic.FieldSimp

/-!
# Normalizing raw window lengths

`UnitScale`: a normal form (grade system) of the raw windows of
a clocked persistence object. Lengths in the system are relative to
total length on each raw window.

We prove such forms exist via a BT room. Then raw copies, markers
and flows normalize to grade-system homs, pads, and flows.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

/-- Constant positive scaling of ranks. -/
@[reducible] def GradeSys.adjust (S : GradeSys) (c : PosReal) : GradeSys where
  win w := { carrier := Weight c (S.win w) }
  mass := c * S.mass
  rk_top w := by exact congrArg (_ * ·) (S.rk_top w)
  pref w t := ⟨S.pref w t⟩
  pref_mono w _ _ h := S.pref_mono w h
  pref_zero w := Weight.ext (S.pref_zero w)
  pref_full w := Weight.ext (S.pref_full w)
  layer a v x := ⟨S.layer a v x.val⟩
  layer_top h := Weight.ext (S.layer_top h)
  layer_mono h _ _ hxy := S.layer_mono h hxy
  layer_refl x := Weight.ext (S.layer_refl x.val)
  layer_layer h h' x := Weight.ext (S.layer_layer h h' x.val)
  layer_anti h h' hab x := S.layer_anti h h' hab x.val
  len_layer {w a v} h x := by
    change _ * (c.val * rk (S.layer a v x.val)) =
      _ * (c.val * rk (x.val ⊓ S.pref w _) - c.val * rk (x.val ⊓ S.pref w _))
    rw [← mul_sub, mul_left_comm, mul_left_comm w.val, S.len_layer h]

namespace Win

open scoped Ac

variable {C : Ac.{0}} [Abel C] [Measured C] {X : Win C} {w v : PosReal}

theorem Clock.layer_zero (c : Clock X) (z : Raw X w) :
    c.layer 0 v z = (X.ch 0 v 0 w).pull z := by
  rw [Clock.layer, neg_zero, c.move_zero, add_zero, add_zero,
    X.ch_self, X.ch_self, Mor.aid_push, Mor.aid_push]

/-- A normalized system of the windows of X with positive length rate r. -/
structure UnitScale (c : Clock X) (r : ℝ) where
  pos : 0 < r
  law : Law X r
  S : GradeSys.{0}
  win (w : PosReal) : Raw X w ≃o S.win w
  length (w x) : w.val * r * rk (win w x) = rk x
  pref {w : PosReal} {t : ℝ} (ht : 0 ≤ t) (hw : t ≤ w) : S.pref w t = win w (edge X w t)
  layer {w a v} (h : Fits w a v) (x) : S.layer a v (win w x) = win v (c.layer a v x)

namespace UnitScale

variable {r : ℝ} {c : Clock X}

theorem exists_form [RoomAPI] [LengthComplete C] (c : Clock X)
    (hx : Law X r) (hp : 0 < r) : Nonempty (UnitScale c r) := by
  obtain ⟨Q⟩ := RoomAPI.nonempty c hx
  refine ⟨hp, hx, (BTWin.system (0 : Q)).adjust ⟨r⁻¹, inv_pos.mpr hp⟩,
    fun w => (Q.win w).trans Weight.valOrderIso.symm, ?_, ?_, ?_⟩
  · intro w x
    change _ * (r⁻¹ * rk (Q.win w x)) = _
    rw [mul_assoc, mul_inv_cancel_left₀ hp.ne', Q.len_win]
  · exact fun ht hw => Weight.ext (Q.win_edge ht hw).symm
  · exact fun h x => Weight.ext (Q.win_layer h x).symm

variable (Q : UnitScale c r)

theorem length_symm (w : PosReal) (x : Q.S.win w) :
    rk ((Q.win w).symm x) = w.val * r * rk x := by
  rw [← Q.length, OrderIso.apply_symm_apply]

theorem gap_win (w : PosReal) (x y : Raw X w) :
    w.val * r * gap (Q.win w x) (Q.win w y) = gap x y := by
  rw [gap, gap, ← OrderIso.map_inf, mul_sub, Q.length, Q.length]

theorem mass : Q.S.mass = 1 := by
  have h := Q.length 1 ⊤
  rw [map_top, Q.S.rk_top, Sb.rk_top, Q.law.len ((1:PosReal).property).le, sub_zero] at h
  apply mul_left_cancel₀ Q.pos.ne'
  simpa using h

def decode (w : PosReal) : RankHom (Q.S.win w) (Raw X w) where
  toFun := (Q.win w).symm
  scale := w.val * r
  scale_nonneg := mul_nonneg w.property.le Q.pos.le
  rk_apply' := Q.length_symm w
  map_top' := map_top _
  map_bot' := map_bot _
  map_inf' := OrderIso.map_inf _
  map_sup' := OrderIso.map_sup _

theorem decode_win (x : Raw X w) : Q.decode w (Q.win w x) = x :=
  OrderIso.symm_apply_apply _ _

variable {T : GradeSys} (P : Copy T c)

/-- Normalize a raw copy. -/
def plain : T.Hom Q.S where
  copy w := {
    toFun := fun x => Q.win w (P.map w x)
    map_top' := by rw [P.map_top, map_top]
    map_bot' := by rw [P.map_bot, map_bot]
    map_inf' := by intros; rw [P.meet, OrderIso.map_inf]
    map_sup' := by intros; rw [P.join, OrderIso.map_sup]
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply' := by
      intro x
      apply mul_left_cancel₀ (mul_pos w.property Q.pos).ne'
      rw [Q.length, P.length, Q.law.len w.property.le, sub_zero, one_mul] }
  scale _ := rfl
  layer_copy {w a v} h x := by
    change Q.S.layer a v (Q.win w _) = Q.win v _
    rw [Q.layer h, P.layer h]

/-- Pad obtained from an independent rectangle. -/
def pad {S : ∀ a b, Sb (X a b)} {s : ℝ}
    (hs : Strict X S s) (hs0 : 0 ≤ s)
    (hm : ∀ t a b, c.move t (S a b) = S (a+t) (b+t))
    (hf : ∀ w : PosReal, P.Free (w := w) (S 0 w)) :
    GradeSys.Pad (Q.plain P) where
  slot w := Q.win w (S 0 w)
  rect _ _ _ h := by rw [Q.layer h, c.layer_strict hs hm h]
  ratio := s / r
  ratio_nonneg := div_nonneg hs0 Q.pos.le
  mix w x := by
    change rk (Q.win w _ ⊓ Q.win w (P.map w _)) = _
    apply mul_left_cancel₀ (mul_pos w.property Q.pos).ne'
    rw [← OrderIso.map_inf, Q.length, hf w x, Sb.rk_eq, hs.len w.property.le, sub_zero]
    field_simp [Q.pos.ne']

variable {B : Shares} (F : RawFlow X w v B)

def send (x : B → Q.S.win w) : Q.S.win v :=
  Q.win v (F.map (fun i => (Q.win w).symm (x i)))

theorem rk_send (x : B → Q.S.win w) :
    rk (Q.send F x) = B.avg (fun i => rk (x i)) := by
  apply mul_left_cancel₀ (mul_pos v.property Q.pos).ne'
  rw [send, Q.length, F.length, Shares.avg, Shares.avg, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Q.length_symm]
  field_simp [w.property.ne']

private theorem send_top : Q.send F (fun _ => ⊤) = ⊤ := by
  refine eq_of_le_of_rk_ge le_top ?_
  rw [Q.rk_send, B.avg_const, Q.S.rk_top, Q.S.rk_top, F.total, one_mul]

private theorem send_bot : Q.send F (fun _ => ⊥) = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [Q.rk_send, B.avg_const, rk_bot, rk_bot, mul_zero]

theorem send_pref (t : ℝ) :
    Q.send F (fun _ => Q.S.pref w (w*t)) = Q.S.pref v (v*t) := by
  have hw := w.property.le
  have hv := v.property.le
  rcases le_total t 0 with ht | ht
  · rw [Q.S.pref_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hw ht),
      Q.S.pref_of_nonpos (mul_nonpos_of_nonneg_of_nonpos hv ht), Q.send_bot]
  rcases le_total 1 t with ht' | ht'
  · rw [Q.S.pref_of_ge (le_mul_of_one_le_right hw ht'),
      Q.S.pref_of_ge (le_mul_of_one_le_right hv ht'), Q.send_top]
  rw [Q.pref (mul_nonneg hw ht) (mul_le_of_le_one_right hw ht'),
    Q.pref (mul_nonneg hv ht) (mul_le_of_le_one_right hv ht'),
    send, OrderIso.symm_apply_apply, F.map_edge ht ht']

/-- Normalize a raw flow. -/
def flow : Q.S.Flow w v B where
  map := {
    toFun := fun x => Q.send F (fun i => (x i).val)
    monotone := fun _ _ h => (Q.win v).monotone (F.mono (fun i =>
      (Q.win w).symm.monotone (Weight.val_le.mpr (h i))))
    map_top := by exact Q.send_top F
    map_bot := by exact Q.send_bot F
    scale := 1
    scale_nonneg := zero_le_one
    rk_apply := by intro x; rw [Q.rk_send, one_mul, B.rk_power] }
  scale := rfl
  total := F.total
  le := F.le
  const_le x := by
    obtain ⟨x, rfl⟩ := (Q.win w).surjective x
    change Q.send F (fun _ => Q.win w x) ≤ _
    rw [send, OrderIso.symm_apply_apply, Q.layer (Fits.start F.le), c.layer_zero]
    exact (Q.win v).monotone (F.const_le x)
  pref := Q.send_pref F

theorem flow_win (x : B → Raw X w) :
    (Q.flow F).map (B.vec (fun i => Q.win w (x i))) = Q.win v (F.map x) := by
  change Q.send F (fun i => Q.win w (x i)) = _
  simp only [send, OrderIso.symm_apply_apply]

end UnitScale
end Win
end OAI.NumberTheory.Langlands
