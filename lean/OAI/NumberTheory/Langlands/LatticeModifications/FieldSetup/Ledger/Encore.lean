module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger.Extra
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! Same ledger trajectory on adding complete turns. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger

open Tori ArithmeticShtukas.Pulse
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
variable {p : Nat.Primes} {l : S.Scope p} {J : Type}
variable {L : S.Ledger J} {B : Finset Nat.Primes}
variable (T : l.Stop J) (n : J → ℤ) {z : S.Leg → (FrameC p)ˣ}

lemma goodD (h : L.OK B) : GoodD l.perm (L.c T) (L.D T) := by
  have h0 : GoodD l.perm L.η 0 := GoodD.zero _ _ h.zero
  simpa only [c, D, zero_add] using h0.fold T.k

lemma tip_isEnd [DiagLaw] (h : L.OK B) (hz : Clean z) :
    IsEnd l.perm (L.c T) z (L.D T) (L.tip T z) :=
  isEnd hz (goodD T h)

lemma red_pTag (p : Nat.Primes) :
    red (Coil.pTag p).z = Witt.Laurent.pu p _ := by
  ext
  simp [red, Coil.pTag, Tag.z]

lemma advance_fixed (L : S.Ledger J) (hv : l.v.val.ramIdx ℚ = 1) :
    vfrob l.perm FF (L.advance l n) = L.advance l n := by
  have hf : FF (Coil.pTag p).z = (Coil.pTag p).z := by
    ext
    change Witt.Frame.frob (Coil.pTag p).z.val = _
    simp [Coil.pTag, Tag.z]
  rw [advance, vfrob_powv, hf, amount, L.fixed_delay n hv]

variable [DiagLaw]

lemma tip_later (hv : l.v.val.ramIdx ℚ = 1) (h : L.OK B) (hz : Clean z) :
    L.tip T z = L.advance l n * L.tip (L.later T n) z := by
  have hend := tip_isEnd (L.later T n) h hz
  rw [L.c_later T n hv, L.D_later T n hv] at hend
  apply IsEnd.endpoint_eq
  constructor
  · rw [Closed, map_mul, advance_fixed n L hv, mul_assoc, hend.closed]
  · rw [map_mul, hend.image, advance, vmap_powv, red_pTag, ←powv_add, amount]
    rw [neg_add, add_neg_cancel_left]

lemma path_later (hv : l.v.val.ramIdx ℚ = 1) (h : L.OK B) (hz : Clean z) (v) :
    L.path T z (L.tip T z) v =
      L.advance l n * L.path (L.later T n) z (L.tip (L.later T n) z) v := by
  erw [path, path, L.c_later T n hv, tip_later T n hv h hz]
  exact mul_div_assoc _ _ _

lemma path_later_turn (hv : l.v.val.ramIdx ℚ = 1) (h : L.OK B) (hz : Clean z) (v) (k : ℤ) :
    vfrob (l.perm ^ k) (FF ^ k) (L.path T z (L.tip T z) v) =
      L.advance l n * vfrob (l.perm ^ k) (FF ^ k)
        (L.path (L.later T n) z (L.tip (L.later T n) z) v) := by
  rw [path_later T n hv h hz, ←zpow_vfrob, map_mul]
  congr 1
  let a := L.advance l n
  let e : MulAut (DVec S.n S.Emb (FrameC p)ˣ) := vfrob l.perm FF
  change (e ^ k) a = a
  have ha : e a = a := advance_fixed n L hv
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih => rw [zpow_add, zpow_one, MulAut.mul_apply, ha, ih]
  | pred k ih =>
      rw [zpow_sub, zpow_one, MulAut.mul_apply, show e⁻¹ a = a from e.symm_apply_eq.mpr ha.symm, ih]

omit [DiagLaw] in
lemma wd_mul {G : Type} [CommGroup G] (x y x' y' : DVec S.n S.Emb G) :
    S.wd (x*x') (y*y') = S.wd x y * S.wd x' y' := by
  funext ⟨a,i,j⟩
  cases a <;> simp [wd, Part.side, mul_zpow]

lemma nonscalar_later (hv : l.v.val.ramIdx ℚ = 1) (h : L.OK B) (hz : Clean z) (d u) :
    L.nonscalar T FF z (L.tip T z) d u =
      S.wd (L.advance l n) (L.advance l n) *
        L.nonscalar (L.later T n) FF z (L.tip (L.later T n) z) d u := by
  unfold nonscalar
  dsimp only
  rw [path_later_turn T n hv h hz, path_later_turn T n hv h hz, wd_mul]
  rfl

lemma tone_later (hv : l.v.val.ramIdx ℚ = 1) (h : L.OK B) (hz : Clean z) (d u) :
    L.tone T d z u =
      S.wd (L.advance l n) (L.advance l n) * L.tone (L.later T n) d z u := by
  funext a
  unfold tone
  rw [nonscalar_later T n hv h hz]
  exact mul_left_comm _ _ _

variable [ReflexLaws] {P : PlaceTower}

lemma track_later_M (hw : S.IsW S.W)
    (hv : l.v.val.ramIdx ℚ = 1) (hp : p ∉ B) (h : L.OK B) (hz : Clean z)
    (X : P.Lens S.split l.v) (hl : l.τ = P.cast S.split l.v) (d d') :
    (L.track (L.later T n) d d' z).M = (L.track T d d' z).M := by
  funext u
  simp only [track]
  rw [tone_later T n hv h hz, map_mul,
    (Scope.Wf_stripes_comm X hl hw _ (h.shifted_diag hp _) _).left_comm]
  rw [←advance_band L n hw hv X hl, shifted_later, map_mul, map_mul, mul_assoc]

open Period

theorem encore (hw : S.IsW S.W)
    (hv : l.v.val.ramIdx ℚ = 1) (hp : p ∉ B) (h : L.OK B) (hz : Clean z)
    (X : P.Lens S.split l.v) (hl : l.τ = P.cast S.split l.v) (d d' j) :
    ((L.track (L.later T n) d d' z).shift j).Fully ((L.track T d d' z).shift j) 1 := by
  intro D
  obtain ⟨ha,ht⟩ := L.period_later l n hw T d d'
  refine ⟨1,⟨ha, ?_, ?_⟩,ht⟩
  all_goals
    intro u _
    simp only [Traj.shift, map_one, one_mul, track_later_M T n hw hv hp h hz X hl]
    exact Fr.SubAt.refl _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Ledger
