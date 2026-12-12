module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.GraphFlags
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Comparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MarkerAmplitudes
import OAI.NumberTheory.Transcendence.PeriodBounds.ArithmeticOrbits.Dyadic.Matrices
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleBounds

/-!
# Getting the markers to glow

Some interop for SchwarzBounds.Comparison and for applying mean's PP tests.
In particular:

* the flags / weights give coordinate arrows to a roof;
* with effective flags, we receive an arrow (wire perspective)
  from a marker;
* by Tap's marker estimate we can boost the amplitude and
  still have an arrow.

See also Seed strategy; project
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open DigitWindows LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags FlagInterpolation Matrix Filter
open scoped Alphabet

variable [Digit] {I J : Type}

lemma DigitWindows.copZ_dual {Ω : Type} [Fintype J] (H : Ω → Region) (f : Ω → Matrix J I ℤ) :
    (fun n => (copZ (H n) (f n)ᵀ : _ → _)) = FlagInterpolation.dual H f := by
  funext n x
  rw [copZ, opZ_region]
  rfl

namespace SchwarzBounds.Tint

variable {S : Scale ℕ} {k : LogScale S.U} {N : ℕ}

section

variable [FullBand.Nesting] [Finite I] (t : Tint S k N)
variable {H L : ℕ → Region} [S.Brief H] [S.Brief L]

lemma pane_obj (h : L ≤ᶠ[S.U] H) (X : Pack S.U I) :
    t.C.pane L (t.obj H X) = t.obj L X := by
  apply Subtype.ext
  have lo : ∀ᶠ n in S.U, (L n).all (I × Bool) ≤ (H n).all (I × Bool) :=
    h.mono fun _ j _ => j
  exact (t.B.window_val Therm.front_lt lo (t.obj H X)).trans ((t.L.state X).pane_onBand h)

lemma forward_obj_low (h : ∀ᶠ n in S.U, L n ≤ H n ∧ (L n).lo = (H n).lo)
    (X : Pack S.U I) :
    t.C.forward (fun n => fall _ (H n) (L n)) (t.obj H X) = t.obj L X := by
  refine Eq.trans ?_ (t.pane_obj (h.mono fun _ => And.left) X)
  refine (t.C.window_lo (X := fun n => (H n).all (I × Bool)) ?_ _).symm
  exact h.mono fun _ j => ⟨fun _ => j.1, funext fun _ => j.2⟩
end

variable [Arena.Facts] (t : Tint S k N) (H : ℕ → Region) [S.Brief H]

lemma aimed [Fintype I] [Fintype J] {X : Pack S.U I} {Y : Pack S.U J}
    (f : ℕ → Matrix J I ℤ)
    (hx : X.Valid N) (hy : Y.Valid N) (hf : X.Arrow k Y (matrixGerm S.U f)) :
    t.C.Map (fun n => copZ (H n) (f n)ᵀ) (t.obj H Y) (t.obj H X) := by
  apply (t.B.arrow_val Therm.front_lt ..).mpr
  rw [DigitWindows.copZ_dual]
  exact t.lights.map H f hx hy hf

/-- The cold-aspect cutoff. -/
lemma obj_eq_bot_of_low [Finite I] {X : Pack S.U I}
    (hx : X.Valid N) {M : ℕ} (hw : InScale M X.wt)
    {l r} (h : S.Box H l r) (hr : r ≤ -horizon N M) :
    t.obj H X = ⊥ := by
  apply Subtype.ext
  refine t.lights.cold hx hw ?_
  rw [ceilR_box h, ← map_neg]
  exact algebraMap_mono _ hr

lemma from_roof [Fintype I] [Fintype J] {X : Pack S.U I}
    (hx : X.Valid N) {v : J → ℤ} (h : ∀ i j, v j ≤ X.wt i)
    (f : Matrix I J ℤ) :
    t.C.Map (fun n => copZ (H n) f) (t.obj H (.one v (roof N))) (t.obj H X) := by
  refine t.aimed H (fun _ => fᵀ) hx (fun _ => fits_roof) ?_
  exact ⟨.constGerm _, (weighted_iff ..).mpr fun _ _ lt => (lt.not_ge (h ..)).elim,
    fun r => (hx r).maps_roof⟩

lemma mark_le_obj [Fintype I] {X : Pack S.U I}
    (hx : X.Valid N) (he : ∀ r, X.flag r 0 = ⊤)
    {D : ℤ} (hw : ∀ i, X.wt i ≤ D) :
    t.obj H (.one (fun _ => D) (std 0)) ≤ t.obj H X := by
  classical
  apply t.C.arrow_id_iff.mp
  refine (t.aimed H (fun _ => (1 : Matrix I I ℤ))
    (fun _ => fits_std.mpr (fun _ => ⟨by simp, by simp⟩)) hx ?_).congr ?_
  · refine ⟨.constGerm _, (weighted_iff ..).mpr fun _ _ lt => (lt.not_ge (hw _)).elim, ?_⟩
    intro r
    exact (maps_std_left (hx r).anti).mpr fun _ => (he r).symm ▸ Submodule.mem_top
  · intro n
    rw [transpose_one, ← copP_int, Matrix.map_one _ (_root_.map_zero _) (_root_.map_one _)]
    exact copP_one _

variable [CyclicCoordinates.Claims]

/-- A raw digit-position marker in this width. -/
def stripe [Finite I] (tr : S.Trace k) (d : ℕ → I × Bool → ℤ) :
    t.C.Obj (fun n => CTag I (H n)) :=
  ⟨Obj.mark t.B Therm.front (fun n => (H n).all (I × Bool)) d,
    Obj.band_mark tr.weight_tendsto ..⟩

lemma stripe_eq [Finite I] (tr : S.Trace k) (w : I → ℤ)
    (d : ℕ → I × Bool → ℤ)
    (hd : ∀ i, S.AtDigit (fun n => d n i) ((w i.1 : ℝ) / 2)) :
    t.stripe H tr d = t.obj H (.one w (std 0)) := by
  refine (Subtype.ext <| Obj.eq_mark (B := t.B) tr.weight_tendsto Therm.front
    (fun n => (H n).all (I × Bool)) d (Obj.shows _) ?_).symm
  rw [Raw.sq_comm]
  exact t.lights.mark _ _ _ hd

lemma stripe_map [Fintype I] [Finite J] (tr : S.Trace k)
    (c : ℕ → I × Bool → ℤ) (d : ℕ → J × Bool → ℤ) (M : ℕ → Matrix J I ℤ)
    (h : ∀ᶠ n in S.U, ∀ j i b,
      (M n j i).natAbs * Digit.val ^ ((H n).low (c n (i,b))).len ≤
        Digit.val ^ ((H n).low (d n (j,b))).len) :
    t.C.Map (fun n => copZ (H n) (M n)) (t.stripe H tr c) (t.stripe H tr d) :=
  Obj.copZ_mark (B := t.B) tr.weight_tendsto Therm.front H c d M h

lemma stripe_hot [Finite I] (tr : S.Trace k)
    (c : ℕ → I × Bool → ℤ) (L : ℕ → Region) [S.Brief L]
    (h : ∀ᶠ n in S.U, ∀ i, (L n).len ≤ ((H n).high (c n i)).len) :
    t.C.back (fun n => rise _ (L n) (H n)) (t.stripe H tr c) = ⊤ := by
  let X n := (H n).all (I × Bool)
  let Y n := (X n).high (c n)
  let Z n := (L n).all (I × Bool)
  have y (n) : (Y n).Shorter (X n) := .of_le ((X n).high_le _)
  have z : ∀ᶠ n in t.B.U, (Z n).Shorter (Y n) := h
  apply Subtype.ext
  refine (t.B.highBits_val Therm.front_lt (z.mono fun n hz => hz.trans (y n)) _).trans ?_
  rw [← Obj.highBits_highBits (.of_forall y) z]
  change (Obj.highBits Z (Obj.highBits _ (Obj.mark t.B Therm.front X c))) =
    Obj.anchor _ _ _
  rw [Obj.highBits_mark (B := t.B) tr.weight_tendsto Therm.front X c]
  exact Obj.highBits_anchor z _

end SchwarzBounds.Tint

end OAI.NumberTheory.Transcendence.PeriodBounds
