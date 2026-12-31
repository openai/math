module

public import OAI.NumberTheory.Langlands.BUP.UltraAPI
import OAI.NumberTheory.Langlands.Price.Comparison
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Flywheel
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Bill
public import OAI.NumberTheory.Langlands.Calibration.API
public import OAI.NumberTheory.Langlands.PairTransport
public import OAI.NumberTheory.Langlands.Price.Deformation.DeformationAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Spark
import OAI.NumberTheory.Langlands.BUP.Matches.UltraPhase

/-!
# Winding up calibrated charges

Powered difference expression and quote cost. The admitting action
may be over fewer coefficients if HC holds for the transitions.
As in usage of Flywheel, we only need charge recurrence, not
readings of the perturbed charges to be invariant.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair

open ActionA Calibration Filter DG Recast
open scoped Ac Topology

variable [Serre.Available.{0}] {I : Type} {U : UFrame I}
    {H : Ac.{0}} [Tensor H] [Abel H] [Measured H] [TensorMeasured H]
    {E : Ac.{0}} [Abel E] [Measured E]
    {F : AF (world U H) E} {A : Active F} {T : Store.{0}} {d : Stored T A} {r : T.Region}
    {C : DGCat.{0}} [Stable C] {J : Type*} {v : Album F C.triCat J} {y : ActionA E (world U H)}
    {K : BUP U (fun _ => C)} {q : (regular (world U H)).ModData y F}

namespace Album.SetUp

variable (s : v.SetUp q d r) (m : Reel s.player K) (z : Recast F) (P : Price C.triCat)

/-- Recurrence read on acceleration. -/
def Replays {α : Type} [TopologicalSpace α] (χ : C.triCat → α) : Prop :=
  ∀ Y (X : K.pre.Obj), Nonempty (CategoryTheory.Iso (m.acc.untri.obj Y) (K.ob X)) →
    Tendsto (fun i => χ (X.val i)) U.f (𝓝 (χ Y))

variable {ι : Type} [Finite ι] {dims : ι → ℕ} {g : Panel dims}
  (a : v.Band g) (b : Budget)
  {N : Ac.{0}} [Tensor N] [Abel N] [Measured N]
  (j : TFun N H)

abbrev patch := s.turn.restrict j

/-- Price flags (at the patch action). -/
structure Tuned : Prop where
  hc : j.HC
  reg : Regular (s.patch j)
  lit : Lit (s.patch j) P
  complete : P.Complete

variable {s m z P j} [BUP.Law] [U.CI] [PowerAPI]
  [Law.Calc] [TensorMeasured N] [LocalAPI N] [Price.Deformation]

lemma quotes
    (h : s.Ready m z) (disp : s.Displays m P)
    (fits : a.Fits b P) (fast : s.Accelerated m z a)
    (t : s.Tuned P j)
    {χ : C.triCat → ℝ} (play : s.Replays m χ) (ch : IsCharge χ)
    (adm : χ ∈ dir (s.patch j) P) {L : ℝ} (pos : 0 < L) (bound : Bound P χ L) :
    Quotes (stepBank U (fun _ => H)) (s.booth a b P).station χ (100 * L) := by
  let e := (100 * L)⁻¹
  have bnd : Bound P (e • χ) (1/100) := by
    intro X
    change |e * χ X| ≤ _
    have he : 0 < e := by unfold e; positivity
    rw [abs_mul, abs_of_pos he]
    refine (mul_le_mul_of_nonneg_left (bound X) he.le).trans (le_of_eq ?_)
    unfold e
    field_simp
  have c : IsCharge (e • χ) := by
    intro _ _ _ hx
    simp only [Pi.smul_apply, ch hx, smul_add]
  have plus := spark_perturb t.reg t.lit t.complete
    ((dir _ _).smul_mem e adm) c bnd
  have plain := spark_close t.lit ((Price.Close.refl P).mono (by norm_num))
  let value Y :=
    ((K.nowPrice (fun _ => P) disp.fits.priced).Z (m.acc.untri.obj Y)).re
  have paid Y (X : K.pre.Obj) (i : Nonempty (CategoryTheory.Iso (m.acc.untri.obj Y) (K.ob X))) :
      Tendsto (fun i => (P.Z (X.val i)).re) U.f (𝓝 (value Y)) := by
    dsimp only [value]
    rw [Price.Z_iso _ i.some]
    exact (Complex.continuous_re.tendsto _).comp (disp.fits.tendsto_Z X)
  refine ⟨by positivity, fun Y => value Y + e * χ Y, value,
    powered h disp fits fast ⟨_,fun _ => plus.hc t.hc,fun Y X i =>
      (paid Y X i).add (tendsto_const_nhds.mul (play Y X i))⟩,
    powered h disp fits fast ⟨_,fun _ => plain.hc t.hc,paid⟩, fun X => ?_⟩
  rw [add_sub_cancel_left]
  unfold e
  field_simp

lemma cquotes
    (h : s.Ready m z) (disp : s.Displays m P)
    (fits : a.Fits b P) (fast : s.Accelerated m z a)
    (t : s.Tuned P j)
    {χ : C.triCat → ℂ} (play : s.Replays m χ) (ch : IsCharge χ)
    (adm : Admits (s.patch j) P χ) {L : ℝ} (pos : 0 < L)
    (bound : ∀ X, ‖χ X‖ ≤ L * P.mass X) :
    Deal.CQuotes (stepBank U (fun _ => H)) (s.booth a b P) χ (100 * L) := by
  refine ⟨quotes a b h disp fits fast t ?_ ?_ adm.1 pos ?_,
          quotes a b h disp fits fast t ?_ ?_ adm.2 pos ?_⟩
  · exact fun Y X i => (Complex.continuous_re.tendsto _).comp (play Y X i)
  · intro _ _ _ k; exact congrArg Complex.re (ch k)
  · intro X; exact (Complex.abs_re_le_norm _).trans (bound X)
  · exact fun Y X i => (Complex.continuous_im.tendsto _).comp (play Y X i)
  · intro _ _ _ k; exact congrArg Complex.im (ch k)
  · intro X; exact (Complex.abs_im_le_norm _).trans (bound X)

end Album.SetUp
end OAI.NumberTheory.Langlands.LatticeModifications.Pair
