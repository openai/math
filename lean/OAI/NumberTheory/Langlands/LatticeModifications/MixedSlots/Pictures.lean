module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Register
public import OAI.NumberTheory.Langlands.LatticeModifications.Duration.PictureRectangle
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology
import OAI.NumberTheory.Langlands.LatticeModifications.Duration.Tail
import all OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.PicturePrice
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Average

/-!
# Picture prices and rectangles; follows `PressureRoots.PicturePrice`
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Plaque Wall MGL MulOpposite

variable {a : Trial w}

/-- Reframe in every block. -/
abbrev Trial.Reframe (a : Trial w) {i} (x y : a.Pose i) :=
  ∀ b, PressureRoots.Reframe (x b) (y b)

namespace Trial

private lemma emblems [HaveLocale] {i} {x y : a.Pose i} (h : a.Reframe x y) :
    Linked (D := w.setting) (w.strings w.base (a.sites x)) (w.strings w.base (a.sites y))
      (w.stone (a.sites x)) (w.stone (a.sites y)) := by
  let := l.action
  let := w.setting.action
  let G := l.geometry.pi w.Slot
  choose j n eq using fun z : w.Slot => (h z.1).slot z.2
  refine ⟨j, ?_, ?_⟩
  · let d := w.label (a.sites x)
    let e := w.label (a.sites y)
    have : e = G.view d (1,j,n) := by
      funext z
      change ((y z.1).pair z.2).label = _
      rw [eq z]
      rfl
    change w.setting.plaques.diagram e = _
    rw [this]
    exact w.globe.diagram_view d j n
  · funext z
    change ((y z.1).pair z.2).string _ = _
    rw [eq z]
    rfl

end Trial

namespace Stamp

variable [HaveLocale]
  {d : Stamp w} {H : d.Header} {X : d.Rig} {h : H.On X.cell}
  {b : d.A.bunker.Ledger}
  {Ω : Type} [MeasurableSpace Ω] {x : Assay a.Pose Ω}

lemma Printed.picture_price (printed : d.Printed H X h b a x) (v) :
    ∀ᶠ i in a.U.f, ∀ y z : a.Pose i, a.Reframe y z →
      d.costs X a v ⟨i,y⟩ = d.costs X a v ⟨i,z⟩ := by
  filter_upwards [printed.repr v] with i hi y z eq
  obtain ⟨f,g,hf,hg,e⟩ := (Trial.emblems eq).frames X.M X.r d.t
  exact (hi _ f hf).trans ((DFunLike.congr_fun e v).trans (hi _ g hg).symm)

end Stamp

open ArithmeticIntersections Arith Duration Compression

variable [HaveSys] {B : Base} {T : PlaceTower} {K : LabelKit} {R : RateAtlas K}
  [LengthComplete B.R.G] (f : Festival B T R)

namespace Trial

variable [ShellAPI] [HaveTrajectory]

variable (a)

lemma rect_picture (hf : ∀ e : (B.prime p).Eval, (f.choir e).Valid)
    (t : w.Tree) (τ : a.Times) {i}
    (st : ∀ b, ((a.r b).s i).Strict p (fun z => ((w.word b).shape z).order) (w.badges b))
    (hd : ∀ b, ∀ k ∈ (w.badges b), 0 ≤ τ b i k)
    {x y : a.Pose i} (h : a.Reframe x y) :
    a.rect f t τ i x = a.rect f t τ i y := by
  have e : a.block f τ i x = a.block f τ i y := by
    funext b
    exact rectangle_reframe f hf (τ b) i (st b) (hd b) (h b)
  rw [rect, rect, e]


end Trial

/-- Eventual validity checks for trial rectangles, at lengthy duration. -/
def Rectifies (w : Piece l) (f : Festival B T R) : Prop :=
  ∀ (a : Trial w) (t : w.Tree) (τ : a.Times), a.Lengthy τ →
    ∀ᶠ i in a.U.f, (∀ x, a.rect f t τ i x ≤ 0) ∧
      ∀ x y, a.Reframe x y → a.rect f t τ i x = a.rect f t τ i y

omit [HaveSys] in
lemma Trial.strict (a : Trial w) (b) :
    ∀ᶠ i in a.U.f, ((a.r b).s i).Strict p
      (fun z => ((w.word b).shape z).order) (w.badges b) := by
  unfold Schedule.Strict
  rw [eventually_all_finset]
  intro j hj
  have h := a.valid_r b
  obtain ⟨h₁,h₂⟩ := h.strict j hj
  filter_upwards [h.s.side j hj, (h.s.color j hj).eventually (h₁.eventually.and h₂.eventually)]
    with i hs hi
  rwa [hs]

lemma rectangle_small_on {y : ℕ → S.QuakeShape} {I : Type} (r : Station I l y) (A : Badges)
    (d : I → Badge → ℝ) (i) (hd : ∀ k ∈ A, 0 ≤ d i k) (X : r.poses A i) :
    rectangle f r A d i X ≤ 0 := by
  refine le_of_eq_of_le ?_
    (rectangle_small f r A (fun i k => max 0 (d i k)) i (fun _ => le_max_left ..) X)
  apply batch_congr
  intro j hj
  simp only [signal, max_eq_right (hd _ (Badges.mem_withZoom.mp hj).1)]

lemma rectifies [ShellAPI] [HaveTrajectory]
    (hf : ∀ e : (B.prime p).Eval, (f.choir e).Valid) : Rectifies w f := by
  intro a t τ h
  filter_upwards [eventually_all.mpr a.strict,
      eventually_all.mpr (fun b => (h b).positive)] with i st dur
  have hd : ∀ b, ∀ k ∈ (w.badges b), 0 ≤ τ b i k := fun _ _ hk => (dur _ _ hk).le
  exact ⟨fun x => fold_small _ _ (fun b => rectangle_small_on f _ _ _ _ (hd b) _) t,
    fun _ _ => a.rect_picture f hf t τ st hd⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
