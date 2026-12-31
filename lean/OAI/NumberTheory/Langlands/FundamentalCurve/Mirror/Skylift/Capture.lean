module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Display
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.HubSpace
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Skylift.Panorama
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Premium
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Returns

/-! Solution on one camera sequence. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open Spindle Filter Topology
open scoped Ac

set_option autoImplicit false

variable {I : Type} {U : UFrame I}
variable {C : Ac.{0}} [Abel C] [Tensor C] [Measured C] [TensorMeasured C]
variable {D : Ac.{0}} [Abel D] [Tensor D] [Measured D]
variable {h : Hub U C D}
variable {κ : I → Type} [∀ i, Fintype (κ i)] [∀ i, LinearOrder (κ i)]

open ED Code Torsion Marker Matrix
open scoped Space

namespace Skylift

variable {X : I → C} {A : D} (s : Skylift h κ X A)
variable {n Λ : Type} (r : ∀ i, κ i → Λ) (T : Shifts Λ n)
variable (c : ∀ i, Glass n Λ (X i))

variable [Space C] [LengthComplete C]
variable [Phases] [Division] [TorsionData]
variable [Fintype n] [DecidableEq n]
variable {r T c}

variable [Fintype Λ] [PhaseLaws] [UnaryLaws] [TorsionLaws] [Random.API]
variable (f : Focus U T s.gr r c)
include f


open Tray Survey

omit [Fintype Λ] [PhaseLaws] [UnaryLaws] [TorsionLaws] [Random.API] in
private lemma small (p) {d : ℤ} (hd : 0 < d) (u) {J : Type} [Fintype J] (e : J → P) (i) :
    rk (samples (probes c p d u) e i) ≤ d * len C (X i) :=
  (Tray.rk_le _ _).trans (((f.valid i).aerial.air p).mass hd _).le

variable (B : s.Balanced r T)
include B

private lemma fill {p} (hp : p ≠ 0) {d : ℤ} (hd : 0 < d) (u)
    {J : Type} [Fintype J] (e : J → P) {K : Λ → Type} [∀ l, Fintype (K l)]
    (card : ∀ l, Fintype.card (K l) = d + deg (T l) p)
    (m : ∀ l, K l → J) (hi : ∀ l, Function.Injective (red ∘ e ∘ m l)) :
    d * (∑ l, len D (s.cell r l).obj) ≤
        roi (fun l => s.reels r c l p d u) e m ∧
      Tendsto (s.Expense r T c p d u e) U.f (𝓝 0) := by
  obtain ⟨fee,lim,hfee⟩ := f.sharp hp
  let toll l : ℝ := deg (T l) p

  let t := probes c p d u
  have est : ∀ᶠ i in U.f,
      d * len C (X i) ≤
        (∑ k, Harvest.gain (s.gr i) (samples t e i) k (m (r i k))) + ∑ k, fee i k ∧
      s.Expense r T c p d u e i ≤ 2*(∑ k, fee i k) +
        ∑ k, toll (r i k) * s.block i k := by
    filter_upwards [hfee] with i hfee
    have stab : ((c i).R p).Stable (Fringe (s.gr i)) := by
      refine (f.valid i).wind.stable ?_ hp
      rintro a b _ ⟨k,rfl|rfl⟩ _ ⟨x,hx,rfl⟩
      · exact (f.wind i a b).ker k hx
      · exact (f.wind i a b) k hx
    exact (((f.valid i).aerial.air p).credit stab hd u).harvest (s.gr i)
      (fun k => m (r i k)) (fun k => hi _) hfee (fun k => by exact_mod_cast card _)
      (s.small f p hd u e i)
  constructor
  · rw [←add_zero (roi ..)]
    exact le_of_tendsto_of_tendsto ((s.cost_cells r).const_mul _)
      ((s.returns r t e m).add lim) (est.mono (fun _ => And.left))
  · have h : Tendsto (fun i => ∑ k, toll (r i k) * s.block i k) U.f (𝓝 0) := by
      convert s.weights r toll; exact (B.mean p).symm
    have hi := (lim.const_mul 2).add h
    rw [mul_zero,add_zero] at hi
    exact squeeze_zero' (Eventually.of_forall fun i =>
      Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (est.mono (fun _ => And.right)) hi


lemma captures [Space D] [SurveyLaw] (hl : h.Linear) :
    s.Captures r T c := by
  choose w optic mount using s.optics hl f
  have survey : Survey.Valid T (s.reels r c) w := {
    optic := optic
    symm := B.symm
    mean := B.mean
    moment _ := B.moment _ _
    cap p _ hd u _ _ e := le_of_tendsto_of_tendsto'
      (s.cost_pieces r _ e) ((s.cost_cells r).const_mul _) (s.small f p hd u e)
    fill hp hd u _ _ _ _ card e m hi := (s.fill f B hp hd.1 u e card m hi).1
    high := s.panorama f
  }
  constructor
  · intro l
    obtain ⟨b,hb⟩ := SurveyLaw.resolve survey l
    exact ⟨b,⟨_,hb⟩,fun a => hb.gauge.symm ▸ mount l a,hb.gauge.symm ▸ (optic l).fits.same 0⟩
  · intro J _ q h hq
    let K l := Fin (q.actual (T l)).toNat
    have card l : (Fintype.card (K l) : ℤ) = q.actual (T l) :=
      (congrArg _ (Fintype.card_fin _)).trans (Int.toNat_of_nonneg (hq l).pos.le)
    have ex l : Nonempty (K l ↪ J) := Function.Embedding.nonempty_of_card_le
      (by exact_mod_cast (card l).le.trans (hq l).lt.le)
    let m l := (ex l).some
    exact (s.fill f B h.ne (Awning.up_query h hq).1 q.u q.pt card
      (fun l => m l) (fun l => h.inj.comp (m l).injective)).2

end Skylift

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
