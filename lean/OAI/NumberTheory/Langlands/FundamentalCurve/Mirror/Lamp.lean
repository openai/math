module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Accelerator
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Broadcast
import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.Burst.Reliable.BurstTape

/-! Lamps: capacity lifts for boosted roots. -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror

open ED Torsion
open Code
open scoped Ac Space

set_option autoImplicit false

open AlignCal Entangle Var
open scoped Matrix.Norms.Elementwise
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Tensor C] [Abel C]
variable [Space N] [Space C] {S : Stage M N C}

variable [Measured C] [TensorMeasured C]
variable [LengthComplete C]
variable [SpaceTensor C] [Wired S]
variable [Phases] [Division] [TorsionData] [UnaryLaws]

open Filter
open _root_.Topology
variable {W : Bank N}


open Press
variable {σ : Type} [Fintype σ] {w : Ctx Noise}
variable {X : σ → C} {r : Roots S w X}

variable {L : Type} [AddCommGroup L] {B : σ → N} {Y : σ → C}
variable {e : ∀ s, IsoA (Y s) (S.amp (B s))} {a : ∀ s, Lease P L (B s)}


structure Lamp (a : ∀ s, Lease P L (B s)) (m : Mantle L (r.boost id B e).sheet) : Prop where
  value (i : σ) x : (m.tile i).q x = (a i).q x
  right (i : σ) {x d f} :
    (a i).emits x d f → (m.tile i).emits x d 0 (fun s => (r.tail i) ◁ₐ f s)

namespace Lamp

omit [LengthComplete C] [Space C] [SpaceTensor C] [Wired S] in
lemma lit [Abel N] [Measured N] [SpaceTensor N] [Nonempty w.pos]
    (h : W.Deep) (hr : r.Valid) (ha : ∀ i, W.signs (a i)) :
    ∃ m : Mantle L (r.boost id B e).sheet, Lamp a m ∧ m.Backed W := by
  choose b hb he using ha
  exact ⟨⟨(hr.boost _ _ _).sheet, fun i => (b i).map (tLeft (r.tail i)) (linear_tLeft _)⟩,
    ⟨fun i => (he i).q, fun i _ _ _ hf => ((he i).emits hf).map _ (linear_tLeft _)⟩,
    fun i => h.amp (hb i) _⟩


variable {m : Mantle L (r.boost id B e).sheet} (hm : Lamp a m)
include hm

omit [LengthComplete C] in
lemma pulse (x d) {n} (b : ∀ s, Burst P (B s) n)
    (hb : ∀ s i, (a s).emits x d ((b s).pulse i)) (i) :
    (m.room.curve x d 0).has ((surround S.amp.toAF X e b).pulse i) := by
  refine m.broadcast
    (f:=fun t s => X s ◁ₐ ((e s).hom ≫ₐ S.amp.map ((b s).pulse i t) ≫ₐ (e s).inv))
    (fun t s => ?_) (fun s => hm.right s (hb s i))
  refine Booster.fits (.refl _) ?_
  simp [AlignCal.Mount.Fits]



lemma cap [PhaseLaws] [TorsionLaws] [Random.API] (x) (U) :
    CapLimit S.amp.toAF X e a U x (m.room.degree x U) := by
  refine ⟨lt_top_iff_ne_top.mpr ((m.room.degree x).ne_top _), fun t ht => ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (((m.room.full x).lim U).eventually_lt_const ht)] with d hd
  intro n b hb he
  rw [EReal.coe_lt_coe_iff,Int.cast_natCast, sub_lt_iff_lt_add, add_comm] at hd
  exact (he.cap_le (hm.pulse x d b hb) U).trans hd.le

end Lamp

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror
