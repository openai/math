module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Amount
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Offer.Receipt.PayPair

/-!
# Translation invariance
-/
@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall


namespace WT

open Topology.Langlands
open MeasureTheory
open AG Ordnance Plaques

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ] {d : Dial S σ} {i : R.I}
    [BM (Space R.k)] [Biv (Space R.k)] {a : ℕ}
    {p : Prescription A σ i} {j : ℕ} {e : (S.profile i).Aux → ℕ}
    {μ : (A.alcove d).Stamp}


variable [R.Valid]


omit [BM (Space R.k)] [Biv (Space R.k)] [R.Valid] in
lemma oldLevel_co (j : R.JAll) {V} (h : IsCO V) : IsCO (oldLevel j V) := by
  let e := (Homeomorph.mulLeft j).trans (Homeomorph.mulRight j⁻¹)
  exact ⟨e.isCompact_preimage.mpr h.isCompact, h.isOpen.preimage e.continuous⟩

omit [BM (Space R.k)] [Biv (Space R.k)] in
lemma oldLevel_vol (j : R.JAll) (V) :
    R.Haar.real (oldLevel j V) = R.Haar.real V := by
  unfold Measure.real
  congr 1
  change R.Haar ((j * ·) ⁻¹' ((· * j⁻¹) ⁻¹' (V : Set _))) = _
  rw [measure_preimage_mul, measure_preimage_mul_right]


lemma Chamber.amount_translate (H : Chamber A d i j e p) (t : (A.alcove d).Trusted μ)
    (x : Input S i a) (g : R.J) {b} (h : g.Allows a b) (z) :
    amount p μ (x.post (bounded.translate _ h) rfl) (A.D.wtRep g z) = amount p μ x z := by
  let y : Input S i b := x.post (bounded.translate _ h) rfl
  obtain ⟨u,hu,hx⟩ := H.got t x
  obtain ⟨v,hv,hy⟩ := H.got t y
  obtain ⟨s,E⟩ := H.translate x g h hu hv
  let a := R.wtDiag g
  have e : (amount p μ x).comp (A.D.plaques.chipAct a⁻¹) = amount p μ y := by
    apply E.ext
    rintro V co c ⟨hc,hc',e⟩ hs
    change amount p μ x (A.D.plaques.rep a⁻¹ (A.D.plaques.chip hs)) = _
    rw [rep_chip]
    have eq := hx.pair (H.valid _ _ hu) t hy (H.valid _ _ hv) t
      (oldLevel_co a co) hc co hc' (oldLevel_vol a V) s (z := 1) (w := 1)
      (fun δ => congrArg (1 * ·) ((e δ).price t))
    rw [one_mul, one_mul] at eq; exact eq
  change amount p μ y (A.D.plaques.rep a z) = _
  rw [← e]
  change amount p μ x (A.D.plaques.rep a⁻¹ (A.D.plaques.rep a z)) = _
  rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one]
  rfl

end WT
end OAI.NumberTheory.Langlands.LatticeModifications.Wall
