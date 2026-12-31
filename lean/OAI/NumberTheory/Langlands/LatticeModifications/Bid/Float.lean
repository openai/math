module

public import OAI.NumberTheory.Langlands.LatticeModifications.Bid.Expose
public import OAI.NumberTheory.Langlands.LatticeModifications.Bid.BidKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Bursary.Hop
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Context

/-!
# Vacancy for the passive chip

Uniformly exposing the chip, we get the smallness of its
vacancy from the same for minted coins. And we get a corresponding
price-match guarantee when crossing a renewal.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Bid

open Filter Supply PIT Bursary
open scoped Ac Topology

variable {I : Type}

def Thin (s : PIT.Station I) (m : I → Marker) (f : I → ℝ) : Prop :=
  Tendsto (fun i => f i / s.unit m i) s.U.f (𝓝 0)

variable {s : PIT.Station I} {m : I → Marker}

lemma Thin.add {f g} (hf : Thin s m f) (hg : Thin s m g) :
    Thin s m (fun i => f i + g i) := by
  unfold Thin at *
  simpa only [add_zero, add_div] using hf.add hg

lemma Thin.mono {f g} (hf : Thin s m f)
    (h : ∀ᶠ i in s.U.f, 0 ≤ g i ∧ g i ≤ f i) : Thin s m g := by
  refine squeeze_zero' (h.mono fun i hi => div_nonneg hi.1 (s.unit_pos ..).le)
    (h.mono fun i hi => div_le_div_of_nonneg_right hi.2 (s.unit_pos ..).le) hf

lemma Thin.congr {f g} (hf : Thin s m f) (h : ∀ᶠ i in s.U.f, g i = f i) :
    Thin s m g := by
  unfold Thin at *
  exact hf.congr' (h.mono fun _ hi => congrArg (· / _) hi.symm)

variable {M : Machine I} (p : Lamps M) (A : I → Tokens) {D : I → Tokens}
  (v : ∀ i, Spigot (M.V i (D i)))

abbrev chipMap (i : I) :=
  (p i).eval.map (Insert.one ((M.book i).mul (A i) (D i) (A i ∪ D i)) (v i).val)

structure Floats (s : PIT.Station I) (m : I → Marker) : Prop where
  ker : Thin s m (fun i => len _ (chipMap p A v i).ker.obj)
  hole : Thin s m (fun i => len _ (chipMap p A v i).range.quot)
  error (q : ∀ i, (p i).Cut (M.V i (A i)))
      (r : ∀ i, (p i).Cut (M.V i (A i ∪ D i))) :
    (∀ f : Coins M D, Coined s f →
      EvenBle s p m (fun i => (kick p (f i) (A i)).push (q i)) r) →
    Thin s m (fun i => rdist ((chipMap p A v i).push ((p i).wr (q i) (v i).carrier))
      ((p i).wr (r i) (v i).carrier))

variable {p A v}

/-- Float the chip to access the strict pricing at `A∪D`. -/
lemma floats [OpenWater] (hb : ∀ᶠ i in s.U.f, (p i).Balanced) (b : Aboard s p)
    {x} (h : Gentle s x m A) (t : Tender s D) (k : Fits s A m D)
    (hv : ∀ᶠ i in s.U.f, Live (M.bench i) (v i).val) :
    Floats p A v s m := by
  -- Expose, with optional source and target cuts.
  have coins (q : ∀ i, (p i).Cut (M.V i (A i)))
      (r : ∀ i, (p i).Cut (M.V i (A i ∪ D i))) :
      ∃ f : Coins M D, Coined s f ∧
        ∀ᶠ i in s.U.f, QuotesMatch ((p i).wr (q i) (v i).carrier) (chipMap p A v i)
          ((p i).wr (r i) (v i).carrier) (q i) (kick p (f i) (A i)) (r i) := by
    have a i (hi : Live (M.bench i) (v i).val) :=
      expose (b.full i).toFurnished.toGood.bright hi
        ((M.book i).mul (A i) (D i) (A i ∪ D i)) (q i) (r i)
    let (i : I) : Nonempty (Coin (M.bench i) (M.V i (D i))) := ⟨0⟩
    choose! f mf pf using a
    exact ⟨f, hv.mono (fun i hi => .inl (mf i hi)), hv.mono (fun i hi => pf i hi)⟩
  obtain ⟨f, mf, hf⟩ := coins (fun _ => ⊥) (fun _ => ⊥)
  obtain ⟨h₁,h₂⟩ := h.vacancy b t k f mf
  constructor
  · exact Thin.congr ((small_iff hb _).mp h₁) (hf.mono fun i hi => hi.ker)
  · exact Thin.congr ((small_iff hb _).mp h₂) (hf.mono fun i hi => hi.hole)
  · intro q r hp
    obtain ⟨g, mg, hg⟩ := coins q r
    exact Thin.congr ((evenBle_iff hb _ _).mp (hp g mg)) (hg.mono fun i hi => hi.error)

end OAI.NumberTheory.Langlands.LatticeModifications.Bid
