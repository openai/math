module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Catalyst
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Louden
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.PageProof
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Docket
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select

/-!
# Catalyst reading by counter-amplification

Use a second battery of reciprocal rank, reducing to
the calibrated reading as in PageProof. Neither the first nor the
second battery need be bounded. The use of the second amplifier
lets us reason without repeating the economic theory with
a different currency.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {a b : Batch M.N} {x : Qty} {y : Col → ℝ} {m : I → Marker}
variable (E : Battery M)

def counter : Battery M := fun i =>
  ((M.bench i).has_rank (levelOf E i)⁻¹
    (inv_nonneg.mpr ((M.bench i).rank_nonneg _))).choose

theorem levels (i) : levelOf (counter E) i = (levelOf E i)⁻¹ :=
  ((M.bench i).has_rank _ (inv_nonneg.mpr ((M.bench i).rank_nonneg _))).choose_spec

abbrev both (a : Batch M.N) := amp (counter E) (amp E a)

theorem weight_eq {i} (e : 0 < levelOf E i) :
    weight M (both E a) i = weight M a i := by
  apply Finset.sum_congr rfl
  intro j _
  let X := ((a i).term j).aux
  change (M.bench i).rank ((X ⊗ₒ E i) ⊗ₒ counter E i) = (M.bench i).rank X
  rw [Bench.rank_tensor, Bench.rank_tensor]
  change _ * levelOf E i * levelOf (counter E) i = _
  rw [levels, mul_inv_cancel_right₀ e.ne']

variable {E}

theorem spark (e : ∀ᶠ i in s.U.f, 0 < levelOf E i) (h : Spark s x y m a) :
    Spark s x y m (both E a) := by
  refine ⟨⟨h.allowed, h.terms, h.slots, h.widths, h.positive, ?_⟩,
    h.white, h.le, h.upper, h.gate, h.spare⟩
  obtain ⟨R, k⟩ := h.mass
  exact ⟨R, (e.and k).mono fun i t => by rw [weight_eq E t.1]; exact t.2⟩

variable {f : Tape M (amp E a) (amp E b)}
variable (hp : ∀ i, (p i).Full)
include hp

theorem harmless (al : ∀ᶠ i in s.U.f, (amp E a).Aligned i)
    (n : Normalized s.U p E f) :
    Harmless s.U p E (collect p E f) := by
  refine ⟨Tendsto.congr' ?_ n.2.1, Tendsto.congr' ?_ n.2.2⟩
  · filter_upwards [al] with i z
    rw [collect, (IsoA.inv_monic _).ker_seq, redeem_ker hp z]
  · filter_upwards [al] with i z
    rw [collect, coker_right _ _ (IsoA.inv_isIso _), redeem_range hp z]

variable {g : Tape M (both E a) (both E b)}

theorem tame (n : Normalized s.U p E f) (h : Boost (counter E) p f g) :
    g.Neutral s p := by
  refine ⟨Tendsto.congr (fun i => ?_) n.2.1, Tendsto.congr (fun i => ?_) n.2.2⟩
  · dsimp only
    rw [boost_ker (hp i) h, levels, div_eq_mul_inv]
  · dsimp only
    rw [boost_range (hp i) h, levels, div_eq_mul_inv]

variable (E)

abbrev page (b : Batch M.N) (p : Lamps M) (i) := Sb ((p i).eval (M.value b i ⊗ₒ E i))

def zoom (L : ∀ i, page E b p i) (i) : Sb (glow p (both E b) i) :=
  turn (counter E) ((glowAmp E b i p).hom.push (L i))

theorem coincide {L H : ∀ i, page E b p i} (e : Agree s p (zoom E L) (zoom E H)) :
    Coincide s.U p E L H := by
  suffices ∀ {A C : ∀ i, page E b p i}, Subtle s p (zoom E A) (zoom E C) →
      Tiny s.U p E (fun i => (A i).defect (C i)) from ⟨this e.1, this e.2⟩
  intro A C k
  refine Tendsto.congr (fun i => ?_) k
  dsimp only [zoom]
  rw [defect_turn _ (hp i), levels, div_eq_mul_inv]
  exact congrArg (· * _) ((p i).gap_push_monic (IsoA.hom_monic _) (A i) (C i))

abbrev zoomBoth (L : ∀ i, Sb (glow p b i)) (i) := turn (counter E) (turn E (L i))
abbrev echoed (r : Receipts M b) := current (counter E) (current E r)

theorem echo (e : ∀ᶠ i in s.U.f, 0 < levelOf E i) (P : Plate p) (r : Receipts M b)
    (ξ : ∀ i, Sb (glow p b i)) (k : Agree s p (P.claim r) ξ) :
    Agree s p (P.claim (echoed E r)) (zoom E (fun i => (p i).wr (ξ i) (E i))) := by
  have eq : P.claim (echoed E r) = zoomBoth E (P.claim r) := by
    funext i
    rw [zoomBoth, turn_claim _ (hp i), turn_claim _ (hp i)]
  rw [eq]
  suffices ∀ {A C : ∀ i, Sb (glow p b i)}, Subtle s p A C →
      Subtle s p (zoomBoth E A) (zoomBoth E C) from ⟨this k.1, this k.2⟩
  intro A C l
  refine Tendsto.congr' ?_ l
  filter_upwards [e] with i t
  rw [zoomBoth, zoomBoth, defect_turn _ (hp i), defect_turn _ (hp i),
    levels, mul_inv_cancel_right₀ t.ne']

variable {E}

theorem zoom_collect (h : Boost (counter E) p f g) (R : Plate p) (i) (e : (amp E a).Aligned i) :
    zoom E (fun j => (collect p E f j).push (plan _ _ j R)) i =
      (g.map p i).push (R.claim (pence _) i) := by
  rw [zoom, collect, ← Mor.seq_push, Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid,
    redeem_push hp e, turn_push (hp i) h, turn_claim _ (hp i)]
  rfl

theorem intact {P R : Plate p} {r : Receipts M b} (fair : Fair s x y m P)
    (ha : Spark s x y m a) (hb : Spark s x y m b) (v : Receipts.Valid s.U r)
    (pl : Plain s.U a) (n : Normalized s.U p E f) (t : Trial s m a P R)
    (ξ : ∀ i, Sb (glow p b i)) (k : Agree s p (P.claim r) ξ) :
    Coincide s.U p E
      (fun i => (collect p E f i).push (plan _ _ i R))
      (fun i => (p i).wr (ξ i) (E i)) := by
  obtain ⟨g, h⟩ := boosted (counter E) p f
  refine coincide E hp (Agree.trans ?_ (echo E hp n.1 P r ξ k))
  exact (agrees hp fair (f := g) (R := R) (r := echoed E r)
    (spark n.1 ha) (spark n.1 hb) v pl (tame hp (g := g) n h) t).congr
      ((align ha.toTwinkle).mono fun i e => (zoom_collect hp h R i e).symm)

open Emission Oriel EyeYear

omit hp in
public theorem catalystProof : CatalystLaw where
  ratifies := by
    intro _ I K _ T x U F m d w y g q r P R a E f t k bal b v fair ha pl n trial h
    have al := align ha.toTwinkle
    exact ⟨harmless k.full (s := t) al n, fun ξ eq =>
      intact k.full fair ha b v pl n trial ξ
        ((sub_eq t bal (vault U m h) _ _).mp eq.symm)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut
