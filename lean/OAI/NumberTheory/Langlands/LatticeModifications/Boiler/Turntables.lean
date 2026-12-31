module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Delivery
public import OAI.NumberTheory.Langlands.LatticeModifications.Hum.Change
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Boiler.Ballad
import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Gap

/-!
# Backward deliveries

Sometimes the split comes parameter-first: a bank read backwards.
Rotate the pairings on already powered bills. The resulting powered gift
is transported to the desired one by the common output spectator braid.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Boiler

open Mirror Filter Hum
open scoped Ac ENNReal

section
variable {C₁ C₂ C₃ : Ac} [Abel C₁] [Abel C₂] [Abel C₃]
  {X : C₁} {Y : C₂} {Z : C₃}
  {a : Shutter X} {b : Shutter Y} {c : Shutter Z}

abbrev swap (s : SnapSplit a b c) : SnapSplit b a c where
  ram := s.ram.swap
  balanced t := ⟨fun _ _ _ => (s.balanced t).right .., fun _ _ _ => (s.balanced t).left ..⟩

variable [EMeasured C₁] [EMeasured C₂] [EMeasured C₃]
  {d : ℕ} {x : JetFlag a d} {y : JetFlag b d} {z : JetFlag c d}

lemma swap_jets {s : SnapSplit a b c} (j : s.Jets x y z) :
    (swap s).Jets y x z where
  cost hp hq hr h := j.cost hq hp (hr.trans_eq (add_comm _ _)) h
  height hp hq _ hl := by rw [add_comm]; exact j.height hq hp hl

end

variable {I J : Type} {g : I → Gear} {U : UFrame I} {D E : Wire g}

section
variable {X Y Z : Wire g}

abbrev turn (f : Pair X Y Z) : Pair Y X Z :=
  fun i => (tBraid ..).hom ≫ₐ f i

lemma unturn {f : Pair X Y Z} {a b c} (h : Lead U (turn f) b a c) :
    Lead U f a b c := by
  filter_upwards [h] with i hi
  rwa [Palet.Leads, turn, Palet.map_seq, ((g i).g.braid _ _).eq] at hi

variable {d : ℕ} {o : Order d} {x : Sleeve X} {y : Sleeve Y} {z : Sleeve Z}
  {a : Bill U o x} {b : Bill U o y} {c : Bill U o z}

abbrev swap_pairing {f : Pair X Y Z} (p : Bill.Pairing f a b c) :
    Bill.Pairing (turn f) b a c where
  fieldSplit := swap p.fieldSplit
  depot := swap p.depot
  sends := fun _ _ _ h => p.sends _ _ _ (unturn h)
  floors := p.floors
  jets := swap_jets p.jets
  together := {
    cash := p.together.cash.trans (add_comm ..)
    compat := fun _ _ _ => p.together.compat ..
  }

/-- Braid the output spectators. -/
def flip (q : Cut (pair Z (pair D E))) : Cut (pair Z (pair E D)) :=
  fun i => (g i).c.map (_ ◁ₐ (tBraid ..).hom) (q i)

lemma lead_flip {f : Pair X Y Z} {b a q}
    (h : Lead U (power (turn f) D E) b a q) :
    Lead U (turn (power f E D)) b a (flip q) := by
  filter_upwards [h] with i hi
  have e : turn (power f E D) i =
      power (turn f) D E i ≫ₐ Z i ◁ₐ (tBraid ..).hom := by
    simp only [power, turn, pair, Palet.swim, Palet.plug]
    strings
  rw [e]
  exact hi.seq (le_rfl)

lemma take_flip (z : Sleeve Z) (q : Cut (pair Z (pair D E))) :
    (z.carryBy _).take U (flip q) ≤ (z.carryBy _).take U q := by
  apply gain_mono z.m
  apply Eventually.of_forall
  intro i
  exact (gap_anti_right ((g i).c.wl_leads_wr (z.base i) (tBraid (D i) (E i)).hom) _).trans
    ((g i).c.gap_map ..)

end

variable [Fintype J] {X Y : J → Wire g} {Z : Wire g}
  {x : ∀ j, Sleeve (X j)} {y : ∀ j, Sleeve (Y j)} {z : Sleeve Z} {t e : ℝ≥0∞}

lemma turn_gift {f : ∀ j, Pair (Y j) (X j) Z} (h : ∀ {D E : Wire g}, Light D → Light E →
    GiftCore U (fun j => turn (power (f j) E D))
      (fun j => (x j).carryBy D) (fun j => (y j).carryBy E)
      (z.carryBy (pair E D)) t e) :
    Gift U (fun j => turn (f j)) x y z t e :=
  fun _ _ hd he _ _ q hl hx hy ht =>
    (h hd he _ _ (flip q) (fun j => lead_flip (hl j)) hx hy ht).trans
      (add_le_add (take_flip z q) le_rfl)

lemma gift_congr {f g' : ∀ j, Pair (X j) (Y j) Z}
    (eq : ∀ j, ∀ᶠ i in U.f, f j i = g' j i)
    (h : Gift U g' x y z t e) :
    Gift U f x y z t e := by
  intro D E hd he a b c hl
  refine h D E hd he a b c ?_
  intro j
  filter_upwards [hl j, eq j] with i hi e
  rwa [power, ← e]

lemma triangle {m : I → ℝ} (a b c : Cut Z) :
    edge U m a c ≤ edge U m a b + edge U m b c :=
  le_trans (gain_mono m (.of_forall fun _ => gap_triangle ..)) (gain_add_le m)

lemma take_le (x : Sleeve Z) {p : Cut Z} (h : x.within U p) :
    x.take U p ≤ edge U x.m x.cap x.base := by
  refine (triangle p x.cap x.base).trans ?_
  unfold Sleeve.within at h
  rw [h, zero_add]

lemma free_gift [Nonempty J] {f : ∀ j, Pair (X j) (Y j) Z}
    (h : ∀ j, edge U (x j).m (x j).cap (x j).base ≤ e) :
    Gift U f x y z t e := by
  intro D E hd _ a b c _ hx _ _
  refine le_trans (coins_le ?_) le_add_self
  intro j
  exact (take_le _ (hx j)).trans
    ((carry_edge hd (x j).cap (x j).base).trans_le (h j))

end OAI.NumberTheory.Langlands.LatticeModifications.Boiler
