module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Cinder
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CalmPositive
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Diagonal aggregate

For two twinkles at a common marker and limit width, with a
diagonal-mint tape between them:

* sample a single term mapping to a single term;
* use estimates along all such branches;
* fuse to get aggregate estimates.

This gives neutrality: vacancy applies on each branch. With
sparks, `Cinder` applies too (if it holds) to conclude that the
two claim cuts correspond under the tape, up to negligible
defects.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller

open PIT Supply FullTest Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}
variable {i : I}

structure Step (M : Machine I) (i : I) where
  a : Tokens
  d : Tokens
  aux : M.N i
  coin : EntryCoin M i d
  left : Slip M i
  right : Slip M i

instance : Nonempty (Step M i) :=
  ⟨⟨∅, ∅, tUnit _, 0, ⟨∅, ∅, 0⟩, ⟨∅, ∅, 0⟩⟩⟩

namespace Step

variable (z : Step M i)

abbrev b := z.a ∪ z.d

abbrev cell := put M i z.a z.d z.b z.coin

abbrev see (p : Lamps M) := (p i).eye.map z.cell

abbrev sent (P : Plate p) := (z.see p).push (P.signed i z.a z.left)

abbrev want (P : Plate p) := P.signed i z.b z.right

structure Right : Prop where
  disj : Disjoint z.a z.d
  nonneg : 0 ≤ z.d.width
  mint : Mint M i z.d z.coin

end Step

variable {x : Qty} {y : Col → ℝ} {m : I → Marker}
variable {a b : Batch M.N}

abbrev Rows (a : Batch M.N) := ∀ i, (a i).idx → Step M i

def Rung (f : Tape M a b) (r : Receipts M a) (t : Receipts M b)
    (i) (l : (a i).idx → Step M i) : Prop :=
  ∃ (α : Dial M i (a i) (fun j => (l j).a) (fun j => (l j).aux))
    (β : Dial M i (b i) (fun j => (l j).b) (fun j => (l j).aux)),
    (∀ j, (l j).Right) ∧
    (∀ j, (l j).left = r i (α.idx j)) ∧
    (∀ j, (l j).right = t i (β.idx j)) ∧
    α.Diagonal β (f.val i) (fun j => (l j).cell)

def Ladder (U : UFrame I) (f : Tape M a b)
    (r : Receipts M a) (t : Receipts M b) (l : Rows a) : Prop :=
  ∀ᶠ i in U.f, Rung f r t i (l i)

variable {U : UFrame I} {f : Tape M a b}

lemma ladder (h : ∀ᶠ i in U.f, GildUp M i (f.val i)) (r) (t) :
    ∃ l, Ladder U f r t l := by
  unfold Ladder
  apply U.eventually_exists.mp
  filter_upwards [h] with i hi
  obtain ⟨A, B, D, E, α, β, v, width, mint, g⟩ := hi
  have cat j := deg_cat (g.writes.gain j)
  have e : B = (fun j => A j ∪ D j) := funext fun j => (cat j).eq.symm
  subst B
  exact ⟨fun j => ⟨A j, D j, E j, v j, r i (α.idx j), t i (β.idx j)⟩,
    α, β, fun j => ⟨(cat j).disj, width j, mint j⟩, fun _ => rfl, fun _ => rfl, g.diagonal⟩

section

variable {r : Receipts M a} {t : Receipts M b} {l : Rows a} {z : ∀ i, Step M i}

structure Route (U : UFrame I) (a b : Batch M.N) (z : ∀ i, Step M i) : Prop where
  src : Picks U a.words (fun i => (z i).a)
  dst : Picks U b.words (fun i => (z i).b)
  ok : ∀ᶠ i in U.f, (z i).Right

theorem Ladder.route (h : Ladder U f r t l) (k : Picks U l z) : Route U a b z := by
  constructor
  · filter_upwards [h, k] with i ⟨α, β, q⟩ ⟨j, e⟩
    rw [← e]
    exact ⟨_, α.wd j⟩
  · filter_upwards [h, k] with i ⟨α, β, q⟩ ⟨j, e⟩
    rw [← e]
    exact ⟨_, β.wd j⟩
  · filter_upwards [h, k] with i ⟨α, β, q⟩ ⟨j, e⟩
    rw [← e]
    exact q.1 j

theorem Ladder.cost (h : Ladder s.U f r t l) (a₁ : Twinkle s y m a) :
    LoadBound s (fun i _ => m i) (fun i j => (l i j).aux) := by
  obtain ⟨c, hc⟩ := budget a₁
  refine ⟨c, ?_⟩
  filter_upwards [h, hc] with i ⟨α, β, _⟩ m
  refine le_of_eq_of_le ?_ m
  unfold loadMass
  refine Eq.trans ?_ (α.idx.sum_comp _)
  refine Finset.sum_congr rfl fun j _ => ?_
  exact congrArg (· * _) ((M.bench i).rank_eq ((M.bench i).F.iso (α.pos j).aux))

theorem Route.increment (u : Route s.U a b z)
    (ha : Twinkle s y m a) (hb : Twinkle s y m b) :
    Fits s (fun i => (z i).a) m (fun i => (z i).d) ∧
    Allowed s.U s.K s.F (fun i => (z i).d) ∧
    Approaches s.U s.F (fun i => (z i).d.width) 0 :=
  (flash ha u.src).increment (flash hb u.dst) (u.ok.mono fun _ h => h.disj)
    (u.ok.mono fun _ h => h.nonneg)

theorem Route.neutral (u : Route s.U a b z) (g : Aboard s p)
    (ha : Twinkle s y m a) (hb : Twinkle s y m b) :
    Small s p m (fun i => ((z i).see p).ker.obj) ∧
    Small s p m (fun i => ((z i).see p).range.quot) := by
  obtain ⟨R, δ, d, e⟩ := (flash ha u.src).test
  obtain ⟨fits, allowed, width⟩ := u.increment ha hb
  exact g.vacant allowed width (g := fun i => (z i).coin)
    (u.ok.mono fun _ h => h.mint) _ _ R δ d e fits

variable {P : Plate p}

theorem Ladder.branch (h : Ladder s.U f r t l)
    (g : s.Adjusted) (c : Cinder s x y m P)
    (ha : Spark s x y m a) (hb : Spark s x y m b)
    (vr : Receipts.Valid s.U r) (vt : Receipts.Valid s.U t)
    (k : Picks s.U l z) :
    Ble s p m (fun i => (z i).sent P) (fun i => (z i).want P) ∧
    Ble s p m (fun i => (z i).want P) (fun i => (z i).sent P) := by
  have u := h.route k
  obtain ⟨fits, allowed, width⟩ := u.increment ha.toTwinkle hb.toTwinkle
  have B := hb.select g u.dst
  refine c _ _ (ha.select g u.src) B fits allowed
    (B.spare.mono (.of_forall fun _ => Finset.subset_union_right)) width _
    (u.ok.mono fun _ h => h.mint)
    (fun i => (z i).left) (fun i => (z i).right) ?_ ?_
  · filter_upwards [h, k, vr] with i ⟨α, β, _, e, _⟩ ⟨j, hj⟩ v
    rw [← hj, e, ← α.wd j]
    exact v _
  · filter_upwards [h, k, vt] with i ⟨α, β, _, _, e, _⟩ ⟨j, hj⟩ v
    rw [← hj, e]
    change (t i _).Valid (l i j).b
    rw [← β.wd j]
    exact v _

theorem Ladder.pays (h : Ladder s.U f r t l)
    (g : s.Adjusted) (hp : ∀ i, (p i).Full) (c : Cinder s x y m P)
    (ha : Spark s x y m a) (hb : Spark s x y m b)
    (vr : Receipts.Valid s.U r) (vt : Receipts.Valid s.U t) :
    let sent := fun i => (f.map p i).push (P.claim r i)
    Subtle s p sent (P.claim t) ∧ Subtle s p (P.claim t) sent := by
  intro sent
  have joins : ∀ᶠ i in s.U.f,
      ∃ (β : Dial M i (b i) (fun j => (l i j).b) (fun j => (l i j).aux)),
        (β.seam (powerLine hp i)).Cut (fun j => (l i j).sent P) (sent i) ∧
        (β.seam (powerLine hp i)).Cut (fun j => (l i j).want P) (P.claim t i) := by
    filter_upwards [h] with i ⟨α, β, _, e, d, k⟩
    refine ⟨β, ?_, ?_⟩
    · simp only [Step.sent, e]
      exact (k.arrow _).push (α.seam_cut _ (hp i).bright P (r i))
    · simp only [Step.want, d]
      exact β.seam_cut _ (hp i).bright P (t i)
  have bound := h.cost ha.toTwinkle
  constructor
  · refine bound.thin hp _ _ ?_ (lightSelect l (fun _ z => (z.sent P).defect (z.want P))
      fun _ k => (h.branch g c ha hb vr vt k).1)
    exact joins.mono fun _ ⟨_, u, v⟩ => u.defect_iso v
  · refine bound.thin hp _ _ ?_ (lightSelect l (fun _ z => (z.want P).defect (z.sent P))
      fun _ k => (h.branch g c ha hb vr vt k).2)
    exact joins.mono fun _ ⟨_, u, v⟩ => v.defect_iso u

end

public theorem neutral (g : Aboard s p)
    (ha : Twinkle s y m a) (hb : Twinkle s y m b)
    (hg : ∀ᶠ i in s.U.f, GildUp M i (f.val i)) : f.Neutral s p := by
  obtain ⟨l, h⟩ := ladder hg (Office.forms M a) (Office.forms M b)
  refine sails s g.full (fun i j => (l i j).a) (fun i j => (l i j).b) _ _ f
    (fun i j => (l i j).cell) (h.cost ha) ?_ ?_ ?_
  · exact h.mono fun _ ⟨α, β, _, _, _, diag⟩ => ⟨α, β, diag⟩
  · exact lightSelect l (fun _ z => (z.see p).ker.obj)
      fun _ k => ((h.route k).neutral g ha hb).1
  · exact lightSelect l (fun _ z => (z.see p).range.quot)
      fun _ k => ((h.route k).neutral g ha hb).2

public theorem carry {P : Plate p}
    (g : s.Adjusted) (hp : ∀ i, (p i).Full) (c : Cinder s x y m P)
    (ha : Spark s x y m a) (hb : Spark s x y m b)
    (hg : ∀ᶠ i in s.U.f, GildUp M i (f.val i)) :
    f.Sends s P P ∧ f.Fills s P P := by
  constructor
  · intro r t vr vt
    obtain ⟨_, h⟩ := ladder hg r t
    exact (h.pays g hp c ha hb vr vt).1
  · intro r t vr vt
    obtain ⟨_, h⟩ := ladder hg r t
    exact (h.pays g hp c ha hb vr vt).2

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller
