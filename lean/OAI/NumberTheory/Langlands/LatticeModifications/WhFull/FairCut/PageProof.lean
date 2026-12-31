module

public import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut.Page
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Pocket
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lamp.Charge
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Docket
import OAI.NumberTheory.Langlands.LatticeModifications.WhFull.Impeller.Select

/-!
# Backing split readings by a BP plan

Assuming Fair, spark packets, a neutral tape, and permissions
as specified in `Page`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut

open PIT FullTest Supply Filter Impeller

open EyeYear
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {p : Lamps M}

def pence (a : Batch M.N) : Receipts M a :=
  fun i j => Slip.penny M i (a.words i j)

variable {a b : Batch M.N} {i : I}

theorem pence_valid {U} (h : Plain U a) : Receipts.Valid U (pence a) :=
  h.mono fun _ z j => Slip.penny_valid (z j)

theorem bridge_pence :
    bridge p (pence a) i = payin p a i := by
  rw [bridge, payin]
  congr 1
  funext j
  unfold pence
  erw [Slip.penny_map, Bench.Eye.map_aid, Active.wr_aid, Mor.aid_seq]

theorem payin_iso (hp : ∀ i, (p i).Full) (e : a.Aligned i) :
    (payin p a i).IsIso := by
  rw [← bridge_pence]
  have t := carries (pence a) i hp e
  have id (j) : (fee (pence a) i p j).IsIso := by
    unfold fee pence
    erw [Slip.penny_map, Bench.Eye.map_aid]
    exact Mor.IsIso.aid _
  exact Mor.Monic.isIso (t.monic (fun j => (id j).monic))
    (t.epic (fun j => (id j).epic))

theorem in_push (hp : ∀ i, (p i).Full) (e : a.Aligned i) (P : Plate p) :
    (payin p a i).push (plan p a i P) = P.claim (pence a) i := by
  rw [← bridge_pence]
  exact claim _ i hp e P

section
variable {B : Bench} (l : Lamp B) {X Y Z : l.C}

theorem ker_left {f : Mor X Y} (h : f.IsIso) (g : Mor Y Z) :
    l.ν (f ≫ₐ g).ker.obj = l.ν g.ker.obj := by
  rw [Mor.ker_seq]
  refine l.ν_iso (((f.pull g.ker).incl_monic.seq h.monic).iso g.ker.incl_monic ?_)
  rw [Mor.range_seq, Sb.range_incl, Sb.range_incl, h.epic.push_pull]

theorem coker_right (f : Mor X Y) {g : Mor Y Z} (h : g.IsIso) :
    l.ν (f ≫ₐ g).range.quot = l.ν f.range.quot := by
  rw [Mor.range_seq]
  refine l.ν_iso ((h.epic.seq (g.push f.range).proj_epic).iso f.range.proj_epic ?_)
  rw [Mor.ker_seq, Sb.ker_proj, Sb.ker_proj, h.monic.pull_push]

end

variable {x : Qty} {y : Col → ℝ} {m : I → Marker} {P R : Plate p}

def Agree (s : Station I) (p : Lamps M) {X : ∀ i, (p i).C} (L H : ∀ i, Sb (X i)) :=
  Subtle s p L H ∧ Subtle s p H L

section
variable {X Y : ∀ i, (p i).C} {U V W : ∀ i, Sb (X i)}

theorem Agree.symm (h : Agree s p U V) : Agree s p V U := ⟨h.2, h.1⟩

theorem Agree.trans (h : Agree s p U V) (k : Agree s p V W) : Agree s p U W :=
  have t {A C : ∀ i, Sb (X i)} (a : Subtle s p A V) (b : Subtle s p V C) : Subtle s p A C :=
    squeeze_zero (fun i => (p i).ν_nonneg _) (fun i => (p i).gap_triangle ..)
      (by simpa only [Lamp.gap, add_zero] using Tendsto.add a b)
  ⟨t h.1 k.1, t k.2 h.2⟩

theorem Agree.push (h : Agree s p U V) (f : ∀ i, Mor (X i) (Y i)) :
    Agree s p (fun i => (f i).push (U i)) (fun i => (f i).push (V i)) :=
  ⟨squeeze_zero (fun i => (p i).ν_nonneg _) (fun i => (p i).gap_push ..) h.1,
   squeeze_zero (fun i => (p i).ν_nonneg _) (fun i => (p i).gap_push ..) h.2⟩

theorem Agree.congr (h : Agree s p U V) (e : ∀ᶠ i in s.U.f, U i = W i) : Agree s p W V :=
  ⟨Tendsto.congr' (e.mono fun i t => by dsimp only; rw [t]) h.1,
   Tendsto.congr' (e.mono fun i t => by dsimp only; rw [t]) h.2⟩

end

theorem plan_agree (hp : ∀ i, (p i).Full) (h : Twinkle s y m a) (t : Trial s m a P R) :
    Agree s p (fun i => plan p a i P) (fun i => plan p a i R) := by
  suffices ∀ {L H : Plate p},
      (∀ A, Picks s.U a.words A → Ble s p m (fun i => L.cut i (A i)) (fun i => H.cut i (A i))) →
        Subtle s p (fun i => plan p a i L) (fun i => plan p a i H) from
    ⟨this fun A k => (t A k).1, this fun A k => (t A k).2⟩
  intro L H g
  exact (budget h).thin hp _ _
    (.of_forall fun i => (paid (pence a) i hp L).defect_iso (paid (pence a) i hp H))
    (lightSelect a.words (fun i A => (L.cut i A).defect (H.cut i A)) g)

theorem pence_agree (hp : ∀ i, (p i).Full) (h : Twinkle s y m a) (t : Trial s m a P R) :
    Agree s p (R.claim (pence a)) (P.claim (pence a)) :=
  have eq Q := (align h).mono fun _ e => in_push hp e Q
  (((plan_agree hp h t).push (payin p a)).congr (eq P)).symm.congr (eq R)

variable {r : Receipts M b} {f : Tape M a b}

theorem agrees (hp : ∀ i, (p i).Full) (fair : Fair s x y m P)
    (ha : Spark s x y m a) (hb : Spark s x y m b) (v : Receipts.Valid s.U r)
    (pl : Plain s.U a) (n : f.Neutral s p) (t : Trial s m a P R) :
    Agree s p (fun i => (f.map p i).push (R.claim (pence a) i)) (P.claim r) := by
  have g := fair f ha hb
  exact ((pence_agree hp ha.toTwinkle t).push _).trans
    ⟨g.1 _ _ (pence_valid pl) v, g.2 n _ _ (pence_valid pl) v⟩

theorem redeem_push (hp : ∀ i, (p i).Full) (e : a.Aligned i) :
    (redeem p i f).push (plan p a i R) = (f.map p i).push (R.claim (pence a) i) := by
  rw [redeem, Mor.seq_push, in_push hp e]

theorem redeem_ker (hp : ∀ i, (p i).Full) (e : a.Aligned i) :
    (p i).ν (redeem p i f).ker.obj = (p i).ν (f.map p i).ker.obj :=
  ker_left _ (payin_iso hp e) _

theorem redeem_range (hp : ∀ i, (p i).Full) (e : a.Aligned i) :
    (redeem p i f).range = (f.map p i).range :=
  (payin_iso hp e).epic.range_seq _

open Emission Oriel

theorem pageProof : PageLaw where
  honors := by
    intro _ I K _ T x U F m d w y g q r P R a f t k hp b v fair ha pl n trial h
    have aligned := align ha.toTwinkle
    obtain ⟨u, iso⟩ := climb t hp (fun i => redeem _ i f) h
      (Tendsto.congr' (aligned.mono fun _ e => (redeem_ker k.full e).symm) n.1)
      (Tendsto.congr' (aligned.mono fun _ e => by dsimp only; rw [redeem_range k.full e]) n.2)
    refine ⟨u, iso, ?_⟩
    rw [redirect, deposit, price, ← ULPlan.sub_push]
    exact (sub_eq t hp (vault U m h) _ _).mpr ((agrees k.full fair ha b v pl n trial).congr
      (aligned.mono fun _ e => (redeem_push k.full e).symm))

end OAI.NumberTheory.Langlands.LatticeModifications.WhFull.FairCut
