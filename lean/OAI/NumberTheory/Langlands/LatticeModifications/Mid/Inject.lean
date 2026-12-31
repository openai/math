module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mid.Loupe

/-!
# Strict monics
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mid

open CategoryTheory.Langlands

open Filter Topology
open scoped Ac

variable [GenericKit.{0}] {I : Type} {U : UFrame I}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  {X : I → Type}

variable {Z : Zone X}

namespace Glass

omit [GenericKit] in
lemma push_rk {D : Ac.{0}} [Abel D] [Measured D] {X Y : D}
    {f : Mor X Y} (h : f.Monic) (x) : rk (f.push x) = rk x := by
  have k := f.gap_pull (f.push x) (f.push ⊥)
  rw [h.pull_push, h.pull_push] at k
  have := le_antisymm (f.gap_push x ⊥) k
  simpa [gap, Sb.rk_bot] using this

variable {M : Ac.{0}} [Abel M] [TauDepth M] [Measured M] [LengthComplete M]
  {X Y : FB M}

def along {f : Mor X Y} (h : f.StrictMono) : Glass X Y where
  cut := ((gen M).map f).push
  red d := ((win d).map f).push
  cost := 1
  cut_rk x := (push_rk h.gen x).trans (one_mul _).symm
  red_rk d x := (push_rk (h d) x).trans (one_mul _).symm
  bot _ := Mor.push_bot _
  sup _ := Mor.push_sup _
  clear d x := (genRed_push h d x).symm

end Glass

lemma Auction.holds_top (a : Auction C U Z) (j : ℝ) : a.Holds (fun _ => ⊤) j := by
  intro d x _ _
  simp [genRed_top, gap]

lemma Loupe.reflect [Serre.Available.{0}] [U.CI]
    {a b : Auction C U Z} (g : Loupe a b)
    (f : ∀ i, Mor (a.c.bundle i) (b.c.bundle i))
    (cut : ∀ i, (g.g i).cut = ((gen _).map (f i)).push)
    {w} (c : b.Clears w) :
    a.Clears w := by
  apply g.back c
  intro j hj K k
  refine ⟨fun i => ((gen _).map (f i)).pull (K i), ?_⟩
  have t := k.near ((g.holds hj.1 _).mp (a.holds_top j)) c hj
  simp_rw [via, cut, Mor.push_top] at t
  unfold Auction.Close
  simp_rw [via, cut, Mor.push_pull]
  exact t.congr' (Eventually.of_forall fun i => by
    dsimp
    rw [rdist_comm, rdist_of_le inf_le_left, gap])

end OAI.NumberTheory.Langlands.LatticeModifications.Mid
