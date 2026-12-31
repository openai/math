module

public import OAI.NumberTheory.Langlands.LatticeModifications.Meed.Relay
public import OAI.NumberTheory.Langlands.AG.WeakCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Action.Descend
import OAI.NumberTheory.Langlands.AG.PerfectionClosed
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Exact power, on open signature locus -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Meed
open AG Space _root_.CategoryTheory GhostSystem.Lat Hasse Hasse.Action

variable {p n b D : ℕ} [Fact p.Prime] {k : Type} [CommRing k] [ZeroCast k p] [PerfectRing k p]
  {X : Space k} {G : GD X} {s : GhostSystem p G n} (T : IntegralRelPic p k)
  (F : Action s 1) {Q : Action s D} {M : s.Lat} {σ : Sig b n}

private lemma cuts {I : Type} [Fintype I] {l : I → EPic G} {U : I → Set X.Pt}
    (h : ∀ i, (l i).Cut (U i)) :
    EPic.Cut (∑ i, l i) (⋂ i, U i) := by
  classical
  suffices ∀ t : Finset I, EPic.Cut (∑ i ∈ t, l i) (⋂ i ∈ t, U i) by simpa using this Finset.univ
  intro t
  induction t using Finset.induction_on with
  | empty => simpa using EPic.Cut.zero (G := G)
  | @insert i s hi ih => simpa [hi] using (h i).add ih

variable [PerfectLocal p X] [PerfectLocal p G.arr]
  [IntegralRelPicAPI p k] [FlagAPI]

private lemma exhibit (h : M.Near (F.back M)) (kq : Q.Margin M b)
    (sq : F.back (Q.back M) = Q.back (F.back M)) (hn : 0 < n) (hc : 2*b < p^D)
    (z : Q.Display M σ) :
    EPic.Cut ((2*exponent (p^D) n) • prize T F M) (Q.locus M σ) := by
  obtain emp | ⟨_, K, _, _, _, _, x, hx, -⟩ := (Q.locus M σ).eq_empty_or_nonempty
  · rw [emp]
    exact .empty _
  have hq : 1 < p^D := by have := kq.pos; omega
  obtain ⟨w⟩ := loads (flags.stable (kq.point x) hx) hq hc hn
  have locus : (⋂ i, ⋂ j, (z.stamp i j).sec.nonvanishing) = Q.locus M σ := by
    ext t
    obtain ⟨K, _, _, _, _, x, rfl⟩ := pointPerfect p t
    rw [kq.locus_field]
    simp only [Set.mem_iInter, fun i j => mem_nonvanish (z.stamp i j).line.val (z.stamp i j).sec x]
    change (∀ i j, (z.stamp i j).live x) ↔ _
    simp only [Display.stamp, Comparator.live_iff _ _ _ _ x (Field.toIsField _)]
    change (z.graph x).Full ↔ _
    exact ⟨fun hx => ⟨_, hx⟩, fun hx => hx.full (kq.point x) _⟩
  rw [← locus, ← earned T F z h kq sq hq w]
  refine cuts fun i => (cuts ?_).smul (w.pos i)
  intro j
  exact (EPic.cut_cls.mpr ⟨_, (z.stamp i j).inv, rfl⟩).smul
    (mul_pos (by omega) (Nat.sub_pos_of_lt (Fact.out : p.Prime).one_lt))

lemma strict [ProperDescent k] (model : ModelAPI p k)
    (h : M.Near (F.back M)) (kq : Q.Margin M b)
    (sq : F.back (Q.back M) = Q.back (F.back M)) (hn : 0 < n) (hc : 2*b < p^D)
    (op : IsOpen (Q.locus M σ)) :
    EPic.Cut ((2*exponent (p^D) n) • prize T F M) (Q.locus M σ) := by
  obtain ⟨m⟩ := model kq σ
  let l := (2*exponent (p^D) n) • prize T F M
  let P := l.rep
  have e : P.cls = l := EPic.cls_rep _
  have r := congrArg (EPic.pull m.u) e
  unfold l at r
  rw [EPic.pull_cls, map_nsmul, prize_pull _ _ h] at r
  obtain ⟨s', inv, nz⟩ := (exhibit T (F.pull m.u) (h.pull m.u) (kq.pull m.u)
    (congrArg (·.pull m.u) sq) hn hc m.display).span r
  obtain ⟨s, hs, live⟩ := m.glue kq
    (PerfectLocal.red_closedImm p op.isClosed_compl).universallyClosed
    P.val s' (nz.trans (kq.locus_pull m.u))
  exact ⟨P, e, s, m.inv kq _ _ live (hs.symm ▸ inv), live⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Meed
