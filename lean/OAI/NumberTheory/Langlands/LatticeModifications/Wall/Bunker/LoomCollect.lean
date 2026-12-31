module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Policy.LatchMeet
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Readout

/-!
# Gate selector ties
-/

@[expose] public section

open Filter Topology
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker

open AG
open Pillar

variable {R : Roster} {S : Shape R}
variable {B : Bunker S}
variable {i j : B.I} {f : (B.M i).Transplant (B.M j)}
variable {D : B.Ledger}

namespace Policy
variable {n : ℕ} {g : Fin n → B.Site → ℝ}

/-- A selector for j at threshold c; full if g j hits c but no earlier
entry did; zero if some earlier entry hits twice c. -/
private structure Picks (i : B.I) (g : Fin n → B.Site → ℝ)
    (j : Fin n) (c : ℝ) (a : B.Site → ℝ) : Prop where
  low : 0 ≤ a
  high : a ≤ 1
  read : B.Readable i a
  mem : a ∈ B.costs
  gate (s) : 0 < a s → 0 < g j s
  early (s) : 0 < a s → ∀ k < j, g k s < c+c
  full (s) : c ≤ g j s → (∀ k < j, g k s < c) → a s = 1

variable (p : B.Policy)
include p

private lemma pick (hg : ∀ j, B.Jamb i (g j)) {c : ℝ}
    (pos : 0 < c) (lat : B.Latch (fun _ => c)) (j : Fin n) :
    ∃ a, Picks i g j c a := by
  let d : B.Site → ℝ := fun _ => c+c
  have hd : B.Latch d := p.latch_add lat lat
  obtain ⟨b,hb,le,_⟩ := p.latch_meet (p.latch_inf lat (hg j).latch)
    (fun k : Set.Iio j => p.latch_sub hd (p.latch_inf hd (hg k).latch) inf_le_left)
  change ∀ s u, u ≤ b s ↔ u ≤ min c (g j s) ∧
    ∀ k : Set.Iio j, u ≤ c+c - min (c+c) (g k s) at le
  have val (s) := (le s _).mp le_rfl
  have hi (s) : b s ≤ c := le_trans (val s).1 (min_le_left ..)
  refine ⟨c⁻¹ • b, fun s => mul_nonneg (by positivity) (hb.nonneg s),fun s => ?_,
    ?_,B.costs.smul_mem _ hb.mem,?_,?_,?_⟩
  · simpa [pos.ne'] using mul_le_mul_of_nonneg_left (hi s) (inv_nonneg.mpr pos.le)
  · intro s t e
    have eg k : g k s = g k t := (hg k).has.readable _ _ e
    have iff' (u) : u ≤ b s ↔ u ≤ b t := by simp only [le,eg]
    rw [Pi.smul_apply,Pi.smul_apply,le_antisymm ((iff' _).mp le_rfl) ((iff' _).mpr le_rfl)]
  · intro s h
    exact (pos_of_mul_pos_right h (inv_nonneg.mpr pos.le)).trans_le
      ((val s).1.trans (min_le_right ..))
  · intro s h k hk
    have h' : 0 < b s := pos_of_mul_pos_right h (inv_nonneg.mpr pos.le)
    by_contra! g
    have r := (val s).2 ⟨k,hk⟩
    rw [min_eq_left g,sub_self] at r
    exact h'.not_ge r
  · intro s h g
    have e : b s = c := (hi s).antisymm ((le s c).mpr ⟨le_min le_rfl h,fun k =>
      le_sub_comm.mpr ((min_le_right ..).trans (by simpa using (g k k.2).le))⟩)
    simp [e,pos.ne']

private lemma threshold (D : B.Ledger) (i) {t : ℝ} (ht : 0 < t)
    (g : Fin n → B.Site → ℝ) :
    ∃ c : ℝ, B.Latch (fun _ => c) ∧ 0 < c ∧ c ≤ t ∧
      ∀ j k, 0 < g j (p.mic D i k) → c+c ≤ g j (p.mic D i k) := by
  have ev : ∀ᶠ u in 𝓝[>] (0 : ℝ), u ≤ t ∧
      ∀ j k, 0 < g j (p.mic D i k) → u+u ≤ g j (p.mic D i k) := by
    apply mem_nhdsWithin_of_mem_nhds
    refine (eventually_le_nhds ht).and (eventually_all.mpr fun j =>
      eventually_all.mpr fun k => eventually_all.mpr fun h => ?_)
    exact (continuousAt_id.add continuousAt_id).eventually
      (eventually_le_nhds (by simpa using h))
  obtain ⟨u,hu,ut,small⟩ := (eventually_mem_nhdsWithin.and ev).exists
  obtain ⟨c,hc,pos,l⟩ := p.small_jamb i hu
  exact ⟨_,hc.latch,pos,l.le.trans ut,
    fun j k h => (add_le_add l.le l.le).trans (small j k h)⟩

lemma choose_masks (D : B.Ledger) (hg : ∀ j, B.Jamb i (g j))
    (cov : ∀ s, ∃ j, 0 < g j s) :
    ∃ F : Fin n → B.Site → ℝ, (∀ j, B.Readable i (F j) ∧ F j ∈ B.costs ∧ 0 ≤ F j ∧ F j ≤ 1 ∧
      (∀ s, 0 < F j s → 0 < g j s)) ∧
      (∀ s, ∃ j, F j s = 1) ∧ (∀ k, ∃! j, 0 < F j (p.mic D i k)) := by
  obtain ⟨t,ht,hcov⟩ := p.uniform_costs (fun j => (hg j).latch.mem) cov
  obtain ⟨c,hc,pos,l,small⟩ := p.threshold D i ht g
  choose F P using p.pick hg pos hc
  have cov' s : ∃ j, F j s = 1 := by
    obtain ⟨j,hj⟩ := hcov s
    let X : Set (Fin n) := {k | c ≤ g k s}
    obtain ⟨k,hk,first⟩ := Set.Finite.exists_minimalFor id X X.toFinite ⟨j,l.trans hj⟩
    exact ⟨k,(P k).full s hk (fun m h => lt_of_not_ge fun hm => h.not_ge (first hm h.le))⟩
  refine ⟨F,fun j => ⟨(P j).read,(P j).mem,(P j).low,(P j).high,(P j).gate⟩,cov',fun k => ?_⟩
  have ne {j l} (hj : 0 < F j (p.mic D i k)) (hl : 0 < F l (p.mic D i k)) :
      j ≤ l :=
    le_of_not_gt fun h => ((P j).early _ hj l h).not_ge (small _ _ ((P l).gate _ hl))
  obtain ⟨j,h⟩ := cov' (p.mic D i k)
  have pos := h.symm ▸ (show (0:ℝ) < 1 from zero_lt_one)
  exact ⟨j,pos,fun l hl => (ne hl pos).antisymm (ne pos hl)⟩

end Policy

namespace Estate

open Orchard
open Cube
variable {σ : Type} {E : B.Estate σ}

namespace Sound
variable (s : E.Sound) (p : D.Paid)
include s p

lemma tolls_quiet {a b f g : B.Site → ℝ} {x y : σ → ℝ}
    (ha : B.Has i a) (hb : B.Has i b) (read : B.Readable i f)
    (cov : ∀ z, 0 < f z → 0 < g z)
    (h : E.Quiet g (x-y) (a-b)) :
    s.tolls D i (E.crown i x a) f = s.tolls D i (E.crown i y b) f := by
  have := s.neBot
  obtain ⟨k,ik,hg,_,q⟩ := ((B.eventually_below i).and (s.eventually_quiet h)).exists
  rw [s.crown_sub (ha.above ik) (hb.above ik)] at q
  obtain ⟨_,ht⟩ := ik
  rw [← s.tolls_move p ht (E.crown i x a) read,
    ← s.tolls_move p ht (E.crown i y b) read,s.pull_crown ht ha,s.pull_crown ht hb]
  exact s.tolls_eq p hg cov q


lemma collects [Finite σ] : (E.loom D).Collects := by
  intro n z a lo g good gate cov quiet
  change Vtx n → B.Site → ℝ at a
  change Fin n → B.Site → ℝ at g
  have := s.neBot
  have ev : ∀ᶠ i in B.skyfilter, ∀ t, lo ≤ level t → B.Has i (a t) ∧
      E.crown i (z t) (a t) ∈ (B.M i).special.gd.weak :=
    eventually_all.mpr fun t => eventually_all.mpr fun ht =>
      s.eventually_crown (good t ht).2
  have eg : ∀ᶠ i in B.skyfilter, ∀ j, B.Jamb i (g j) :=
    eventually_all.mpr fun j => s.eventually_jamb (gate j)
  obtain ⟨i,w,hg⟩ := (ev.and eg).exists
  obtain ⟨F,hF,c,uniq⟩ := s.choose_masks D hg cov
  refine ⟨F,fun t j => s.tolls D i (E.crown i (z t) (a t)) (F j),
    fun j x => ?_,c,fun t ht j => ?_,fun t ht => ?_,fun t u j step ht => ?_⟩
  · obtain ⟨_,_,low,high,k⟩ := hF j
    exact ⟨low x,high x,fun ne => k x ((low x).lt_of_ne ne.symm)⟩
  · obtain ⟨r,m,l,h,_⟩ := hF j
    exact s.tolls_tail p (good t ht).1 (w t ht).1 (w t ht).2 r m l h
  · exact (s.tolls_total D _ F uniq).trans (s.gross_H p i _ _).symm
  · exact s.tolls_quiet p (w u (by rw [step.edge.level]; exact Nat.le_succ_of_le ht)).1 (w t ht).1 (hF j).1
      (hF j).2.2.2.2 (quiet t u j step ht)

end Sound
end Estate
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker
