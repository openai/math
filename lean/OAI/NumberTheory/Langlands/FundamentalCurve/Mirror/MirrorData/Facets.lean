module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData.Edges

/-!
# Installing facet conditions in a surface system
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData

open Random
open Filter Topology
open scoped NNReal

variable {T L K V : Type} [AddCommGroup T] [CompleteLattice L] [Ranked L] [CutOK L]


variable {J : Type}

/-- Surface state respects cuts on the family of graphs. -/
def Sections.Obeys (s : Sections T L) (r : J → ℤ) (b : J → T) (F : J → L) : Prop :=
  ∀ j z, s.graph (r j) (b j) z ≤ F j

variable [Fintype J]

theorem sum_vertex (r : J → ℤ) (p : ℤ) (f : J → ℝ) :
    (∑ v : Vertex r p, f v.1) = ∑ j, ((p : ℝ)-r j)^2 * f j := by
  simp [Vertex, Fintype.sum_sigma]

variable [AddCommGroup V]

/-- Data for imposing graph constraints at a fixed scale. -/
structure Facing (M : MirrorData L V) (x y : V) (N : ℝ≥0) (B H : ℤ)
    (I : V → Instrument T L K) (r : J → ℤ) (b : J → T)
    (S : Sections T L → Prop)
    extends System (I x) (fun p => I (y + p • x))
      (Twist.graphs B H r) (M.target x y N B H r ⊤) S where
  probes (j : J) : M.Sized N (y + r j • x) (I (y + r j • x))
  wide (j : J) : ∃ a : ℝ, M.High (y + r j • x) a ∧
    (N : ℝ)*a ≤ B * (r j : ℝ)^2 + H
  roots : RootCounts T
  free (j : J) : Untangled r b (r j) (b j)

namespace Facing

variable {M : MirrorData L V} {x y : V} {N : ℝ≥0} {B H : ℤ}
  {I : V → Instrument T L K} {r : J → ℤ} {b : J → T} {S : Sections T L → Prop}
  (h : M.Facing x y N B H I r b S)

include h

/-- Impose one more graph cut. -/
theorem step {s : Sections T L} (hs : S s)
    {F F' : J → L} (hF : s.Obeys r b F) (j : J)
    (same : ∀ i, i ≠ j → F i = F' i) (hj : F j = ⊤)
    (fin : M.d (y + r j • x) (F' j) ≠ ⊥) :
    ∃ u, S u ∧ u.Obeys r b F' ∧
      s.mass - u.mass ≤
        M.target x y N B H r F - M.target x y N B H r F' + rk (⊤ : L) := by
  obtain ⟨k,hw,u,hu,sub,cut,loss⟩ := h.impose hs (r j) (b j) (F' j)
  refine ⟨u,hu,?_,loss.trans ?_⟩
  · intro i z
    by_cases hi : i = j
    · subst i; exact cut z
    · rw [← same i hi]
      exact (sub _ _).trans (hF i z)
  obtain ⟨e,he⟩ := vertices r b h.roots _ _ (h.free j)
  obtain ⟨a,hi,wide⟩ := h.wide j
  have wt : ((I (y + r j • x)).wt k : ℝ) =
      B * (r j : ℝ)^2 + H + Fintype.card (Vertex r (r j)) := by
    rw [hw, Twist.graphs_line, ← vertex_card]
    push_cast
    rfl
  refine ((h.probes j).cost hi e _ wide wt fin).trans ?_
  rw [hw, target_width _ _ _ _ _ _ _ j same hj, row,
    ← sum_vertex r (r j) (fun i => rk (F' j ⊔ F i))]
  gcongr with v
  apply rk_mono
  apply sup_le_sup_left
  rw [Sections.graph, he v]
  exact hF v.1 _

/-- Lower estimate after all graph conditions. -/
theorem reach {F : J → L} (fin : ∀ j, M.d (y + r j • x) (F j) ≠ ⊥) :
    ∃ s, S s ∧ s.Obeys r b F ∧
      M.target x y N B H r F ≤ s.mass + Fintype.card J * rk (⊤ : L) := by
  classical
  let C (W : Finset J) (j) := if j ∈ W then F j else ⊤
  have aux (W : Finset J) : ∃ s, S s ∧ s.Obeys r b (C W) ∧
      M.target x y N B H r (C W) ≤ s.mass + W.card * rk (⊤ : L) := by
    induction W using Finset.induction_on with
    | empty =>
      rw [show C ∅ = ⊤ by ext; simp [C]]
      obtain ⟨s,hs,hm⟩ := h.full
      exact ⟨s, hs, fun _ _ => le_top, by simpa⟩
    | @insert j W hj ih =>
      obtain ⟨s,hs,hF,hm⟩ := ih
      obtain ⟨u,hu,hF',loss⟩ := h.step (F' := C (insert j W)) hs hF j
        (fun i hi => by simp [C,hi]) (by simp [C,hj]) (by simpa [C] using fin j)
      refine ⟨u,hu,hF',?_⟩
      rw [Finset.card_insert_of_notMem hj]
      push_cast
      linarith only [loss,hm]
  simpa only [show C Finset.univ = F by ext; simp [C], Finset.card_univ] using aux Finset.univ

end Facing

/-- Instrument division lemma: release zeros, keeping mass and
constraints and readout away from them. -/
class Division : Prop where
  divide {T L K : Type} [AddCommGroup T] [Infinite T] [CompleteLattice L] [Ranked L]
    [CutOK L] {I : Instrument T L K} (h : Live I)
    {J : Type} [Fintype J] (e : J ↪ T) (k : K) {Y : T → L} (he : ∀ j, Y (e j) = ⊥) :
    ∃ l Z, I.wt l = I.wt k - Fintype.card J ∧ I.mass k Y = I.mass l Z ∧
      ∀ x, x ∉ Set.range e → Z x = Y x ∧ I.read k Y x = I.read l Z x

/-- Horizontal readout under graph conditions. -/
def Shade (I : Instrument T L K) (w : ℤ) (r : J → ℤ)
    (b : J → T) (F : J → L) (z : T) (u : L) : Prop :=
  ∃ k Y t, I.wt k = w ∧ u ≤ I.read k Y t ∧
    ∀ j, Y (line (r j) (b j) z) ≤ F j

/-- One column at given cost. -/
def Column (I G : Instrument T L K) (B H : ℤ) (r : J → ℤ)
    (b : J → T) (F : J → L) (W : Finset T) (p : ℕ) (v : ℝ) : Prop :=
  ∃ k Y, ∃ (e : Vertex r 0 ↪ T),
    G.wt k = H + Fintype.card (Vertex r 0) ∧ v ≤ G.mass k Y ∧
    (∀ u, e u ∉ W ∧ Y (e u) ≤ F u.1) ∧
    ∀ z ∈ W, Shade I (B + Fintype.card J - p) r b F z (Y z)

private def earlier (a : ℕ ↪ T) (p : ℕ) : Fin p ↪ T :=
  ⟨fun i => a i.val, a.injective.comp Fin.val_injective⟩

namespace Facing

variable [Infinite T] [Division] {M : MirrorData L V} {x y : V} {N : ℝ≥0} {B H : ℤ}
  {I : V → Instrument T L K} {r : J → ℤ} {b : J → T} {S : Sections T L → Prop}
  {F : J → L}
  (h : M.Facing x y N B H I r b S)

include h

private theorem peel (hx : Live (I x)) (hy : Live (I y))
    {W : Finset T} {a : ℕ ↪ T} (unt : ∀ n, Untangled r b 0 (a n))
    (avoid : ∀ n z, z ∈ W → ∀ j, a n ≠ line (r j) (b j) z)
    {p : ℕ} {s : Sections T L} (hs : S s) (ho : s.Obeys r b F)
    (prev : ∀ i < p, ∀ z, s.read (a i) z = ⊥) :
    ∃ u, S u ∧ u.Obeys r b F ∧
      (∀ i < p+1, ∀ z, u.read (a i) z = ⊥) ∧
      Column (I x) (I y) B H r b F W p (s.mass - u.mass) := by
  obtain ⟨k,wt,u,hu,sub,cut,loss⟩ := h.impose hs 0 (a p) ⊥
  rw [zero_smul, add_zero] at wt loss
  obtain ⟨e,he⟩ := vertices r b h.roots _ _ (unt p)
  refine ⟨u,hu, (fun j z => (sub _ _).trans (ho j z)), ?_,
    k, s.graph 0 (a p), e, ?_, ?_, ?_, ?_⟩
  · intro i hi z
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
    · exact bot_unique ((sub _ _).trans_eq (prev i hi z))
    · simpa [Sections.graph] using cut z
  · rw [wt, Twist.graphs_line, ← vertex_card]
    simp
  · refine loss.trans (sub_le_self _ ?_)
    rw [← hy.good.mass_bot k]
    exact hy.good.mass_mono k bot_le
  · intro v
    constructor
    · exact fun hz => avoid p _ hz _ (by simpa using he v)
    · rw [Sections.graph, he]
      exact ho v.1 _
  intro z hz
  obtain ⟨t,ht,read⟩ := h.restrict hs z
  obtain ⟨l,Y,wt',-,off⟩ := Division.divide hx (earlier a p) t (Y := s.horiz z)
    (fun i => prev _ i.isLt z)
  refine ⟨l,Y,a p, ?_, ?_, ?_⟩
  · rw [wt', ht, Fintype.card_fin]; rfl
  · have hfree : a p ∉ Set.range (earlier a p) := by
      rintro ⟨i,hi⟩
      exact i.isLt.ne (a.injective hi)
    rw [← (off _ hfree).2, Sections.graph, line_zero]
    exact read (a p)
  · intro j
    have hfree : line (r j) (b j) z ∉ Set.range (earlier a p) := by
      rintro ⟨i,hi⟩
      exact avoid i.val z hz j hi
    rw [(off _ hfree).1]
    exact ho j z

/-- A strip of columns with aggregate lower bound. -/
theorem strip (hx : M.Sized N x (I x)) (hy : Live (I y))
    (hb : Function.Injective b)
    (fin : ∀ j, M.d (y + r j • x) (F j) ≠ ⊥)
    {c : ℝ} (hc : M.Low x c)
    {p : ℕ} (hp : N*c + (B + (Fintype.card J : ℝ)) + 1 ≤ (p : ℝ)) (W : Finset T) :
    ∃ v : Fin p → ℝ, (∀ i, Column (I x) (I y) B H r b F W i.val (v i)) ∧
      M.target x y N B H r F - Fintype.card J * rk (⊤ : L) ≤ ∑ i, v i := by
  obtain ⟨a,unt,avoid⟩ := verticals r b h.roots hb W
  let g := M.target x y N B H r F - Fintype.card J * rk (⊤ : L)
  have aux (m : ℕ) : ∃ s, S s ∧ s.Obeys r b F ∧
      (∀ i < m, ∀ z, s.read (a i) z = ⊥) ∧
      ∃ v : Fin m → ℝ, (∀ i, Column (I x) (I y) B H r b F W i.val (v i)) ∧
        g ≤ s.mass + ∑ i, v i := by
    induction m with
    | zero =>
      obtain ⟨s,hs,ho,hg⟩ := h.reach fin
      exact ⟨s,hs,ho,by simp,0,(fun i => i.elim0), by simpa [g] using sub_le_iff_le_add.mpr hg⟩
    | succ m ih =>
      obtain ⟨s,hs,ho,prev,v,hv,hg⟩ := ih
      obtain ⟨u,hu,ho',prev',col⟩ := h.peel hx.toLive hy unt avoid hs ho prev
      refine ⟨u,hu,ho',prev',Fin.snoc v (s.mass - u.mass), ?_, ?_⟩
      · intro i
        induction i using Fin.lastCases with
        | last => simpa using col
        | cast j => simpa using hv j
      · rw [Fin.sum_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        linarith only [hg]
  obtain ⟨s,hs,-,prev,v,hv,hg⟩ := aux p
  refine ⟨v,hv,hg.trans (add_le_of_nonpos_left (h.detects hs ?_))⟩
  intro t z
  obtain ⟨k,wt,read⟩ := h.restrict hs z
  refine (read t).trans_eq (hx.trace_zero (earlier a p)
    (fun i => prev _ i.isLt z) hc ?_ t)
  rw [wt]
  simpa [Twist.graphs] using hp

end Facing

end OAI.NumberTheory.Langlands.FundamentalCurve.Mirror.MirrorData
