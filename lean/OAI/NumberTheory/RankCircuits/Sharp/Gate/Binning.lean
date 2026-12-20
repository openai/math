module

public import OAI.NumberTheory.RankCircuits.Sharp.Gate.Scatter

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real Stage

variable {K : Type} [Field K]

namespace Stage

variable {R : Stage K} {x y : R.A} {l : Line} {a b c H : ℝ}

/-- Bounded slopes. -/
structure Bounded (R : Stage K) (l : Line) (H : ℝ) (x : R.A) : Prop where
  lo : R.Slope l (-H) x
  hi : R.Slope (-l) (-H) x

/-- Slope label with tolerance. -/
structure Near (R : Stage K) (l : Line) (ε a : ℝ) (x : R.A) : Prop where
  lo : R.Slope l (a-ε) x
  hi : R.Slope (-l) (-(a+ε)) x

variable {ε δ : ℝ}

lemma Near.mono (h : R.Near l ε a x) (e : ε ≤ δ) : R.Near l δ a x :=
  ⟨h.lo.lower (by cash), h.hi.lower (by cash)⟩

lemma Near.keep (h : R.Near l ε a x) (e : ε < δ) :
    R.Matches (R.box l (a-δ) (a+δ)) x x := by
  intro p
  rw [box_def,h.lo.high_eq (by cash),h.hi.high_zero (by cash),sub_zero]

lemma Near.flip (h : R.Near l ε a x) : R.Near (-l) ε (-a) x :=
  ⟨h.hi.lower (by cash),by rw [neg_neg]; exact h.lo.lower (by cash)⟩

lemma Near.clip (h : R.Near l ε a x) (hs : R.Slope l b x) (he : 0 ≤ ε) :
    R.Near l ε (max a b) x := by
  rcases le_total b a with e|e
  · rwa [max_eq_left e]
  exact ⟨hs.lower (by cash),h.hi.lower (by cash)⟩

lemma Matches.keep (h : R.Matches (R.box l a b) x y) {m} (e : m.Compatible l)
    (hx : R.Slope m c x) : R.Slope m c y := by
  intro p; rw [h p]; exact (hx p).box (mark_safe e) _ _

end Stage

/-- Uniform slope bins. -/
structure Mesh where
  step : ℝ
  rad : ℝ
  pos : 0 < step
  room : step ≤ rad

namespace Mesh

variable (m : Mesh)

def n : ℤ := ⌈m.rad / m.step⌉ + 1

def tick (i : ℤ) := i * m.step

lemma tick_mono : Monotone m.tick := by
  intro _ _ e
  cash [m.pos] unfold [tick]

lemma tick_add (i : ℤ) : m.tick (i+1) = m.tick i + m.step := by
  cash unfold [tick]

lemma edges :
    m.tick (-m.n) < -m.rad ∧ m.rad < m.tick m.n ∧ m.tick m.n ≤ 3*m.rad := by
  constructor
  · cash [m.pos] unfold [tick,n]
  constructor
  · cash [m.pos] unfold [tick,n]
  cash [m.pos,m.room] unfold [tick,n]

lemma length : -m.n < m.n := by
  cash [m.pos,m.room] unfold [n] over ℝ

abbrev I := ↥(Finset.Ico (-m.n) m.n)

lemma size : (Fintype.card m.I : ℝ) = m.n - (-m.n : ℤ) := by
  rw [Fintype.card_coe, Int.card_Ico]
  cash [m.length]

lemma short : Fintype.card m.I ≤ 6 * (m.rad / m.step) := by
  rw [m.size]
  cash [m.pos,m.room] unfold [n]

def label (i : m.I) := m.tick i

def right (i : m.I) := m.label i + m.step

lemma bound (i : m.I) : |m.label i| ≤ 3*m.rad := by
  have h := Finset.mem_Ico.mp i.property
  cash [m.edges.2.2,m.pos] unfold [tick,label]

lemma order (i : m.I) : m.label i ≤ m.right i := by cash [m.pos] unfold [right]

lemma near {R : Stage K} {x y : R.A} {l : Line} {i : m.I}
    (h : R.Matches (R.box l (m.label i) (m.right i)) x y) :
    R.Near l m.step (m.label i) y :=
  ⟨(h.low (m.order i)).lower (by cash [m.pos]),h.upper (m.order i)⟩

end Mesh

namespace Game

variable (G : Game K) [G.Live] {g : ℝ} {x : G.Signal}

/-- Bin slopes on an interval. -/
lemma mesh (m : Mesh) (hg : 1 ≤ g) (cnt : Fintype.card m.I ≤ exp g)
    (hx : Integer g x) (l : Line) :
    G.Get g (fun U => ∃ f : m.I → G.Signal, (∑ i, f i) = x ∧
      (∀ i, Integer (65*g) (f i)) ∧
      ∀ w ∈ U, w.R.Bounded l m.rad (w.e x) →
        ∀ i, w.Box l (m.label i) (m.right i) x (f i)) := by
  rw [m.size] at cnt
  refine (G.bin hg hx l _ m.tick_mono _ _ m.length cnt).map ?_

  rintro U ⟨f,e,_,sm,h⟩
  refine ⟨fun i => f i, (Finset.sum_attach _ f).trans e, fun i => sm i, ?_⟩
  intro w hw hb i
  simpa only [m.tick_add,Mesh.right,Mesh.label] using
    h w hw _ (-m.rad) m.edges.1 (by rw [neg_neg]; exact m.edges.2.1) hb.lo hb.hi i

end Game

namespace Mesh

lemma cover (m : Mesh) {R : Stage K} {r : ℝ} (hr : 0 < r)
    {x : R.A} (hx : R.Rate r x) {l : Line}
    (lo : R.Mark l (-m.rad*r) x) (hi : R.Mark (-l) (-m.rad*r) x) :
    ∑ i, R.box l (m.label i) (m.right i) x = x := by
  simp only [box_def,right,label, ← tick_add]
  refine (Finset.sum_attach _ (fun i => R.high l (m.tick i) x - R.high l (m.tick (i+1)) x)).trans ?_
  rw [Game.telescope (fun i => R.high l (m.tick i) x) m.length.le,
      hx.high_eq lo (by cash [m.edges.1]),
      hx.high_zero hi (by cash [m.edges.2.1]),sub_zero]

end Mesh
end OAI.NumberTheory.RankCircuits.Sharp
