module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Channel.Palm
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Probe
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Clutch
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Lantern

/-!
# # Finite paired packet for channel lifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space Shape Lamp Filter

variable {R : Roster} [ReelBase R] {S S' : Shape R} {D : Setting R}
  {O : Layer S'}

def Packet (scan : Reading D O)
    (dot : Bows S S') (i : R.I) (δ : ℤ)
    {a b : ℕ} {q p : Eon} (lo : q.Valid S' a) (hi : p.Valid S b) : Prop :=
  ∃ (ι : Type) (_ : Finite ι) (P : ι → Probe S' D) (P' : ι → Probe S D),
    Probe.Separates P scan.scan ∧
    ∀ {A : Space R.k} {G : GD A} {n : ℕ} (X : Screen D S)
      (C : Channel G X.toLayer.reed S' n) (le : (q.l : ℕ∞) ≤ n),
      C.Handy le lo hi i dot δ →
      Probe.Spots P' X → ∀ j, Nonempty (Hoist C dot X.reading.scan (P j).scan)

lemma packets [Subsingleton R.I] [Clutch R] [GlowAPI R] [DarkAPI R]
    [ColorAPI R] [ChartedAPI R.k]
    (v : O.Valid) (port : D.Portrait) (scan : Reading D O)
    (dot : Bows S S') (i : R.I) (δ : ℤ) :
    ∃ a, ∀ᶠ q : Eon in atTop, ∀ (lo : q.Valid S' a) b (p : Eon) (hi : p.Valid S b),
      q.t ≤ p.t → Packet scan dot i δ lo hi := by
  obtain ⟨a,ha⟩ := Clutch.separates v port scan i
  use a
  filter_upwards [ha] with q h
  intro lo b p hi le
  obtain ⟨ι,_,x,y,κ,_,f,xy,hf,sep⟩ := h lo b p.t le δ
  obtain ⟨L⟩ := lantern_nonempty S
  let d : κ → Lantern.Dye D := fun k => ⟨f k,(hf k).1,(hf k).2⟩
  let lamp : (S : Shape R) → κ → Probe S D :=
    fun S k => ⟨_,L.scan (d k) S,L.valid _⟩
  let low : ι → Probe S' D := fun j => ⟨_,lo.light i (x j),lo.reed_valid ..⟩
  let high : ι → Probe S D := fun j => ⟨_,hi.light i (y j),hi.reed_valid ..⟩
  refine ⟨ι ⊕ κ,inferInstance,Sum.elim low (lamp S'),Sum.elim high (lamp S),?_,?_⟩
  · intro z b b' same
    exact sep z b b' (fun j => same (.inl j))
      (fun k => L.separates (d k) z (same (.inr k)))
  intro A G n X C e handy spots j
  obtain ⟨m,r⟩ := spots j
  cases j with
  | inl j =>
    exact C.palm_hoist e m handy (xy j).1 (xy j).2.1 (xy j).2.2 _ r
  | inr k =>
    exact L.cross (d k) C dot _ m r
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
