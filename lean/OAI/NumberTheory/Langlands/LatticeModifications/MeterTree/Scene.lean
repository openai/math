module

public import OAI.NumberTheory.Langlands.LatticeModifications.MeterTree.Tally
public import OAI.NumberTheory.Langlands.LatticeModifications.Portico
public import OAI.NumberTheory.Langlands.LatticeModifications.Hasse.Pair
public import OAI.NumberTheory.Langlands.LatticeModifications.LatStandard
public import OAI.NumberTheory.Langlands.Witt.Frame.FrameQ
public import OAI.NumberTheory.Langlands.Fr.Span
public import OAI.NumberTheory.Langlands.Witt.Frame.FrameMap

/-!
# Geometry input to a meter tree

Matching through precision is between *framed* lattices, not entries.
A scene at one sector is a trajectory per insertion lane, plus
through-links at each pool. Trajectories move by (twisted) powers
of a normalized Laurent zip. Links may include a normal comparison
of two shadows; this is certified by one priced free square. No
exact containment or depth/precision requirement outside links.

Aperture: paths/slots may be unused beyond active level L.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MeterTree

variable {T : MeterTree}

open Hasse Matrix _root_.OAI.NumberTheory.Langlands.Witt

variable {p : ℕ} [Fact p.Prime]
  {ι : Type} [Fintype ι] [DecidableEq ι]
  {b n : ℕ}

abbrev Glass (p : ℕ) [Fact p.Prime] (n : ℕ) := MatUnit n (AinfQ p (Cp p))

/-- Pair relative to a Laurent matrix: standard and its move. -/
def basePair (D : ℕ) (W : Glass p n) : Hasse.Pair p D n (unitBall (Tilt p (Cp p))) where
  M := Lat.std ..
  T := MatUnit.map (algebraMap _ _) W
/-- Zip realization of reads and losses. -/
def Zip (D : ℕ) (W : Glass p n) (r : Tape b ℕ) (f : Tape b ℝ) : Prop :=
  let x := basePair D W
  x.Margin b ∧
    ∃ (s : Sig b n) (δ : s.State → Fin (2*b) → ℝ) (g : x.Graph s),
      Tape.read s = r ∧ Tape.write s δ = f ∧
      ∀ i j, Portico (g.C i j.castSucc).sub (x.rail b j.succ).sub
        (g.C i j.succ).sub (g.U i j).sub LinearMap.id
        (s.rank (s.go i j)) (δ i j)

/-- Insert a Laurent matrix via a chosen indexing of coordinates. -/
def refocus (e : Fin n ≃ ι) : Glass p n →* Fr p ι :=
  (Units.map (Matrix.reindexRingEquiv _ e).toRingHom.toMonoidHom).comp
    (MatUnit.map (algebraMap _ _))

/-- Physical twist on frames. -/
def twirl (k : ℤ) : Fr p ι →* Fr p ι :=
  GeneralLinearGroup.map ((Witt.Frame.frob : FrameC p ≃+* _) ^ k).toRingHom

/-- Unfolded seeds at levels ≤ L. -/
def Trajectory (D L : ℕ) (m : ℤ) (r : Tape b ℕ) (f : Tape b ℝ)
    (Y : ℕ → Fr p ι) : Prop :=
  0 < L → ∃ (n : ℕ) (W : Glass p n) (e : Fin n ≃ ι),
    Zip D W r f ∧
    ∀ k, k < L → Y (k+1) = Y k * twirl (m - k*D) (refocus e W)

/-- Exact columns, spanned over W(O). -/
def columnsOf (X : Fr p ι) : Submodule (AinfC p) (ι → FrameC p) :=
  LinearMap.range (Fr.cols X.val)

def Like (d : ℝ) (X Y : Fr p ι) : Prop :=
  Fr.SubAt d X Y ∧ Fr.SubAt d Y X

/-- A priced square (normal comparison). -/
def Square (a : ℚ) (C H C' H' : Fr p ι) (r : ℕ) (price : ℝ) : Prop :=
  Portico (columnsOf C) (columnsOf H) (columnsOf C') (columnsOf H')
    (a • LinearMap.id) r price

/-- Link via comparison from inputs to desired outputs. -/
def Link (d d' : ℝ) (a : ℚ) (X₁ X₂ Y₁ Y₂ : Fr p ι) (r : ℕ) (price : ℝ) : Prop :=
  ∃ C H C' H', Square a C H C' H' r price ∧
    Like d X₁ C ∧ Like d X₂ H ∧ Like d' Y₁ C' ∧ Like d' Y₂ H'

/-- Normal and insertion loss multiplier at level k.
With phase m at level zero, actual phase m-kD here. -/
def phase (p D : ℕ) (m : ℤ) (k : ℕ) : ℝ := (p : ℝ) ^ (m - (k:ℤ)*D)

/-- Scene at one sector on the true frames X. For unary, only w
matters (input as output). For pairs, d is the precision requested
at the input of a normal link, w at its output. Recut phase m. -/
def Scene (D L : ℕ) (m : ℤ) (a : T.Pool → ℚ)
    (F : T.Tariff) (X : T.Row → Fr p ι) (d w : T.Pool → ℝ) : Prop :=
  (T.pair = false → F.normal = 0 ∧ F.normalLoss = 0) ∧
  ∃ Y : T.Lane → ℕ → Fr p ι,
    (∀ l, Trajectory D L m (F.read l) (F.loss l) (Y l)) ∧
    (T.pair = false → ∀ z, T.level z ≤ L →
      Like (w z) (X (z, T.left)) (Y T.left (T.level z))) ∧
    (∀ hp z, T.level z ≤ L →
      Link (d z) (w z) (a z)
        (X (z, T.left)) (X (z, T.right hp))
        (Y T.left (T.level z)) (Y (T.right hp) (T.level z))
        F.normal (phase p D m (T.level z) * F.normalLoss))

namespace Like

variable {d : ℝ} {X Y Z : Fr p ι}

lemma refl (X : Fr p ι) : Like d X X := ⟨.refl _, .refl _⟩
lemma symm (h : Like d X Y) : Like d Y X := ⟨h.2, h.1⟩
lemma trans (h : Like d X Y) (g : Like d Y Z) : Like d X Z :=
  ⟨h.1.trans g.1, g.2.trans h.2⟩
lemma mono (h : Like d X Y) {t} (ht : t ≤ d) : Like t X Y :=
  ⟨h.1.mono ht, h.2.mono ht⟩

end Like

lemma Scene.mono {D L : ℕ} {m : ℤ} {a : T.Pool → ℚ} {F : T.Tariff} {X : T.Row → Fr p ι}
    {d w d' w' : T.Pool → ℝ} (h : Scene D L m a F X d w)
    {L'} (hL : L' ≤ L)
    (hd : T.pair = true → ∀ z, T.level z ≤ L' → d' z ≤ d z)
    (hw : ∀ z, T.level z ≤ L' → w' z ≤ w z) :
    Scene D L' m a F X d' w' := by
  obtain ⟨h0, Y, ht, hs, hp⟩ := h
  refine ⟨h0, Y, ?_, fun h z hz => (hs h z (hz.trans hL)).mono (hw z hz), ?_⟩
  · intro l hpos
    obtain ⟨n, W, e, hW, he⟩ := ht l (hpos.trans_le hL)
    exact ⟨n, W, e, hW, fun k hk => he k (hk.trans_le hL)⟩
  intro h z hz
  obtain ⟨_, _, _, _, hs, h1, h2, h3, h4⟩ := hp h z (hz.trans hL)
  exact ⟨_, _, _, _, hs, h1.mono (hd h z hz), h2.mono (hd h z hz), h3.mono (hw z hz), h4.mono (hw z hz)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.MeterTree
