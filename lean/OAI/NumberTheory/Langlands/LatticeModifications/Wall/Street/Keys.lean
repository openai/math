module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Chord
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Etch

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space

variable {k : Type} [Field k] {X Y : Space k} {G : GD X}
    {f : X ⟶ Y} {p : ℕ}
    {ι : Type} [Fintype ι] [DecidableEq ι]

structure Keyboard (ι : Type) (M : QC Y) where
  high {A} (y : Y A) : Submodule A (ι → A)
  low {A} (y : Y A) : Submodule A (ι → A)
  fret {A} (y : Y A) : Fret (M.obj y) (high y) (low y)
  natural {A B} (φ : A ⟶ B) {x : Y A} {y} (h : Y.map φ x = y)
    (u : high x) (v : high y) (e : φ ∘ u.val = v.val) :
    M.map φ h ((fret x).play u) = (fret y).play v

variable {P : ι → Prop} [DecidablePred P] {M : QC Y}

structure Keys (p : ℕ) (c : G.Coin {i // P i}) (K : Keyboard ι M)
    (q : G.Map (GD.discrete Y) f) where
  tone {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) : Matrix ι ι A
  mark {A : CommAlgCat.{0} k} [PerfectRing A p] (x : X A) :
    Etch P (tone x) (K.high (f.app x)) (K.low (f.app x))
  nat {A B : CommAlgCat.{0} k} [PerfectRing A p] [PerfectRing B p] (φ : A ⟶ B)
    (x : X A) : φ.hom.toRingHom.mapMatrix (tone x) = tone (X.map φ x)
  act {A : CommAlgCat.{0} k} [PerfectRing A p] {x y : X A} {a}
    (h : G.Edge a x y) :
    ∃ g, tone y * g = tone x ∧ c.mat a = g.submatrix Subtype.val Subtype.val

variable {c : G.Coin {i // P i}} {K : Keyboard ι M} {q : G.Map (GD.discrete Y) f}

def Keys.chord (l : Keys p c K q) : Chord p c M q where
  pluck x := (l.mark x).pluck (K.fret _)
  nat φ _ _ h _ := Etch.natural _ _ _ _ φ.hom.toRingHom (by rw [l.nat,h]) _
    (K.natural _ _) _
  act h v := by
    obtain ⟨g,hg,e⟩ := l.act h
    rw [e]
    exact Etch.act _ _ _ _ g hg _ (K.natural (𝟙 _) ((Y.map_id _).trans (still (h.push q)))) v
  surj _ := Etch.pluck_surjective _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
