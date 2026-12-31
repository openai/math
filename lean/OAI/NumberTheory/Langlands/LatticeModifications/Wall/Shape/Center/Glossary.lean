module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Leaf

/-!
# Both glossary readings (RHS of Fret; creator)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center

open AG AG.Space _root_.CategoryTheory MvPolynomial Rialto

variable {R : Roster} {S : Shape R}
  [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [Good (pt R.k)]
  [TileOrientation R.p R.k R.n R.E]
  [ChainOrientation R.p R.k R.n R.E]
  [MarkActionLaws R.p R.k R.n R.E]
  [JetOrientation R.p R.k R.n R.E] [MarkerOrientation R.p R.k R.n R.E]
  [MarkProper R.p R.k R.n R.E]

open Slice

structure Glossary (c : S.Center) : Prop where
  reader : c.Reader
  silk : ∃ t, c.a.Silk R.p R.k t
  writer {z : c.Quill} {q : c.Ink} {t} :
    c.Spec z q → c.a.Silk R.p R.k t → ∃ w : c.Writer z q, w.carpetMap = t
  plain : c.Unmarked
  stem {a t l : ℕ} (r : MarkRange c.profile.word a t l) (ζ : Postmark R.p R.k R.n R.σ a) :
    Stem c.a r ζ
  postmarks : PostmarkAPI R.p R.k R.n R.E
  flag : BProper c.carpet.toPt
  quill (z : c.Quill) : BProper (c.trim z).C.toPt
  chern : ChernAPI R.k
  flat : FlatBasic R.k

namespace Glossary

variable {c : S.Center} (gl : c.Glossary)
  {a t l : ℕ} {x : S.Scroll c.i a} {n : ℤ}
  {ζ : Postmark R.p R.k R.n R.σ a}
  {r : MarkRange c.profile.word a t l}

include gl

lemma witnessed (hx : x.HasDegree n) : ∃ p, c.Witness ζ x p := by
  let d : ℤ := wordDim c.profile.word
  have gd : x.HasDegree ((n + d).toNat - d) := by
    by_cases h : 0 ≤ n + d
    · rwa [Int.toNat_of_nonneg h, add_sub_cancel_right]
    have xn : x.HasDegree (n + d - d) := by rwa [add_sub_cancel_right]
    rw [gl.reader.negative xn (lt_of_not_ge h)]
    exact (Op.graded ..).zero_mem
  exact (gl.reader.polynomial ζ gd).imp fun _ hp => hp.1

lemma bare_period [S.NoAux] (k : c.Chronicle) (e)
    (hx : x.HasDegree n) {s : c.Shoot (𝟙 _)} (u : s.Leaf r ζ) :
    ζ.weight (bounded.act (Corr.transpose (k.flare.made e)) x) =
      s.period u x 1 := by
  let := gl.flat
  obtain ⟨p,hp⟩ := gl.witnessed (ζ := ζ) hx
  rw [gl.reader.bareCoeff ζ k x p e hp,s.bare (gl.stem ..) u hp gl.flag]

lemma marker_period {z : c.Quill} {v : c.Pavilion} {q : c.Ink}
    (j : c.Jamboree z v q) (spec : c.Spec z q) {e} (he : e ≤ c.profile.dim)
    (hx : x.HasDegree n) {s : c.Shoot (c.pleat z)} (u : s.Leaf r ζ) :
    ζ.weight (bounded.act (Corr.transpose (j.flare.made (c.profile.dim - e))) x) =
      s.period u x (c.curl z e) := by
  let := gl.flat
  let := gl.chern
  obtain ⟨p,hp⟩ := gl.witnessed (ζ := ζ) hx
  rw [gl.reader.coeff ζ j x p e spec hp he,s.marker (gl.stem ..) u hp (gl.quill z)]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Glossary
