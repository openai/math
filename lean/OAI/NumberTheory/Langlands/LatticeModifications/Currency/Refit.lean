module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Readout

/-!
# Refit a station by changing only the insertion on the base
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open Pair
open scoped Ac
set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

namespace Refit

variable {R : Ac.{0}} [Tensor R] [Abel R] [Measured R]
    {b c : Base R} {s t : Format} {x : Station b s} {y : Station c t}
    {M : Type} [GeneralizedBooleanAlgebra M] {Ω : M}
    {k : Imprint x.wire y.wire M}
    {bank : Bank R} {K L : ℝ}

abbrev Pin (b : Base R) :=
  ∀ B a : R, len R B = 1 → IsoA (b.w (B ⊗ₒ a)) (b.w a)

abbrev Cmp (x : Station b s) :=
  ∀ i, AI ((tLeft (x.wire i)).seq x.real) (b.w.seq (x.screen.view i))

abbrev base (i : Pin b) : Base R := { b with insert := i }
abbrev set (x : Station b s) (i : Pin b) (f : Cmp x) : Station (base i) s :=
  { x with compare := f }

abbrev fit (x : Station b s) (i : Pin b) := set x i x.compare

variable (i : Pin b) (j : Pin c)

abbrev run (p : Run x) : Run (fit x i) := { p with }

variable {a : b.cat → ℝ}

lemma sound {p : Run x} (h : p.Sound a) : (run i p).Sound a := { h with }

lemma powered (h : Powered bank x a) : Powered bank (fit x i) a := by
  intro q hq
  obtain ⟨p,hp,u⟩ := h q hq
  exact ⟨run i p, sound i hp, u⟩

lemma quotes (h : Quotes bank x a K) : Quotes bank (fit x i) a K := by
  obtain ⟨n,_,_,w,z,u⟩ := h
  exact ⟨n, _, _, powered i w, powered i z, u⟩

abbrev pad (p : Pad x y) : Pad (fit x i) (fit y j) := { p with }

lemma positive {p : Pad x y} (h : p.Positive K) : (pad i j p).Positive K := by
  intro n
  obtain ⟨u,d⟩ := h n
  exact ⟨{ u with }, ⟨d.epi,d.mask⟩, d.pos⟩

lemma ok {p : Pad x y} (h : p.Ok bank K) : (pad i j p).Ok bank K :=
  ⟨⟨h.nonneg, positive i j h.left, positive j i h.right⟩, h.credit, h.swap_credit⟩

abbrev voice (p : Voice x) : Voice (fit x i) :=
  ⟨_, _, sound i p.sound⟩
abbrev play {i : Pin b} (p : Chord (fit x i)) : Chord x :=
  ⟨voice (x := fit x i) b.insert p.plus, voice (x := fit x i) b.insert p.minus⟩

lemma read {d : c.cat → ℝ} (h : Reading x y k bank Ω a d K) :
    Reading (fit x i) (fit y j) k bank Ω a d K :=
  { h with
    ok p := ok i j (h.ok p)
    valid {_ p q _ _} hf hp hq :=
      h.valid (p := play p) (q := play q) hf { hp with } { hq with } }

lemma color {χ : b.cat → ℂ} {ψ : c.cat → ℂ} {z : ℂ}
    (h : ColorReading x y k bank Ω χ ψ z) :
    ColorReading (fit x i) (fit y j) k bank Ω χ ψ z := by
  obtain ⟨_,_,_,_,a,b,c,d,e⟩ := h
  exact ⟨_,_,_,_,read i j a, read i j b, read i j c, read i j d, e⟩

variable (x y) {f : Cmp x} {g : Cmp y}

lemma quotes_iff (hf : f = x.compare) :
    Quotes bank (set x i f) a K ↔ Quotes bank x a K := by
  subst f
  exact ⟨quotes (x := fit x i) b.insert, quotes i⟩

lemma quoted_iff (hf : f = x.compare) :
    Quoted (set x i f) bank a ↔ Quoted x bank a :=
  exists_congr fun _ => quotes_iff x i hf

lemma cquoted_iff (hf : f = x.compare) {χ : b.cat → ℂ} :
    CQuoted (set x i f) bank χ ↔ CQuoted x bank χ :=
  and_congr (quoted_iff x i hf) (quoted_iff x i hf)

variable (k)

lemma read_iff (hf : f = x.compare) (hg : g = y.compare) {d : c.cat → ℝ} :
    Reading (set x i f) (set y j g) k bank Ω a d K ↔ Reading x y k bank Ω a d K := by
  subst f g
  exact ⟨read (x := fit x i) (y := fit y j) b.insert c.insert, read i j⟩

lemma color_iff (hf : f = x.compare) (hg : g = y.compare)
    {χ : b.cat → ℂ} {ψ : c.cat → ℂ} {z : ℂ} :
    ColorReading (set x i f) (set y j g) k bank Ω χ ψ z ↔ ColorReading x y k bank Ω χ ψ z := by
  subst f g
  exact ⟨color (x := fit x i) (y := fit y j) b.insert c.insert, color i j⟩

end Refit

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
