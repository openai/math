module

public import OAI.NumberTheory.Langlands.LatticeModifications.Easel.Scheme.Setup.Plain

/-!
# Requests on a smaller tray
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Easel

open Supply


namespace Scheme

open Vacuum Dust Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A B C : Tokens} {m : Marker}

variable {N : Ac.{0}} [Tensor N] {r : RateCard} {c : Cost N} {w : Weave N Badge}
  {vol : (Col → ℝ) → ℝ} {j : Job}

/-- Kit shrinkage, preserving score comparisons used in tests. -/
structure Shrink (T' T : Tray) : Prop where
  tokens : T'.kit.tokens ⊆ T.kit.tokens
  lt {x y} : x ∈ T'.kit.tokens → y ∈ T'.kit.tokens →
    T'.kit.score x < T'.kit.score y → T.kit.score x < T.kit.score y

variable {T' : Tray}

lemma shrink {T'' : Tray} (k : T'.kit ≤ T''.kit) (e : T''.Sync T) : Shrink T' T :=
  ⟨e.sub k.1, fun a b h => (e.score (k.1 a) (k.1 b)).mp
    (by unfold Kit.score; rw [← k.2 _ a,← k.2 _ b]; exact h)⟩

namespace Shrink
variable (s : Shrink T' T) {F : Face} {R : ℝ}
include s

lemma before (a : A ⊆ T'.kit.tokens) (b : B ⊆ T'.kit.tokens) (k : T'.kit.Before A B) :
    T.kit.Before A B :=
  fun _ x _ y => s.lt (a x) (b y) (k _ x _ y)

lemma box (a : Box F T'.kit R A) : Box F T.kit R A :=
  {a with valid := a.valid.trans s.tokens}

lemma test (a : TestWord F T'.kit R A m) : TestWord F T.kit R A m :=
  ⟨s.box a.toBox, ⟨a.marked.subset,s.before (Subset.trans sdiff_subset a.valid)
    (a.marked.subset.trans a.valid) a.marked.before⟩,a.slots⟩

lemma fits (a : TestWord F T'.kit R A m) {b : Bank} (k : b.Fits T'.kit A m) :
    b.Fits T.kit A m :=
  ⟨k.1,k.2.1,s.before (k.2.1.trans a.valid) (a.marked.subset.trans a.valid) k.2.2⟩

lemma fixture {b} (f : Fixture T' F j b A C m) : Fixture T F j b A C m :=
  ⟨s.box f.first,s.test f.second,f.plain,f.disj,s.fits f.second f.fits,
    s.before f.first.valid (f.fits.2.1.trans f.second.valid) f.before,f.count⟩

end Shrink

lemma Session.reprint [RotorKit.{0,0}] (h : S.Session d T r c w vol j)
    (s : Shrink T' T) (q : S.Coat T'.kit.tokens) :
    Reprint T' S.face c (S.book d w) (S.scale d r) vol j where
  hw := h.installation.workshop
  valid := h.toSetup.valid.mono s.tokens
  rank a := h.rank (s.test a) (q.mono a.valid)
  push a t k b := h.push (s.test a) (s.test t) k b (q.mono t.valid)
  plain a b k e := h.toSetup.plain (s.test a) (s.box b) k
    (s.before b.valid (a.marked.subset.trans a.valid) e)
  trim_plain a b k e := h.toSetup.trim (s.test a) (s.test b) k
    (s.before b.valid (a.marked.subset.trans a.valid) e)
  print_plain f := h.toSetup.print_plain (s.fixture f)
  ratio a b k := h.ratio (s.test a) b (s.fits a k)

end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.Easel
