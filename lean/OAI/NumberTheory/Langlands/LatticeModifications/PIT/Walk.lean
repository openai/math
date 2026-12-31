module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Near
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WidthOps
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Principal

/-!
# Word moves without or with plainness

Widths of moves always approach. Width of the milestone word to which
they are being added can vary with padding.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type}

variable (s : Station I)

/-- Trim closed under union. -/
def JoinTrim :=
  ∀ A B, s.trim A → s.trim B → s.trim (fun i => A i ∪ B i)

/-- Word before adding moves; a mark without whiteness. -/
structure Mile (x : Qty) (A : I → Tokens) (m : I → Marker) : Prop where
  width : Near s (fun i => (A i).width) x
  allowed : Allowed s.U s.K s.F A
  marked : ∀ᶠ i in s.U.f, (s.K i).Marked (A i) (m i) ∧ (m i).slots = s.F.slots
  gate : ∀ᶠ i in s.U.f, s.Gate (m i)
  trim : s.trim A

/-- Move. -/
structure Stride (x : Qty) (Y : I → Tokens) : Prop where
  width : HasWidth s.U s.F Y x
  allowed : Allowed s.U s.K s.F Y
  trim : s.trim Y

/-- Plain move. -/
structure Walk (x : Qty) (Y : I → Tokens) : Prop extends Stride s x Y where
  plain : ∀ᶠ i in s.U.f, (Y i).Plain

variable {s} {x y : Qty} {A B Y : I → Tokens} {m : I → Marker}

lemma Mark.mile (h : Mark s x A m) : Mile s x A m := {h with}

lemma Mile.mark (h : Mile s x A m) (p : s.F.White x) :
    Mark s x A m := {h with white := p}

lemma Stride.union (h : Stride s x A) (b : Stride s y B)
    (j : JoinTrim s) (d : ∀ᶠ i in s.U.f, Disjoint (A i) (B i)) :
    Stride s (x+y) (fun i => A i ∪ B i) :=
  ⟨h.width.union b.width d, h.allowed.union b.allowed, j _ _ h.trim b.trim⟩

lemma Walk.union (h : Walk s x A) (b : Walk s y B)
    (j : JoinTrim s) (d : ∀ᶠ i in s.U.f, Disjoint (A i) (B i)) :
    Walk s (x+y) (fun i => A i ∪ B i) :=
  ⟨h.toStride.union b.toStride j d, by
    filter_upwards [h.plain,b.plain] with i u v
    exact u.union v⟩

lemma Mile.merge (h : Mile s x A m) (j : JoinTrim s) (b : Stride s y Y)
    (p : Fits s A m Y) :
    Mile s (x+y) (fun i => A i ∪ Y i) m where
  width := h.width.joined b.width p.disj
  allowed := h.allowed.union b.allowed
  marked := by
    filter_upwards [h.marked,p.before] with i u v
    exact ⟨u.1.union v,u.2⟩
  gate := h.gate
  trim := j _ _ h.trim b.trim

lemma Walk.nonneg (h : Walk s x A) : 0 ≤ x :=
  ge_of_tendsto h.width.tendsto (h.plain.mono fun _ z => z.nonneg)

lemma Walk.white (b : Walk s y Y) (h : s.F.White x) : s.F.White (x+y) where
  supports := h.supports.add b.width.supports
  nonneg := add_nonneg h.nonneg b.nonneg
  positive i hi :=
    let ⟨k,hk⟩ := h.positive i hi
    ⟨k,add_pos_of_pos_of_nonneg hk (b.nonneg _)⟩

lemma Mark.walk (h : Mark s x A m) (j : JoinTrim s) (b : Walk s y Y)
    (p : Fits s A m Y) :
    Mark s (x+y) (fun i => A i ∪ Y i) m :=
  (h.mile.merge j b.toStride p).mark (b.white h.white)

lemma OrdMark.merge (h : OrdMark s x A m) (j : JoinTrim s) (b : Walk s y Y)
    (p : Fits s A m Y) :
    OrdMark s (x+y) (fun i => A i ∪ Y i) m :=
  ⟨h.toMark.walk j b p, by
    filter_upwards [h.plain,b.plain] with i u v
    exact u.union v⟩

lemma Steps.walk (h : Steps s x A) (hs : s.F.supports x) :
    Walk s x A where
  width := (Approaches.const hs).congr (h.width.mono fun _ e => e.symm)
  allowed := h.allowed
  trim := h.trim
  plain := h.terms.mono fun _ e => e.1

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
