module

public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.PartyParty
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party.Spin
import OAI.NumberTheory.Langlands.LatticeModifications.Pair.BatchLifts

/-!
# Basic batching rules at each of the slots

`pack` is batch-sum. We work *inside the batched deal*, using
batch units (`one`) in place of unbatched observations. Both slots
can be split.
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party

open Pair Rink
open scoped Ac

variable {S : Ac.{0}} [Tensor S] [Abel S] [Measured S]
  {M ι : Type} {x : Hall S} {y : Hall S} (g : Game x y M ι)

variable {I J : Type} [Finite I] [Finite J]

abbrev ix (x : Hall S) := x.batch.ix
abbrev w {x : Hall S} (i : ix x) := x.batch.wire i
abbrev one {x : Hall S} (a : x.ix) : ix x := Batch.unit a
abbrev pack {x : Hall S} (a : I → x.ix) : ix x := Batch.sum a

abbrev pad {A : S} (X : S) (U : Sb A) := (tRight X).sub U

abbrev K (j : ix y) (i : ix x) := g.batch.d.ker j i

def rack (a : I → x.ix) : Rack (w (pack a)) (fun i => w (one (a i))) := Rack.std _

theorem fans_meet {C : Ac} [Abel C] {A : C} {X : I → C}
    (r : Rack A X) (V : ∀ i, Sb (X i)) :
    Fans r (meet fun i => (r.proj i).pull (V i)) V where
  proj i := le_meet.mp le_rfl i
  incl i := by
    rw [Mor.sends_iff_pull, pull_meet, le_meet]
    intro j
    rw [← Mor.seq_pull]
    by_cases h : i = j
    · subst j
      rw [r.diag, Mor.aid_pull]
    · rw [r.off h, Mor.zero_pull]
      exact le_top

section
variable (a : I → x.ix) (b : J → y.ix)

abbrev splitY (X : S) := (rack b).map (tRight X)
abbrev splitX (Y : S) := (rack a).map (tLeft Y)

theorem kerY (i : ix x) (m) :
    Fans (splitY b (w i)) (K g (pack b) i m)
      (fun j => K g (one (b j)) i m) :=
  fans_meet _ _

theorem kerX (j : ix y) (m) :
    Fans (splitX a (w j)) (K g j (pack a) m)
      (fun i => K g j (one (a i)) m) := by
  have c : g.batch.d = g.d.batchL.batchR := Deal.batch_comm g.d
  unfold K
  rw [c]
  exact fans_meet _ _

theorem padY {U} {V} (X : S) (h : Fans (rack b) U V) :
    Fans (splitY b X) (pad X U) (fun j => pad X (V j)) :=
  h.map _

theorem padX {Y : S} (U : Sb Y) :
    Fans (splitX a Y) (pad (w (pack a)) U)
      (fun i => pad (w (one (a i))) U) := by
  have sends {A B : S} (f : Mor A B) :
      (Y ◁ₐ f).Sends (pad A U) (pad B U) :=
    AT.sends_sub (F := tRight A) (G := tRight B)
      ⟨fun Z => Z ◁ₐ f, fun g => (wr_seq_wl g f).trans (wl_seq_wr g f).symm⟩ U
  exact ⟨fun i => sends ((rack a).proj i), fun i => sends ((rack a).incl i)⟩

theorem linesY {A B : S} (f : Mor A B) :
    Lines (splitY b A) (splitY b B) (w (pack b) ◁ₐ f)
      (fun j => w (one (b j)) ◁ₐ f) where
  proj j := (wl_seq_wr ((rack b).proj j) f).trans (wr_seq_wl ..).symm
  incl j := (wr_seq_wl ((rack b).incl j) f).trans (wl_seq_wr ..).symm

theorem linesX {A B : S} (f : Mor A B) :
    Lines (splitX a A) (splitX a B) (f ▷ₐ w (pack a))
      (fun i => f ▷ₐ w (one (a i))) where
  proj i := (wr_seq_wl f ((rack a).proj i)).trans (wl_seq_wr ..).symm
  incl i := (wl_seq_wr f ((rack a).incl i)).trans (wr_seq_wl ..).symm

end

variable (a : I → x.ix)

/-- A matrix of arrows in one slot. -/
abbrev spinMat (b : J → x.ix)
    (f : ∀ j i, Mor (x.wire (a i)) (x.wire (b j))) :
    Mor (w (pack a)) (w (pack b)) := bipro.matrix f

theorem entryX (b : J → x.ix)
    (f : ∀ j i, Mor (x.wire (a i)) (x.wire (b j))) (Z : S) (j i) :
    entry (splitX a Z) (splitX b Z) (Z ◁ₐ spinMat a b f) j i = Z ◁ₐ f j i :=
  (map_entry (rack a) (rack b) (spinMat a b f) (tLeft Z) j i).trans
    (congrArg (tLeft Z).map (bipro.entry_matrix f j i))

theorem entryY (b : J → x.ix)
    (f : ∀ j i, Mor (x.wire (a i)) (x.wire (b j))) (Z : S) (j i) :
    entry (splitY a Z) (splitY b Z) (spinMat a b f ▷ₐ Z) j i = f j i ▷ₐ Z :=
  (map_entry (rack a) (rack b) (spinMat a b f) (tRight Z) j i).trans
    (congrArg (tRight Z).map (bipro.entry_matrix f j i))

/-- A diagonal arrow in X. -/
abbrev rides (b : I → x.ix)
    (f : ∀ i, Mor (x.wire (a i)) (x.wire (b i))) :
    Mor (w (pack a)) (w (pack b)) := bipro.map f

theorem ridesX (b : I → x.ix)
    (f : ∀ i, Mor (x.wire (a i)) (x.wire (b i))) (Z : S) :
    Lines (splitX a Z) (splitX b Z) (Z ◁ₐ rides a b f) (fun i => Z ◁ₐ f i) :=
  (Rack.lines_std f).map (tLeft Z)

/-- One label of the complex-arrow condition `maps`. -/
def Hits {i k : ix x} (f : Mor (w i) (w k)) (j : ix y) (m : M) : Prop :=
  (w j ◁ₐ f).Sends (K g j i m) (K g j k m)

/-- One label of the pullback condition of `Pays`. -/
def Runs {i k : ix x} (f : Mor (w i) (w k)) (j : ix y) (m : M) : Prop :=
  (w j ◁ₐ f).pull (K g j k m) = K g j i m

theorem hitsX (b : J → x.ix)
    (f : ∀ j i, Mor (w (one (a i))) (w (one (b j)))) (s m)
    (h : ∀ j i, Hits g (f j i) s m) :
    Hits g (spinMat a b f) s m :=
  Fans.entry_sends _ _ _ (kerX g a s m) (kerX g b s m) (by
    intro j i
    rw [entryX]
    exact h j i)

theorem hitsY (b : J → y.ix) {i k : ix x} (f : Mor (w i) (w k)) (m)
    (h : ∀ j, Hits g f (one (b j)) m) :
    Hits g f (pack b) m :=
  (linesY b f).sends (kerY g b i m) (kerY g b k m) h

theorem runsX (b : I → x.ix)
    (f : ∀ i, Mor (w (one (a i))) (w (one (b i)))) (s m)
    (h : ∀ i, Runs g (f i) s m) :
    Runs g (rides a b f) s m := by
  apply Fans.unique ((ridesX a b f (w s)).pull (kerX g b s m))
  unfold Runs at h
  rw [funext h]
  exact kerX g a s m

theorem runsY (b : J → y.ix) {i k : ix x} (f : Mor (w i) (w k)) (m)
    (h : ∀ j, Runs g f (one (b j)) m) :
    Runs g f (pack b) m := by
  apply Fans.unique ((linesY b f).pull (kerY g b k m))
  unfold Runs at h
  rw [funext h]
  exact kerY g b i m

variable [GeneralizedBooleanAlgebra M]

def Calm (Ω : M) : Prop := ∀ j i, Settles Ω (K g j i)

def pay (Ω : M) (j : ix y) (U : Sb (w j)) (i : ix x) : ℝ :=
  maskCost Ω (K g j i) (pad (w i) U)

variable (Ω : M)

theorem payX (c : Calm g Ω) (j U) :
    pay g Ω j U (pack a) = ∑ᶠ i, pay g Ω j U (one (a i)) :=
  (padX a U).cost (kerX g a j) (fun _ => c _ _)

theorem payY (c : Calm g Ω) (b : J → y.ix) {U V} (v : Fans (rack b) U V) (i) :
    pay g Ω (pack b) U i = ∑ᶠ j, pay g Ω (one (b j)) (V j) i :=
  (padY b _ v).cost (kerY g b i) (fun _ => c _ _)

theorem collideX (c : Calm g Ω) (b : I → x.ix)
    (f : ∀ i, Mor (w (one (a i))) (w (one (b i)))) (j U) :
    collision g.batch Ω (rides a b f) j U =
      ∑ᶠ i, collision g.batch Ω (f i) j U := by
  let := Fintype.ofFinite I
  unfold collision cost
  rw [((ridesX a b f (w j)).range.sup (padX b U)).cost (kerX g b j) (fun _ => c _ _),
    (padX b U).cost (kerX g b j) (fun _ => c _ _)]
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_sub_distrib]

theorem collideY (c : Calm g Ω) (b : J → y.ix) {U V} (v : Fans (rack b) U V)
    {i k : ix x} (f : Mor (w i) (w k)) :
    collision g.batch Ω f (pack b) U =
      ∑ᶠ j, collision g.batch Ω f (one (b j)) (V j) := by
  let := Fintype.ofFinite J
  unfold collision cost
  rw [((linesY b f).range.sup (padY b _ v)).cost (kerY g b k) (fun _ => c _ _),
    (padY b _ v).cost (kerY g b k) (fun _ => c _ _)]
  simp only [finsum_eq_sum_of_fintype, Finset.mul_sum, Finset.sum_sub_distrib]

end OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Party
