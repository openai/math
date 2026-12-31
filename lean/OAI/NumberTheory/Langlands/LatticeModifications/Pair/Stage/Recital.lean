module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Matinee
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Arch

/-!
# Extending matinee comparisons through the stage

The naked matinee at the seed object, and the observation square there,
suffice. We extend uniquely over the pocket. Its observation formula
on arbitrary wires follows automatically, avoiding the need to check a
specific whiskering coherence on light through entry.

Applied to the comparison between two ordinary stages across tiles;
with some variations also into landing venues.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage

open scoped Ac
open Pocket

variable {S E : Ac.{0}} [Tensor S] {F : AF S E} {A : Active F}
  {T : Store.{0}} {d : Stored T A} {r : T.Region}
  {C D : TriCat.{0}} {I J : Type*}

/-- Static scalar correspondence. Through intermediate worlds we
just compose matinees sending indicated scalars. -/
def Plays (x : Stage d r C I) (y : Stage d r D J)
    (m : Matinee x.seed y.seed) : Prop :=
  ∀ p : Mor (Pocket.unit d r) (Pocket.unit d r),
    m.Sends (x.cast.map p) (y.cast.map p)

variable {x : Stage d r C I} {y : Stage d r D J}

/-- Extended seed square. -/
structure Encore (x : Stage d r C I) (y : Stage d r D J) (m : Matinee x.seed y.seed) where
  all : AI (x.cast.seq m.play) y.cast
  seat : all.app (Pocket.unit d r) = m.atSeat

variable {m : Matinee x.seed y.seed}

theorem Plays.encore (h : Plays x y m)
    (br : T.Bank r) (g : Generates (F (tUnit S))) : Nonempty (Encore x y m) := by
  obtain ⟨t, ht⟩ := (Pocket.generates d r br g).extendIso
    (F := x.cast.seq m.play) (G := y.cast) m.atSeat h
  exact ⟨⟨t, ht⟩⟩

/-- Displays a pair of atoms, with specified wire transition. -/
def Illuminates (x : Stage d r C I) (y : Stage d r D J) (m : Matinee x.seed y.seed)
    (i : I) (j : J) (δ : IsoA (F (x.wire i)) (F (y.wire j))) : Prop :=
  m.Displays (x.view i) (y.view j)
    ((x.first i).symm.trans (δ.trans (y.first j)))

variable {i : I} {j : J} {δ : IsoA (F (x.wire i)) (F (y.wire j))}

theorem Encore.illuminates (t : Encore x y m) (h : Illuminates x y m i j δ)
    (br : T.Bank r) (g : Generates (F (tUnit S))) :
    ∃ q : AI (x.view i) (m.play.seq (y.view j)), ∀ a : S,
      (x.run i a).hom ≫ₐ (q.app _).hom ≫ₐ
          (y.view j).map (t.all.app (passive d r a)).hom =
        A.wr δ.hom a ≫ₐ (y.run j a).hom := by
  obtain ⟨q, hq⟩ := h
  refine ⟨q, x.wire_formula y ((q.pre x.cast).trans (t.all.post (y.view j))).hom δ.hom ?_ br g⟩
  change (x.first i).hom ≫ₐ (q.app x.seed).hom ≫ₐ
    (y.view j).map (t.all.app _).hom = _
  erw [t.seat, hq]
  simp

section Arch

variable [Abel S] [Measured S] [Abel E] [Measured E]

def Encore.arch (t : Encore x y m) (p : Peels d r) :
    Arch (x.hall p).toHouse (y.hall p).toHouse where
  send := m.play
  seed := t.all.pre (passive d r)
  coeff := AF.id E

/-- Arch chart exactly the indicated active change. -/
theorem Encore.chart (t : Encore x y m) (p : Peels d r)
    (h : Illuminates x y m i j δ)
    (br : T.Bank r) (g : Generates (F (tUnit S))) :
    ∃ q : (t.arch p).Square ((x.hall p).atom i) ((y.hall p).atom j),
      ∀ a : S, ((t.arch p).chart q a).hom = A.wr δ.hom a := by
  obtain ⟨q,hq⟩ := t.illuminates h br g
  refine ⟨q, fun a => ?_⟩
  change ((x.run i a).hom ≫ₐ (q.app _).hom ≫ₐ
    (y.view j).map (t.all.app (passive d r a)).hom) ≫ₐ (y.run j a).inv = _
  rw [hq, Mor.seq_assoc, IsoA.hom_inv]
  exact Mor.seq_aid _

end Arch

section amp

variable [Abel S] [Abel E] {X Y B N : S}

/-- Amplify by a battery, a passive image. -/
lemma drop_pull (e : Cap d r B) (ex : F.Exact) (U : Sb (X ⊗ₒ N)) :
    F.sub (amp B U) = (A.wl X (dropOne e N).hom).pull (F.sub U) := by
  have m :
      (A.wl X (dropOne e N).hom).push (F.sub (amp B U)) = F.sub U := by
    rw [amp, ex.sub_push, ← Mor.seq_push, drop_cross, ← ex.rightExact.seq_sub]
    exact (dropAll e).push_sub _
  rw [← m]
  exact ((A.wlIso X (dropOne e N)).hom_monic.pull_push _).symm

/-- Any active transition preserving a passive cut also preserves it
after inserting a rank-one battery, provided this battery is isomorphic
to the unit actively. Thus the raw comparison is needed only on naked
kernels. -/
lemma keep_amp (d : Stored T A) (r : T.Region) (br : T.Bank r) (ex : F.Exact)
    (c : IsoA (F B) (F (tUnit S)))
    {w : Mor (F X) (F Y)} {U : Sb (X ⊗ₒ N)} {V : Sb (Y ⊗ₒ N)}
    (h : F.sub U = (A.wr w N).pull (F.sub V)) :
    F.sub (amp B U) = (A.wr w (B ⊗ₒ N)).pull (F.sub (amp B V)) := by
  obtain ⟨s,hs,k⟩ := d.exists_tiny w
  obtain ⟨c',hc⟩ := d.exists_iso (br.sdiff hs) c
  let e := package c' hc
  have m : A.Commute w (dropOne e N).hom :=
    k.commute (t := r \ s) (peel e N).hom.2 (by rw [sdiff_eq]; exact disjoint_compl_right.mono_right inf_le_right)
  rw [drop_pull e ex, drop_pull e ex, h, ← Mor.seq_pull, ← Mor.seq_pull, m.eq]

end amp

variable [Abel S] [Measured S] [Abel E] [Measured E]

theorem Encore.holds (t : Encore x y m) {p : Peels d r} {M : Type} {z : Hall S}
    {u : Deal (x.hall p) z M} {v : Deal (y.hall p) z M}
    (h : Illuminates x y m i j δ)
    (br : T.Bank r) (g : Generates (F (tUnit S))) (ex : F.Exact)
    (keep : ∀ k ω, F.sub (u.ker i k ω) =
      (A.wr δ.hom (z.wire k)).pull (F.sub (v.ker j k ω))) :
    (t.arch p).Holds u v j := by
  obtain ⟨q, hq⟩ := t.chart p h br g
  refine ⟨i,q,fun k ω B hB => ?_⟩
  rw [Arch.Match, hq]
  change (AF.id E).sub (F.sub _) = _
  rw [AF.id_sub]
  exact keep_amp d r br ex (fruit (p B hB).some) (keep k ω)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Stage
