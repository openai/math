module

public import OAI.NumberTheory.Langlands.LatticeModifications.VendorTicket
import OAI.NumberTheory.Langlands.LatticeModifications.Sail
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Fractions from coordinates
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open scoped Ac
open Supply PIT Emission Filter

namespace Lens

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {B : Bench} {H : Heart} {B' : I → Bench} {H' : I → Heart}
  {e : B.Eye H} {e' : ∀ i, (B' i).Eye (H' i)}
  {X Y : B.N} {X' Y' : ∀ i, (B' i).N} (L : Lens e U e')

lemma unpost {x : L.Cross X X'} {y : L.Cross Y Y'}
    {Z : B.N} {Z' : ∀ i, (B' i).N} {z : L.Cross Z Z'}
    {f : B.Arr X Y} {f' : ∀ i, (B' i).Arr (X' i) (Y' i)}
    {p : ∀ i, (B' i).Arr (X' i) (X' i)}
    {d : Mor Y Z} {d'} {u : Mor Z Y} {u'}
    (a : L.Pas y z d d') (b : L.Pas z y u u') (s : d ≫ₐ u = aid _)
    (t : ∀ᶠ i in U.f, d' i ≫ₐ u' i = aid _) :
    L.Sail x y f p f' ↔
      L.Sail x z (f ≫ₐ B.F.map d) p (fun i => f' i ≫ₐ (B' i).F.map (d' i)) := by
  refine ⟨fun h => h.seq a.rel, fun h => ?_⟩
  have k := h.seq b.rel
  rw [Mor.seq_assoc,← AF.map_seq,s,AF.map_aid,Mor.seq_aid] at k
  exact k.changeTarget (t.mono fun i hi => by
    rw [Mor.seq_assoc,← AF.map_seq,hi,AF.map_aid,Mor.seq_aid])

omit [Serre.Available.{0}] in
private lemma cancel {V : B.N} (e : IsoA (Y ⊗ₒ X) V)
    {W : B.N} {d : Mor W X} {u : Mor X W} (s : d ≫ₐ u = aid _) :
    (Y ◁ₐ d ≫ₐ e.hom) ≫ₐ e.inv ≫ₐ Y ◁ₐ u = aid _ := by
  rw [Mor.seq_assoc,raₐ% IsoA.hom_inv,← wl_seq,s]
  simp

end Lens

namespace Costume

variable {K : Ac.{0}} [Tensor K] {E : Costumer K} {S : Script} {I : Type} {T : Theme I}
  {x : Costume E S} {v : x.View}
  {y : Yearly E T} {w : ∀ i, (y i).View}
  (g : x.Tour v y w) {U : UFrame I}

variable {X Y Z : K}

lemma pair_fst (f : x.Msg X Y) (h : x.Msg X Z) :
    x.pair f h ≫ₐ x.B.F.map (x.wire.map bip.fst) = f := by
  simp [pair,Mor.add_seq,Mor.seq_assoc,← AF.map_seq]

lemma pair_snd (f : x.Msg X Y) (h : x.Msg X Z) :
    x.pair f h ≫ₐ x.B.F.map (x.wire.map bip.snd) = h := by
  simp [pair,Mor.add_seq,Mor.seq_assoc,← AF.map_seq]

namespace Tour

variable [Serre.Available.{0}] {a : S.Record} {b : T.Records}

/-- Ticket stub/pass to be turned into a ticket: only coordinate and splitting data. -/
structure Stub (F : Foot ((x.year v).rod a) U ((y.years w).rod b)) : Prop where
  admits : g.Admits U a b
  one : F.lens.r = 1
  closed : F.lens.Closed
  spine : Nonempty (g.Reading F)
  free (d) : (∀ᶠ i in U.f, (y i).B.S.Bank (d i)) → F.lens.Issues₂ ⊥ d
  issues₂ {r d} :
    g.wind.Guards U r d → (∀ᶠ i in U.f, (y i).B.S.Bank (d i)) → F.lens.Issues₂ r d
  tracks_iff (X p q) :
    g.wind.Tracks X p q ↔ (F.lens.clasp (F.src.cross X)).Tints p q
  bill {A : Tokens} : A ⊆ a.tray.kit.tokens → A.Plain →
    F.lens.Pas (F.src.cross (E.currency a.tray A)) (F.grade.v (deg A))
      (x.bill a A) (fun i => (y i).billAt (b i) a.tray A)
  deposit (u) : F.lens.Pas (F.grade.v u) (F.src.cross (E.collect a.tray u))
    (x.deposit a a.tray u) (fun i => (y i).deposit (b i) a.tray u)
  withdraw (u) : F.lens.Pas (F.src.cross (E.collect a.tray u)) (F.grade.v u)
    (x.withdraw a a.tray u) (fun i => (y i).withdraw (b i) a.tray u)
  retract (u) : x.deposit a a.tray u ≫ₐ x.withdraw a a.tray u = aid _
  retract' (u) : ∀ᶠ i in U.f,
    (y i).deposit (b i) a.tray u ≫ₐ (y i).withdraw (b i) a.tray u = aid _

namespace Stub

variable {g} {F : Foot ((x.year v).rod a) U ((y.years w).rod b)}
  (s : g.Stub F)
  {p : ∀ i, (y i).Msg X X}

include s

lemma together {f : x.Msg X Y} {f' : ∀ i, (y i).Msg X Y}
    {h : x.Msg X Z} {h' : ∀ i, (y i).Msg X Z}
    (k : F.lens.Sail (F.src.cross X) (F.src.cross Y) f p f')
    (l : F.lens.Sail (F.src.cross X) (F.src.cross Z) h p h') :
    g.Follows (x.pair f h) (fun i => (y i).pair (f' i) (h' i)) :=
  (s.tracks_iff ..).mpr (((k.seq (F.src.map bip.inl).rel).sum2
    (l.seq (F.src.map bip.inr).rel)).clasp.tints F.lens.scales.exact)

lemma iff_pair {f : x.Msg X Y} {f' : ∀ i, (y i).Msg X Y} :
    F.lens.Sail (F.src.cross X) (F.src.cross Y) f p f' ↔
      g.Follows (x.pair (aid _) f) (fun i => (y i).pair (p i) (f' i)) := by
  refine ⟨fun k => s.together k.selfDenom k, fun k => ?_⟩
  have t := (s.tracks_iff ..).mp k
  have l := (Lens.sail_of_range t (F.src.map bip.fst).rel (pair_fst _ _)).seq
    (F.src.map bip.snd).rel
  exact (congr (congrArg₂ (F.lens.Sail (F.src.cross X) (F.src.cross Y))
    (pair_snd (aid _) f) (funext fun i => pair_fst (p i) (f' i)))
    (funext fun i => pair_snd (p i) (f' i))).mp l

lemma iff_lift {c d} {f : x.entry a c d} {f' : ∀ i, (y i).entry (b i) c d}
    {q : ∀ i, (y i).Msg c.aux c.aux} :
    F.Sail c d f q f' ↔ F.lens.Sail (F.src.cross c.aux)
      (F.src.cross (d.aux ⊗ₒ E.collect a.tray (d.g - c.g)))
      (x.lift a a.tray c d f) q (fun i => (y i).lift (b i) a.tray c d (f' i)) :=
  let u := d.g - c.g
  let z := F.src.cross d.aux
  let m := F.src.mul d.aux (E.collect a.tray u)
  Lens.unpost _ (((s.deposit u).wl z).seq m) (m.inv.seq ((s.withdraw u).wl z))
    (Lens.cancel _ (s.retract u))
    ((s.retract' u).mono fun _ hi => Lens.cancel _ hi)

theorem ticket : g.Ticket F :=
  { s with
    sail_iff := fun _ _ _ _ _ => s.iff_lift.trans s.iff_pair
    rel_iff := fun _ _ _ _ => (Lens.sail_aid ..).symm.trans s.iff_pair
    peg_iff := fun _ _ _ _ => s.iff_pair
    pair := fun h k => s.together h (s.iff_lift.mp k) }

end Stub
end Tour
end Costume
end OAI.NumberTheory.Langlands.LatticeModifications
