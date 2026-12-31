module

public import OAI.NumberTheory.Langlands.LatticeModifications.XPPostage
public import OAI.NumberTheory.Langlands.LatticeModifications.Twig
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Signed payments across a lens

Use a sparse "post" matrix `f` from the shadow packet to the actual
packet; this realizes the high cuts compatibly with claiming via
zero-mint ordinary receipts on the shadow side. We don't need receipts
or minted coins on signed words to match compatibly across the lens.
Rather:

1. On the shadow packet, `Strip.tint_shadow` already matches the cuts.
2. Post with an arbitrary good matrix `f`; transmit it across
   via the lens with denominator.
3. A dominance-by-length argument comparing also with the other
   station's independent post witness identifies target cuts.

Note that (3) works on claims of entire packets, *after* taking the
steps. This avoids budgeting errors across terms of varying scale in
an annual comparison on signed words.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT
open scoped Ac

private lemma remittance
    {C : Ac} [Abel C] [Measured C]
    {A B A' B' : C} {u : IsoA A A'} {v : IsoA B B'}
    {s : Sb A} {t : Sb B} {s' : Sb A'} {t' : Sb B'}
    {f : Mor A B} {k : Mor A' A'} {g g₀ : Mor A' B'}
    (hf : f.IsIso) (hf' : f.push s = t)
    (hg : g₀.IsIso) (hg' : g₀.push s' = t')
    (e : u.hom.push s = s')
    (d : k.IsIso ∧ k ≫ₐ u.inv ≫ₐ f ≫ₐ v.hom = g)
    (a : k.push s' ≤ s') (b : g.push s' ≤ t') :
    v.hom.push t = t' := by
  have kk : k.push s' = s' :=
    (len_faithful _).sb_eq a (Length.sb_push_monic _ d.1.monic _)
  rw [← d.2, Mor.seq_push, kk, Mor.seq_push, ← e, ← Mor.seq_push u.hom, u.hom_inv,
      Mor.aid_push, Mor.seq_push, hf'] at b
  refine (len_faithful _).sb_eq b ?_
  rw [Length.sb_push_monic _ v.hom_monic, ← hf', ← hg',
    Length.sb_push_monic _ hf.monic,Length.sb_push_monic _ hg.monic,← e,
    Length.sb_push_monic _ u.hom_monic]

section

variable {C D : Ac} [Abel C] [Abel D] {F : AF C D} {X Y : C}
    {f : Mor X Y} {S : Sb X} {T : Sb Y}

private lemma also_eq (h : F.Exact) (a : f.push S = T) :
    (F.map f).push (F.sub S) = F.sub T := by rw [← h.sub_push,a]

private lemma also_le (h : F.Exact) (a : f.push S ≤ T) :
    (F.map f).push (F.sub S) ≤ F.sub T := by
  rw [← h.sub_push]
  exact F.sub_mono a

end

namespace PIT.Viewer
variable [Serre.Available.{0}] {I : Type} {M : Machine I}
  (v : Viewer M) (s : Station I)

abbrev stockpile := Heart.plan s.U (fun i => (v.lamp i).H)

local notation "Ω" => v.stockpile s

abbrev vault (p : Batch M.N) (h : (Ω).ok (v.obj p)) := (Ω).obj (v.obj p) h

abbrev counts {p q} (hp hq) (f : MX M p q) :=
  (Ω).map (v.vault s _ hp) (v.vault s _ hq) (v.map f)

abbrev parcelCut (S : Plate v.lamp) {p} (hp) (r : Receipts M p) :=
  (Ω).sub (v.vault s _ hp) (S.claim r)

/-- High claims in a swarm at `z` accept all tape directions and
can be reached by a sparse matrix *posting* from shadow. -/
structure Posts (R : Region M) (z : Qty) (S : Plate v.lamp) : Prop where
  ok {p} : Swarm s z p → (Ω).ok (v.obj p)
  stock {p} : Swarm s z p → ∃ r : Receipts M p, r.Valid s.U
  sends {p q} (hp : Swarm s z p) (hq : Swarm s z q) (f : MX M p q)
      {r : Receipts M p} {r' : Receipts M q} :
    r.Valid s.U → r'.Valid s.U →
      (v.counts s (ok hp) (ok hq) f).push (v.parcelCut s S _ r) ≤ v.parcelCut s S _ r'
  shadow {p} (hp : Swarm s z p) {r : Receipts M p} : r.Valid s.U →
    ∃ f : MX M p.shadow p,
      (∀ᶠ i in s.U.f, (f.val i (v.mask i)).Routed) ∧ f.Uses s.U R ∧
      (v.counts s (ok hp.shadow) (ok hp) f).IsIso ∧
      (v.counts s (ok hp.shadow) (ok hp) f).push (v.parcelCut s S _ (.straight _ _)) =
        v.parcelCut s S _ r

end PIT.Viewer

namespace Emission.Projector

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p : Batch x.M.N} {q : Batch y.M.N}

lemma Strip.post (h : P.Plugged) (s : Strip u p q)
    {S : Plate x.v.lamp} {T : Plate y.v.lamp}
    {z z' : Qty} {R : Region x.M} {R' : Region y.M}
    (hs : x.v.Posts x.hedge.st R z S) (ht : y.v.Posts y.hedge.st R' z' T)
    (post : ∀ᶠ i in x.U.f, ∀ h, (P.scope.foot i h).lens.Issues (R i) R')
    (lines : P.Lines S T)
    (hp : Swarm x.hedge.st z p) (hq : Swarm y.hedge.st z' q)
    {r : Receipts x.M p} {r' : Receipts y.M q} (hr : r.Valid x.U) (hr' : r'.Valid y.U) :
    ((s.place h).iso (hs.ok hp)).hom.push
        (h.flash.left.sub (x.v.parcelCut x.hedge.st S (hs.ok hp) r)) =
      (Flash.right b y.H).sub (y.v.parcelCut y.hedge.st T (ht.ok hq) r') := by
  obtain ⟨f,route,uses,is,push⟩ := hs.shadow hp hr
  obtain ⟨g₀,-,-,is',push'⟩ := ht.shadow hq hr'
  obtain ⟨k,g,toll⟩ := s.shadow.tolls_routed s f post route uses
  have left := h.flash.left_scales.exact
  have right := (Flash.right_scales b y.H).exact
  exact remittance (h.flash.left.map_isIso is) (also_eq left push)
    ((Flash.right b y.H).map_isIso is') (also_eq right push')
    (((s.tint_shadow hp lines).tint h).push (hs.ok hp.shadow))
    ((toll.sail h).eq (hs.ok hp.shadow) (hs.ok hp))
    (also_le right (ht.sends hq.shadow hq.shadow k hq.straight_shadow hq.straight_shadow))
    (also_le right (ht.sends hq.shadow hq g hq.straight_shadow hr'))

end Emission.Projector

end OAI.NumberTheory.Langlands.LatticeModifications
