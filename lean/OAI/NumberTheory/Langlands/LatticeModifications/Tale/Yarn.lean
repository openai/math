module
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Fresh
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Agree
public import OAI.NumberTheory.Langlands.LatticeModifications.Tale.Chord
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Viewers agree on actors at live vertices

Assume all active arrows are held at the top. Respecting unit
at a live vertex implies respecting all actors there.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Tale
open DG PIT _root_.CategoryTheory
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D D' ι : Type} [AddCommGroup D] [AddCommGroup D']
  {M : Machine I} {R : M.Revision}
  [Serre.Available.{0}] {A : Ac.{0}} [Tensor A] {U : UFrame I}
  {s : Bench.Setting U M.bench}
  {f : Folio M D ι} {f' : Folio (M.revise R) D' ι}
  {c : s.Tinsel A} {L : Lab ι} {m : Seal.Mode}
  {a : Pan f L m c} {b : Pan f' L m c}
  (j : (pin f U).hedge.Includes (pin f' U).hedge)
  (k : (relief (pin f U).eff).Map (relief (pin f' U).eff))

local notation "F" => pin f U
local notation "F'" => pin f' U
local notation "J" => j.graph.box k

variable
  (d : ((pin f U).venue L m).C ⟶ ((pin f' U).venue L m).C)
  (g : ((pin f U).gen L m).post d.h ≅ ((pin f' U).gen L m).pre (j.graph.box k))
  (v : a.e.action.Move b.e.action (acFunctor d.h))
  {p : (pin f U).Token} {q : (pin f' U).Token}
  (σ : AT ((acFunctor d.h).seq (b.prompt.Γ q)) (a.prompt.Γ p))

local notation "Γ" => b.prompt.Γ q
local notation "γ" => xport j k d g

variable (a)

abbrev chord (x) (hx : (F).roll.live x p) : Chord c.zip where
  x := a.prompt.Γ p ((F).X L m x)
  w := a.prompt.wire x p hx
  row := a.prompt.row x p hx
  play z := a.prompt.Γ p (a.e.action ((F).X L m x) z)
  iso z := ((a.cue.mod p).move _ z).symm

variable {a}

private lemma piece (h : a.Ready) (x hx) :
    Active.Piece (chord a x (p:=p) hx).row := by
  obtain ⟨s,hs⟩ := h.plays.liner.split x p hx
  exact ⟨(c.tie _).inv ≫ₐ s ≫ₐ (a.ready.snap x p hx).inv, by
    dsimp only [chord, Folio.Prompt.row]
    erw [Mor.seq_assoc,Mor.seq_assoc (a.l.row ..),raₐ% IsoA.hom_inv,
      raₐ% hs,IsoA.hom_inv]⟩

variable {j k d g v}

theorem Copy.agree (h : Copy a b j k d g v)
    (ha : a.Ready) (hb : b.Ready)
    (full : ∀ ⦃z w⦄ (u : Mor (c.F z) (c.F w)), c.vault.holds ⊤ u)
    (x) (hx : (F).roll.live x p) (hy : (F').roll.live ((J).obj x) q)
    (unit : Unital v ((F).X L m x)) (z) :
    Agree v (a.cue.mod p) (b.cue.mod q) σ ((F).X L m x) z := by
  obtain ⟨S,e,-⟩ := h
  let f := (Γ).map (γ x).inv ≫ₐ σ.app _
  let y z := (Γ).map (S.app x z).hom ≫ₐ σ.app _
  have test z : Agree v (a.cue.mod p) (b.cue.mod q) σ ((F).X L m x) z ↔
      (chord b _ hy).At (chord a _ hx) f y z :=
    agree_test _ _ _ _ _ _ (e x z)
  have good : c.Good := ha.plays.good
  apply (test z).mpr
  refine Chord.recognize _ _ c.vault good.active good.clear.deep full (bank ha)
    (piece hb ..) (piece ha ..) ((test _).mp (agree_unit _ _ _ _ unit)) ?_ z
  intro z t ht
  obtain ⟨l,hl⟩ := ha.plays.static x t ht
  obtain ⟨r,hr⟩ := hb.plays.static ((J).obj x) t
    (c.vault.mono (show (F).base ≤ (F').base from j.region) t ht)
  refine ⟨_,_,hr q hy,hl p hx,?_⟩
  have n := σ.natural l
  have e := S.link (x:=x) (l:=l) (r:=r) ⟨t,ht,hl,hr⟩
  unfold y
  erw [← raₐ% AF.map_seq,e,raₐ% AF.map_seq]
  symm
  erw [Mor.seq_assoc]
  exact congrArg _ n.symm

end OAI.NumberTheory.Langlands.LatticeModifications.Tale
