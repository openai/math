module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Picks
public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Drop
import OAI.NumberTheory.Langlands.AFBasic

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

open CategoryTheory.Langlands

open Pair
open scoped Ac

/-!
# Change of footprint across the landing

Rendering a cut commutes with end-stage arrows once these are carried
across the port. For synchronized ports, both spins and battery insertions
are carried identically; thus agreement of contacts downstairs follows
from the agreement upstairs.
-/

set_option backward.isDefEq.lazyProjDelta false

variable {S T : Ac.{0}} [Tensor S] [Abel S] [Measured S]
    [Tensor T] [Abel T] [Measured T] {p : Tax S T} {M : Type}
    {x : Hall T} {y : Hall T} {l : Lodge p x} {m : Lodge p y}

variable {z : Hall T} {n : Lodge p z} {h : Landing T}

/-!
Rendering a kernel at port `P` first realizes the cut in the observation
at `P.idx i`, then applies `showCut` below. To compare across restriction,
we allow any index equal to `P.idx i`; equality casts only concern the
observation at this second stage.
-/

section Glass

variable (P : Port x h) (i : h.shape.Label) {j : x.ix} (e : j = P.idx i)

private def glass : AI ((x.view j).seq (P.ext i)) (P.send.seq (h.screen.view i)) :=
  (AI.ofEq (congrArg (fun k => (x.view k).seq (P.ext i)) e)).trans (P.compare i)

private def pane (a : T) :
    IsoA (P.ext i (x.view j (x.w a))) (h.screen.view i (h.w a)) :=
  ((glass P i e).app (x.w a)).trans ((h.screen.view i).iso (P.seed.app a))

private def showCut {a} (U : Sb (x.view j (x.w a))) : Sb (h.screen.view i (h.w a)) :=
  (pane P i e a).hom.push ((P.ext i).sub U)

private lemma natural {a b} (f : Mor (x.w a) (x.w b)) :
    (pane P i e a).hom ≫ₐ (h.screen.view i).map (carry P f) =
      (P.ext i).map ((x.view j).map f) ≫ₐ (pane P i e b).hom := by
  have eq : (P.seed.app a).hom ≫ₐ carry P f = P.send.map f ≫ₐ (P.seed.app b).hom :=
    IsoA.hom_inv_seq ..
  change (_ ≫ₐ (h.screen.view i).map _) ≫ₐ _ = _ ≫ₐ _ ≫ₐ _
  rw [Mor.seq_assoc, ← AF.map_seq, eq, AF.map_seq, ← Mor.seq_assoc]
  erw [← (glass P i e).natural f, Mor.seq_assoc]
  rfl

private lemma show_push (g : P.Good) {a b} (f : Mor (x.w a) (x.w b))
    (U : Sb (x.view j (x.w a))) :
    ((h.screen.view i).map (carry P f)).push (showCut P i e U) =
      showCut P i e (((x.view j).map f).push U) := by
  rw [showCut, ← Mor.seq_push, natural, Mor.seq_push, showCut, (g.scale i).exact.sub_push]

private lemma show_kst (g : P.Good) {a} (U : Sb (x.wire (P.idx i) ⊗ₒ a)) :
    showCut P i rfl (kst (x.atom (P.idx i)) U) = P.render i U := by
  rw [showCut, kst, (g.scale i).exact.sub_push, ← Mor.seq_push]
  change (_ ≫ₐ (aid _ ≫ₐ _) ≫ₐ _).push _ = _
  rw [Mor.aid_seq]
  rfl

private def raw (D : Deal x y M) (k : y.ix) (ω : M) :=
  P.render i (D.ker (P.idx i) k ω)

private lemma show_raw (g : P.Good) (D : Deal x y M) (k : y.ix) (ω : M) :
    showCut P i e (kst (x.atom j) (D.ker j k ω)) = raw P i D k ω := by
  subst j
  exact show_kst P i g _

private lemma raw_eq (g : P.Good) (hx : x.Good) (D : Deal x y M)
    (k : y.ix) (ω : M) (B : T) (hb : len T B = 1) :
    ((h.screen.view i).map (carry P (x.insert B _ hb).hom)).push (P.link D i k ω B) =
      raw P i D k ω := by
  rw [Port.link, ← show_kst _ _ g, show_push _ _ _ g,
    kst_insert _ (hx.atom _), show_raw _ _ _ g]

private lemma carry_inj {a b} (f : IsoA (x.w a) (x.w b)) :
    Function.Injective ((h.screen.view i).map (carry P f.hom)).push :=
  let w := (P.seed.app a).symm.trans ((P.send.iso f).trans (P.seed.app b))
  ((h.screen.view i).iso w).hom_monic.push_injective

private lemma carry_w {a b c} (f : Mor a b) (g : Mor (x.w b) (x.w c)) :
    carry P (x.w.map f ≫ₐ g) = h.w.map f ≫ₐ carry P g := by
  apply (P.seed.app a).hom_isIso.cancel_left.mp
  rw [carry, carry, IsoA.hom_inv_seq, AF.map_seq, Mor.seq_assoc,
    ← Mor.seq_assoc (P.seed.app a).hom, ← P.seed.natural, Mor.seq_assoc, IsoA.hom_inv_seq]
  rfl

end Glass

variable {P : Port x h} {Q : Port z h}
  {D : Deal x y M} {d : Deal l.down m.down M} {rot : Spin x m}
  {D' : Deal z y M} {d' : Deal n.down m.down M} {rot' : Spin z m}

private lemma Picks.good (k : Picks l P) (g : P.Good) : k.port.Good := ⟨g.scale, g.shift⟩

private lemma raw_spin (hp : Pulse l m D d rot) (hx : l.up.Good) (g : P.Good)
    (k : Picks l P) (i j ω) :
    ((h.screen.view i).map (carry P (rot j).hom)).push (raw k.port i d j ω) =
      raw P i D (m.idx j) ω := by
  have e : raw k.port i d j ω =
      showCut P i (k.mapped i) (kst (l.down.atom (k.idx i)) (d.ker (k.idx i) j ω)) := by
    rw [showCut, kst, (g.scale i).exact.sub_push, ← Mor.seq_push]
    rfl
  rw [e, show_push _ _ _ g, hp.cut hx, show_raw _ _ _ g]

private lemma carry_insert (k : Picks l P) (B a hb) :
    carry k.port (l.down.insert B a hb).hom =
      h.w.map (p.mul B a).inv ≫ₐ carry P (x.insert _ _ ((p.scale.len_eq B).trans hb)).hom :=
  carry_w P _ _

variable [TensorExact S] [TensorExact T]

theorem Pulse.overlap (hp : Pulse l m D d rot) (hp' : Pulse n m D' d' rot')
    (hx : x.Good) (hx' : l.up.Good) (hz : z.Good) (hz' : n.up.Good)
    {b : Booth z} (over : Overlap D D' b P Q)
    (sync : Sync P Q m rot rot')
    (k : Picks l P) (k' : Picks n Q) (g : Booth n.down)
    (within : ∀ i, ∃ j, k'.idx i = g.idx j) :
    Overlap d d' g k.port k'.port := by
  have g₁ := k.good over.left
  have g₂ := k'.good over.right
  refine ⟨over.projects, g₁, g₂, within, ?_⟩
  intro i j ω B hb
  have hb' := (p.scale.len_eq B).trans hb

  -- Upstairs, drop the battery.
  have up : raw P i D (m.idx j) ω = raw Q i D' (m.idx j) ω := by
    rw [← raw_eq _ _ over.left hx _ _ _ _ hb',
        ← raw_eq _ _ over.right hz _ _ _ _ hb',
        sync.insert, over.eq _ _ _ _ hb']

  -- Ride the common spin.
  have down : raw k.port i d j ω = raw k'.port i d' j ω := by
    apply carry_inj P i (rot j)
    rw [raw_spin hp hx' over.left, sync.spin, raw_spin hp' hz' over.right]
    exact up

  -- And put the battery back.
  apply carry_inj k.port i (l.down.insert B (m.down.wire j) hb)
  rw [raw_eq _ _ g₁ (l.good hx'), carry_insert, sync.insert, ← carry_insert k' _ _ hb,
    raw_eq _ _ g₂ (n.good hz')]
  exact down

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
