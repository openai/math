module

public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Shelving
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Budget
public import OAI.NumberTheory.Langlands.LatticeModifications.Palet.Cuts
import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Crate.Blend
import OAI.NumberTheory.Langlands.StringDiagramTactic
import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Stock

/-!
# Carry through a right battery

Diving through a trim in the payer gives an upper bound on the
earnings: the rectangle cost with that trim.
Consequently a blend carries through any trim that pays.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian

open Filter Mirror Epic
open scoped Ac

/-- Battery on payer. -/
def powerR {N : Ac} [Tensor N] {X Y Z : N} (f : Mor (X ⊗ₒ Y) Z) (F : N) :
    Mor (X ⊗ₒ (Y ⊗ₒ F)) (Z ⊗ₒ F) :=
  (tAssoc ..).inv ≫ₐ f ▷ₐ F

section year
variable {g : Gear} {X Y Z F : g.N}

def costR (A : g.c.Cut X) (T : g.c.Cut (Y ⊗ₒ F)) (f : Mor (X ⊗ₒ Y) Z) (B : g.c.Cut Z) :=
  g.c.cost (g.g.rect A T) (powerR f F) (g.c.wr B F)

lemma dives_cost {x : Spigot Y} {T : g.c.Cut (Y ⊗ₒ F)}
    (dives : g.c.Dives F T x) (A : g.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : g.c.Cut Z) :
    g.c.fee x A f B ≤ costR A T f B := by
  obtain ⟨D, hD, e, h⟩ := dives.witness
  let y := x.val ≫ₐ Y ◁ₐ e.hom ≫ₐ (tAssoc ..).inv
  have hy : g.c.Leads ⊤ y (g.c.wr T D) := h
  let p := X ◁ₐ y ≫ₐ (tAssoc ..).inv
  have hp : g.c.Leads (g.c.wr A _) p (g.c.wr (g.g.rect A T) D) :=
    (Gadget.leads_rect (g.c.moves_aid A).leads hy).seq (g.g.assoc_wr A T D).inv.leads
  have move := (g.c.wl_wr B e.hom_isIso).seq (g.c.assoc_wr_wr B F D).inv
  calc g.c.fee x A f B
    _ = g.c.cost (g.c.wr A _) (p ≫ₐ powerR f F ▷ₐ D) (g.c.wr (g.c.wr B F) D) := by
        unfold Palet.fee
        apply (g.c.moves_aid _).cost move
        unfold Palet.plug p y powerR
        strings
    _ ≤ costR A T f B := by
        unfold costR
        rw [g.c.cost_seq, ← mul_one (g.c.cost (g.g.rect A T) ..), ← hD, ← g.c.cost_wr]
        exact g.c.cost_mono _ hp le_rfl


lemma fee_loss_right {x : Spigot Y} (rank : g.c.rank x.carrier = 1)
    (f : Mor (X ⊗ₒ Y) Z) (A : g.c.Cut X) (B C : g.c.Cut Z) :
    g.c.fee x A f B ≤ g.c.fee x A f C + gap C B := by
  rw [Palet.fee, Palet.fee, g.c.cost_gap, g.c.cost_gap]
  refine (gap_triangle _ (g.c.wr C _) _).trans ?_
  rw [g.c.gap_wr, rank, mul_one]

lemma fee_nonneg (x : Spigot Y) (A : g.c.Cut X) (f : Mor (X ⊗ₒ Y) Z) (B : g.c.Cut Z) :
    0 ≤ g.c.fee x A f B :=
  g.c.cost_nonneg ..

end year

variable {I : Type} {U : UFrame I} {g : I → Gear} {X Y Z F : Wire g}

namespace Register

variable {S : Type*} {T : Type*} {V : Type*}
  {p : Register U g S X} {q : Register U g T Y} {r : Register U g V Z}
  {f : Pair X Y Z}

lemma BlendAt.right {proto R} (h : p.BlendAt q r f proto R) (D : Wire g) :
    p.BlendAt (q.wr D) (r.wr D) (fun i => powerR (f i) (D i))
      (fun i => powerR (proto i) (D i)) R where
  blend := h.blend.right D
  square := by
    filter_upwards [h.square] with i sq
    change (_ ≫ₐ proto i ▷ₐ D i) ≫ₐ r.send i ▷ₐ D i =
      p.send i ⊗ₐ (q.send i ▷ₐ D i) ≫ₐ powerR (f i) _
    rw [Mor.seq_assoc, ← wr_seq, sq]
    unfold powerR
    strings


lemma BlendAt.tiny {proto R} (h : p.BlendAt q r f proto R)
    {x y z} (hp : p.Fiscal x) (hq : q.Fiscal y) (hr : r.Fiscal z)
    {a : S → ℝ} {b : T → ℝ} {c : V → ℝ} {A : Plate g X}
    {P : Plate g (pair Y F)} {C : Plate g Z}
    (ea : 0 ≤ a) (eb : 0 ≤ b) (room : r.crate.Room c)
    (tick : ∀ i j k, R i j k → c k ≤ a i + b j)
    (hf : Light U F)
    (paid : p.Pays a A) (paid' : (q.wr F).Pays b P) (full : r.Full c C) :
    r.money.pays (fun i => costR (A i) (P i) (f i) (C i)) 0 := by
  have fw := hr.wr hf
  have t := (h.right F).pays hp (hq.wr hf) fw ea eb room tick paid paid'
  simp only [costR, Palet.cost_gap]
  exact fw.spans (full.wr hf hr.special.healthy room) t


end Register

namespace Register

variable {σ : Type} {O : Pillar.Orchard σ} {L : Shelves g}
    {p : Register U g O.S X} {q : Register U g O.S Y} {r : Register U g O.S Z}

lemma Deal.carry {x y d f} (deal : p.Deal O q r L d x y f)
    {a b w E H}
    (ha : p.crate.Room a) (hb : q.crate.Room b) (hr : r.crate.Room (a+b))
    (auth : q.Authorized O L y b w)
    (he : p.Full a E) (hh : r.Full (a+b) H) :
    p.money.pays (Earn f w E H) 0 := by
  obtain ⟨F, T, lease, cl⟩ := auth
  obtain ⟨_, blend⟩ := deal.blend
  have h := blend.tiny deal.ctx.fiscal deal.slow.fiscal deal.prod.fiscal
    ha.1 hb.1 hr (by rintro _ _ _ ⟨rfl,rfl⟩; exact le_rfl)
    (Lease.light lease) he.pay cl.pay hh
  refine Budget.tinyLe (deal.par.pays h) ?_
  filter_upwards [lease] with i tenant
  exact ⟨fee_nonneg .., dives_cost tenant.dives ..⟩

end Register

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian
