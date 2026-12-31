module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite.Spur
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard

/-!
# Redressing an edge

Transport of unit readings along batches of whiskered
rebracketings and other coherent prints. No need to
light intermediate positions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite

open scoped Ac

variable {I : Type} {M : Machine I}

section
variable {p q r s t u : Batch M.N}

structure Gird (G : Guard M) (U : UFrame I) (p q : Batch M.N) where
  hom : MX M p q
  inv : MX M q p
  a : G.OK U hom
  b : G.OK U inv
  hom_inv : (hom.seq inv).Same U (MX.id _ _)
  inv_hom : (inv.seq hom).Same U (MX.id _ _)

variable {G : Guard M} {U : UFrame I}

namespace Gird

def symm (i : Gird G U p q) : Gird G U q p :=
  ⟨i.inv, i.hom, i.b, i.a, i.inv_hom, i.hom_inv⟩

theorem undo (i : Gird G U p q) (f : MX M p r) :
    (i.hom.seq (i.inv.seq f)).Same U f := by
  simpa only [MX.id_seq, MX.assoc] using i.hom_inv.seq (.refl f)

theorem chain (i : Gird G U p q) (j : Gird G U q r) :
    ((i.hom.seq j.hom).seq (j.inv.seq i.inv)).Same U (MX.id _ _) := by
  rw [MX.assoc]
  exact ((MX.Same.refl _).seq (j.undo _)).trans i.hom_inv


def trans (k : G.Good U) (i : Gird G U p q) (j : Gird G U q r) : Gird G U p r :=
  ⟨i.hom.seq j.hom, j.inv.seq i.inv, i.a.seq k j.a, j.b.seq k i.b,
    chain i j, chain j.symm i.symm⟩

def wl (k : G.Good U) (i : Gird G U p q) (r : Batch M.N) : Gird G U (r.mul p) (r.mul q) :=
  ⟨i.hom.wl r, i.inv.wl r, i.a.wl k _, i.b.wl k _,
    by simpa only [MX.wl_seq, MX.wl_id] using i.hom_inv.wl r,
    by simpa only [MX.wl_seq, MX.wl_id] using i.inv_hom.wl r⟩

def rib (k : G.Good U) {d : Rib p q} (h : d.Guarded G U) : Gird G U p q :=
  ⟨d.hom, d.inv, h.hom k, h.inv k,
    by rw [Rib.hom_inv],
    by rw [Rib.inv_hom]⟩

end Gird

/-- Same up to guarded isos. -/
def Redress (G : Guard M) (U : UFrame I) (f : MX M p q) (g : MX M r s) :=
  ∃ (i : Gird G U p r) (j : Gird G U q s), (i.hom.seq g).Same U (f.seq j.hom)

namespace Redress
variable {f : MX M p q} {g : MX M r s} {h : MX M t u}

theorem solve {i : Gird G U p r} {j : Gird G U q s}
    (a : (i.hom.seq g).Same U (f.seq j.hom)) :
    ((i.hom.seq g).seq j.inv).Same U f := by
  apply (a.seq (.refl _)).trans
  simpa only [MX.seq_id, MX.assoc] using (MX.Same.refl f).seq j.hom_inv

theorem symm (a : Redress G U f g) : Redress G U g f := by
  obtain ⟨i, j, d⟩ := a
  refine ⟨i.symm, j.symm, ((MX.Same.refl _).seq (solve d).symm).trans ?_⟩
  rw [MX.assoc i.hom]
  exact i.symm.undo _

variable (k : G.Good U)
include k

theorem trans (a : Redress G U f g) (b : Redress G U g h) : Redress G U f h := by
  obtain ⟨i, j, c⟩ := a
  obtain ⟨l, m, d⟩ := b
  refine ⟨i.trans k l, j.trans k m, ?_⟩
  change ((i.hom.seq l.hom).seq h).Same U (f.seq (j.hom.seq m.hom))
  rw [MX.assoc]
  apply ((MX.Same.refl _).seq d).trans
  simpa only [MX.assoc] using c.seq (.refl m.hom)

theorem wl (a : Redress G U f g) (w) : Redress G U (f.wl w) (g.wl w) := by
  obtain ⟨i, j, d⟩ := a
  exact ⟨i.wl k w, j.wl k w, by simpa only [MX.wl_seq] using! d.wl w⟩

theorem assocRight (a b) (f : MX M p q) :
    Redress G U (f.wl (Batch.mul a b)) ((f.wl b).wl a) :=
  ⟨.rib k (Rib.guarded_assoc k ..), .rib k (Rib.guarded_assoc k ..),
    (Rib.assoc_right a b f) ▸ MX.Same.refl _⟩

theorem assocMid (a) (f : MX M p q) (b) :
    Redress G U ((f.wl a).wr b) ((f.wr b).wl a) :=
  ⟨.rib k (Rib.guarded_assoc k ..), .rib k (Rib.guarded_assoc k ..),
    (Rib.assoc_mid a f b) ▸ MX.Same.refl _⟩

theorem braid (f : MX M p q) (a) :
    Redress G U (f.wr a) (f.wl a) :=
  ⟨.rib k (Rib.guarded_braid k ..), .rib k (Rib.guarded_braid k ..),
    (Rib.braid_left f a) ▸ MX.Same.refl _⟩

end Redress

end

variable {D ι : Type}
variable {U : UFrame I}

/-- Weight equality required on the vertical isos. -/
def Tilt (U : UFrame I) (x y : Entry I D) :=
  x.yaw = y.yaw ∧ ∀ᶠ i in U.f, x.year i = y.year i

theorem Tilt.symm {x y : Entry I D} (k : Tilt U x y) : Tilt U y x :=
  ⟨k.1.symm, k.2.mono fun _ => Eq.symm⟩

theorem Tilt.of_eq {x y : Entry I D} (h : x = y) : Tilt U x y := by
  subst y; exact ⟨rfl, .of_forall fun _ => rfl⟩

variable [AddCommGroup D] {e : Edict M D ι} {r : Reader M D} {z : Record e r}
variable {x y x' y' : Sheet M.N D}

theorem Record.good (z : Record e r) : e.guard.Good e.st.U :=
  z.basic.guard.mono fun _ => And.left

namespace UnitEdge

theorem seq {f g} (a : UnitEdge z x y f) (b : UnitEdge z y x' g) :
    UnitEdge z x x' (f.seq g) :=
  have d := z.reads.seq a.source a.target b.target a.pass b.pass
  ⟨a.source, b.target, d.1, d.2.symm ▸ a.iso.seq b.iso⟩

theorem same {f g} (a : UnitEdge z x y f) (h : f.Same e.st.U g) :
    UnitEdge z x y g :=
  have d := z.reads.same a.source a.target a.pass h
  ⟨a.source, a.target, d.1, d.2 ▸ a.iso⟩

section
variable (z) (hx : Lit e.st e.head x) (hy : Lit e.st e.head y)
  (t : Tilt e.st.U x.tag y.tag) (i : Gird e.guard e.st.U x.box y.box)
include hx hy t

private theorem walks : z.page.pass false x y i.hom :=
  z.valid.growth x y _ hx hy (t.2.mono fun _ => Eq.le)
    (by rw [Heading.relax, t.1, sub_self]; exact z.basic.heading.zero) i.a

include z in
private theorem backtrack : r.map x y i.hom ≫ₐ r.map y x i.inv = aid _ := by
  obtain ⟨p, d⟩ := z.reads.seq hx hy hx (walks z hx hy t i) (walks z hy hx t.symm i.symm)
  exact d.symm.trans ((z.reads.same hx hx p i.hom_inv).2.trans (z.reads.id _ hx).2)

theorem gird : UnitEdge z x y i.hom :=
  ⟨hx, hy, walks z hx hy t i, _, backtrack z hx hy t i, backtrack z hy hx t.symm i.symm⟩
end

theorem ofRedress {f f'} (a : UnitEdge z x' y' f')
    (hx : Lit e.st e.head x) (hy : Lit e.st e.head y)
    (tx : Tilt e.st.U x.tag x'.tag) (ty : Tilt e.st.U y.tag y'.tag)
    (r : Redress e.guard e.st.U f f') :
    UnitEdge z x y f :=
  have ⟨i, j, d⟩ := r
  (((gird z hx a.source tx i).seq a).seq (gird z a.target hy ty.symm j.symm)).same
    (Redress.solve d)

end UnitEdge

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Dendrite
