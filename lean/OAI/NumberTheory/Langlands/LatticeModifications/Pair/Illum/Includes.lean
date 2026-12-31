module

public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Periscope
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum.Openings
public import OAI.NumberTheory.Langlands.AF.AbelCarries
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Reading an inclusion, with spectators and supports

If an observation of an arrow into the seed (e.g. a vanishing-record
arrow) reads as a passive inclusion, this identification can be used
with a spectator, and with exposure (inserting a battery).

In particular after exposure to make the width changes explicit
(as for checking contact kernels), we can still use that passive
subobject (tensored with the battery).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open scoped Ac
open ActionA

set_option autoImplicit false
set_option backward.isDefEq.lazyProjDelta false

variable {S E C : Ac.{0}} [Tensor S]
    {x : ActionA C S} {y : ActionA E S} {F : AF S E} {W : C}
    (t : Periscope F x y W)

private theorem square [Abel E] {P X W : E} (f : Mor P W) (g : Mor X W)
    (hf : f.Monic) (hg : g.Monic) (h : f.range = g.range) :
    ∃ i : IsoA P X, f = i.hom ≫ₐ g := by
  have corner {T : E} (k : Mor T W) (hk : k.Monic) (q : Sb W) (hq : k.range = q) :
      ∃ i : IsoA T q.obj, i.hom ≫ₐ q.incl = k := by
    subst q
    have e : k.factor.IsIso := by
      rw [Mor.isIso_iff, Mor.monic_iff_ker, Mor.ker_factor]
      exact ⟨hk.ker, Mor.factor_epic _⟩
    exact ⟨e.iso,k.factor_incl⟩
  generalize he : g.range = q at h
  obtain ⟨i,hi⟩ := corner f hf q h
  obtain ⟨j,hj⟩ := corner g hg q he
  exact ⟨i.trans j.symm, by rw [← hi, ← hj]; simp⟩

variable {X : C} {P : S}

/-- Identification at the arrow, for any such representative. -/
theorem read_inclusion [Abel S] [Abel E] (h : F.Exact)
    {d : Mor X W} {p : Mor P t.wire} (hp : p.Monic)
    (r : (t.view.map d).Monic ∧ t.read.inv.push (t.view.map d).range = F.sub p.range) :
    ∃ i, F.Carries i t.read p (t.view.map d) := by
  apply square _ _ ((h.map_monic hp).seq t.read.hom_monic) r.1
  rw [Mor.range_seq, ← h.sub_range, ← r.2, ← Mor.seq_push]
  simp

/-- Reading the source as well. -/
abbrev earlier (i : IsoA (F P) (t.view X)) : Periscope F x y X :=
  ⟨t.view,P,i,t.act⟩

variable (z : (regular S).ModData y F)
    {d : Mor X W} {i : IsoA (F P) (t.view X)} {p : Mor P t.wire}
    (h : F.Carries i t.read p (t.view.map d))

include h

/-- Same identification for the arrow with spectator. -/
theorem read_spectator (b : S) :
    F.Carries ((earlier t i).go z b) (t.go z b)
      (p ▷ₐ b) (t.view.map (x.map d (aid b))) := by
  simp [AF.Carries, Periscope.go, earlier]
  apply (z.move P b).hom_isIso.cancel_left.mp
  erw [← Mor.seq_assoc, ← z.natural p (aid b)]
  rw [← t.act.natural]
  change ((y.right b).map (F.map p) ≫ₐ _) ≫ₐ _ = _
  change _ = _ ≫ₐ _ ≫ₐ _ ≫ₐ (y.right b).map (t.view.map d) ≫ₐ _
  simp
  rw [← Mor.seq_assoc, ← (y.right b).map_seq, h, (y.right b).map_seq, Mor.seq_assoc]

variable (A : Active F) {B : S} (u : IsoA (F (tUnit _)) (F B))

/-- Reading via an exposed wire. -/
theorem read_battery :
    F.Carries ((A.addIso u P).symm.trans i) ((A.addIso u t.wire).symm.trans t.read)
      (p ▷ₐ B) (t.view.map d) := by
  rw [AF.Carries, ← A.openR_passive u]
  simp [Active.openR]
  rw [h]

/-- Both (exposed wire, then spectator). -/
theorem read_both (b : S) :
    F.Carries (exposed A u ((earlier t i).go z b)) (exposed A u (t.go z b))
      ((p ▷ₐ B) ▷ₐ b) (t.view.map (x.map d (aid b))) := by
  apply Eq.symm
  apply theta A u _ (A.openR_passive u p).symm
  rw [A.wr_passive]
  exact Eq.symm (read_spectator t z h b)

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
