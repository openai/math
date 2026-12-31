module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Strike
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Live.OpenChest
public import OAI.NumberTheory.Langlands.LatticeModifications.Film.Cut
public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Dial.Complete

/-! Preliminary kernel under a seal. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT
variable {I : Type} {B : Machine I} {p : Lamps B}
variable {a b : Batch B.N}
variable [Serre.Available.{0}]
variable {A : Type}
variable {U : UFrame I} {d : WheelDial U p}

lemma Dial.mem_sub {g : Fog I} (D : Dial g) {X} (S : Sb X) (x : El X) :
    (show El (D.ι X) from x) ∈ D.ι.sub S ↔ x ∈ S := by
  rw [AF.mem_sub]
  exact (Sb.mem_iff (S := S) (x := x)).symm

namespace Chest

variable {x : Chest A d a}

lemma slot_mem [U.CI] (j : ℚ) (m : A) (q : El x.prism.m.obj) :
    x.slot q ∈ d.ι.sub (x.prism.film.cut j d.W m) ↔
      x.prism.m.incl q ∈ d.get (x.prism.film.ker j d.W m) := by
  let : (wheel U p).U.CI := inferInstanceAs U.CI
  have h : d.seed (x.prism.m.incl q) ∈ x.prism.M :=
    (d.mem_get ..).mp (x.prism.m.incl_mem _)
  have e : x.slot q = x.prism.M.classAt d.W (d.seed (x.prism.m.incl q)) :=
    d.slot_apply (x.prism.M.layer _) q
  rw [e, Dial.mem_get]
  exact (d.mem_sub _ _).trans (x.prism.film.obs h j d.W m)

lemma pre_mem (live : x.Live) {g : (x.vault.ports a).Good U}
    {z : El x.prism.X} {y} (h : g.sq.has (x.cabin.icon z) y) :
    z ∈ x.prism.m := by
  have hi : g.sq.hi = x.cabin.top := g.sq_hi.trans live.stable.high.symm
  have hz : z ∈ x.cabin.icon.pull x.cabin.top := by
    rw [← hi]
    exact g.sq.mem_hi.mpr ⟨_,h⟩
  rwa [Cabin.top, live.stable.iso.monic.pull_push] at hz

lemma Seal.image [U.CI] (z : x.Seal) (live : x.Live) (j : ℚ) (m : A) :
    z.iso.hom.push (d.ι.sub (x.prism.film.cut j d.W m)) =
      (lamp U p).sub (x.K0 j m) := by
  rw [x.K0_image z.good]
  apply le_antisymm
  · intro y e
    obtain ⟨q,hq,rfl⟩ := Mor.mem_push.mp e
    obtain ⟨r,rfl⟩ := (Mor.epic_iff.mp live.slot_epic) q
    exact z.good.sq.mem_push.mpr ⟨x.spine r, Mor.mem_push.mpr
      ⟨_, (slot_mem j m r).mp hq, (Mor.seq_apply ..).symm⟩, z.fits r⟩
  · intro y e
    obtain ⟨v,hv,t⟩ := z.good.sq.mem_push.mp e
    obtain ⟨q,hq,rfl⟩ := Mor.mem_push.mp hv
    obtain ⟨r,rfl⟩ := Sb.mem_iff.mp (pre_mem live t)
    have h := z.fits r
    rw [spine, Mor.seq_apply] at h
    exact Mor.mem_push.mpr ⟨_, (slot_mem j m r).mpr hq, z.good.sq.uniq h t⟩

end Chest
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
