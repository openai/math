module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Chest.Earn
public import OAI.NumberTheory.Langlands.LatticeModifications.Sash.Gap

/-! Capturing subwindows. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.LongBridge

open scoped Ac

open PIT
variable {I : Type} [Serre.Available.{0}]

namespace Dial
variable {g : Fog I} {d : Dial g} {X : g.world}

lemma Thick.push {S : Sb X} (h : d.Thick S) {Y} {f : Mor X Y} (e : f.Epic) :
    d.Thick (f.push S) := by
  obtain ⟨t,h⟩ := h
  refine ⟨t,?_⟩
  have := f.push_mono h
  rwa [slab_push, e.range, Mor.push_top] at this

lemma Flat.cut_le (hx : d.Flat X) (p : Sash (d.roll X)) (hp : p.top ≤ BL.base _)
    (L : BL (d.roll X)) (A : Sb (d.ι p.obj)) :
    d.ι.sub (p.cut L) ≤ A ↔
      ∀ x : El (d.get p.top).obj, (d.get p.top).incl x ∈ d.get L → d.slot p.layer x ∈ A := by
  trans p.cut L ≤ d.box A
  · exact forall_congr' fun _ => imp_congr (d.mem_sub _ _) Iff.rfl
  rw [p.cut_le, hx.le_iff (inf_le_left.trans hp), get_inf]
  constructor
  · intro h x hx
    have ht := (d.get p.top).incl_mem x
    have hm := h ⟨ht,hx⟩
    rw [mem_get, p.mem_lift] at hm
    rw [slot_apply]
    exact hm.2
  · rintro h y ⟨ht,hy⟩
    obtain ⟨x,rfl⟩ := Sb.mem_iff.mp ht
    rw [mem_get,p.mem_lift]
    have := h x hy
    rw [slot_apply] at this
    exact ⟨ht,this⟩

end Dial

namespace Chest

variable {B : Machine I} {p : Lamps B}
variable {a : Batch B.N} {A : Type}
variable {U : UFrame I} {d : WheelDial U p}

def captured (x y : Chest A d a) : BL (d.roll y.prism.X) :=
  d.lat (y.cabin.icon.pull (x.vault.cut U a false))

variable {x y : Chest A d a}
variable (lx : x.Live) (ly : y.Live)
include lx

lemma thick : d.Thick (x.vault.cut U a false) := by
  rw [← lx.stable.high]
  exact (lx.flat.get_thick _).push lx.stable.iso.epic

include ly

lemma get_captured :
    d.get (x.captured y) = y.cabin.icon.pull (x.vault.cut U a false) :=
  ly.flat.get_lat ((thick lx).pull _)

variable {f : Tape B a a}
  (i : wireMap U p f = aid _) (e : x.Earns y f)
include i e

lemma captured_le :
    x.captured y ≤ y.prism.M := by
  rw [captured, ly.flat.lat_le_iff ((thick lx).pull _)]
  have h := e false
  rw [i, Mor.aid_push, ← ly.stable.high] at h
  have := y.cabin.icon.pull_mono h
  rwa [Cabin.top, ly.stable.iso.monic.pull_push] at this

lemma entry {t : El (wire U p a)} {q} (h : lx.good.sq.has t q) :
    ly.good.sq.has t ((lamp U p).map (x.map y f) q) := by
  rw [← Mor.aid_apply t, ← i]
  exact earned_square lx ly e h

omit i e lx in
lemma Live.back {t : El (wire U p a)} {q}
    (h : ly.good.sq.has t q) (z : y.Seal) :
    ∃ r : El y.prism.m.obj,
      y.cabin.icon (y.prism.m.incl r) = t ∧ y.slot r = z.iso.inv q := by
  obtain ⟨v,rfl⟩ := ly.stable.iso.epic t
  obtain ⟨r,rfl⟩ := Sb.mem_iff.mp (pre_mem ly h)
  have hr := z.fits r
  rw [spine, Mor.seq_apply] at hr
  exact ⟨r, rfl, by rw [← ly.good.sq.uniq hr h, z.iso.hom_inv_apply]⟩

lemma captured_image (z : y.Seal) :
    d.ι.sub ((Sash.window y.prism.M d.W).cut (x.captured y)) =
      ((lamp U p).map (x.map y f) ≫ₐ z.iso.inv).range := by
  have hi : lx.good.sq.hi = x.vault.cut U a false := lx.good.sq_hi
  apply eq_of_forall_ge_iff
  intro A
  rw [ly.flat.cut_le _ ly.le, get_captured lx ly, ← hi]
  constructor
  · intro k r hr
    obtain ⟨q,rfl⟩ := Mor.mem_range.mp hr
    obtain ⟨t,h⟩ := lx.good.sq.exists_has q
    obtain ⟨s,rfl,hits⟩ := ly.back (entry lx ly i e h) z
    rw [Mor.seq_apply, ← hits]
    exact k s (lx.good.sq.mem_hi.mpr ⟨_,h⟩)
  · intro k s h
    change y.cabin.icon (y.prism.m.incl s) ∈ lx.good.sq.hi at h
    obtain ⟨q,h⟩ := lx.good.sq.mem_hi.mp h
    have hr := z.fits s
    erw [spine, Mor.seq_apply] at hr
    apply k
    refine Mor.mem_range.mpr ⟨q,?_⟩
    rw [Mor.seq_apply, ly.good.sq.uniq (entry lx ly i e h) hr, z.iso.hom_inv_apply]
    rfl

end Chest
end OAI.NumberTheory.Langlands.LatticeModifications.LongBridge
