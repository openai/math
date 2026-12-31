module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Walk

/-!
# Walking while seeing two different palettes

Commutes with entry, if entry admissible at destination.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.CategoryTheory DG

lemma Lab.Venue.Passport.admits
    {ι κ : Type} {L : Lab ι} {M : Lab κ} {A B : M.Venue} {r} {F} {p}
    (h : A.Passport B (.id _) r F) (a : B.P.Admits L p) :
    A.P.Admits L p :=
  a.pull fun _ => h.quotes

namespace Emission
open Supply Travel Filter
open scoped Ac

variable {K : Ac.{0}} [Tensor K]
  {I : Type} {S : Theme I} {U : UFrame I}
  {x : Years K S}
  {p : x.Buttons} {s : ℕ → ℕ}
  {β : TempoBand U}
  {A : S.Patch} {g₀ g F : Face}
  {i j : S.Pad U}

lemma Years.Ground.trimVis (h : x.Ground β p s A g F)
    (sub : g₀ ⊆ g) (ne : g₀.Nonempty) :
    x.Ground β p s A g₀ F :=
  ⟨h.toSunrise, ne, sub.trans h.sub⟩

lemma sector_sub (sub : g₀ ⊆ g) :
    ((A.sector U g F).zone β).Sub ((A.sector U g₀ F).zone β) where
  station z := by
    refine ⟨⟨⟨sub.trans z.pal.1,z.pal.2⟩, z.valid,z.time,?_,z.top⟩, z.works⟩
    intro c m
    obtain ⟨a,p,t⟩ := z.small c m
    exact ⟨a,⟨sub.trans p.1,p.2⟩,t⟩
  agree := id

namespace Years.Ground

variable [Serre.Available.{0}] [Theme.GrowLaw]
  {D : Depot K}
  (l : D.BasicLaw)
  (h : x.Ground β p s A g F)
  (sub : g₀ ⊆ g) (ne : g₀.Nonempty) (slots : g₀.slots = g.slots)
include l h sub ne slots

local notation "W₀" => D.walk x A g₀ F
local notation "W" => D.walk x A g F
local notation "E" => D.enter U x g₀ g

private theorem across {n} (t : ((A.sector U g F).zone β).Tile i j n)
    (a : (D.Venue U x g j.data).P.Admits (orth g₀) (g₀.route g)) :
    W₀ i j ≫ E j.data = E i.data ≫ W i j := by
  have gstep := h.step l t
  have step := (h.trimVis sub ne).step l ((sector_sub sub).tile t)
  let := gstep.iso
  have back := (l.base.incl gstep.right).inv
  have b : (D.Venue U x g n).P.Admits (orth g₀) (g₀.route g) := back.admits a
  have c : (D.Venue U x g i.data).P.Admits (orth g₀) (g₀.route g) := (l.base.incl gstep.left).admits b
  have tile : D.Gate U x p s g₀ g n :=
    ⟨sub, slots, step.left.tgt, gstep.left.tgt, b⟩
  have left := l.base.comm
    ⟨sub, slots, step.left.src, gstep.left.src, c⟩ tile step.left gstep.left
  have right := l.base.comm
    ⟨sub, slots, step.right.src, gstep.right.src, a⟩ tile step.right gstep.right
  rw [← cancel_mono (D.incl U x g j.data n), Category.assoc, Category.assoc,
    ← right, gstep.eq, ← Category.assoc, step.eq, left]

private theorem across_road {f}
    (r : ((D.fleet U x).tram.see (fun _ => g)).Road ((A.sector U g F).zone β) i j f) :
    A.Fits β g F i ∧ A.Fits β g F j ∧ i.tempo ≤ j.tempo ∧
      ((D.Venue U x g j.data).P.Admits (orth g₀) (g₀.route g) → W₀ i j ≫ E j.data = E i.data ≫ W i j) := by
  have hs := h.trimVis sub ne
  have t := h.tracks l
  have t₀ := hs.tracks l
  have small := sector_sub (β := β) (A := A) (F := F) sub
  induction r with
  | edge tile => exact ⟨tile.src, tile.tgt, tile.step.1, h.across l sub ne slots tile⟩
  | refl hi =>
    refine ⟨hi,hi,le_rfl,fun _ => ?_⟩
    rw [t.id hi, t₀.id (small.apt hi), Category.id_comp, Category.comp_id]
  | @symm i j _ _ eq _ ih =>
    obtain ⟨hi,hj,_,sq⟩ := ih
    refine ⟨hj,hi,eq.ge,fun a => ?_⟩
    let := t.iso hi hj eq
    specialize sq ((h.passport l hj hi eq.ge).admits a)
    rw [← cancel_mono (W i j), Category.assoc, Category.assoc,
      ← sq, t.comp hj hi hj eq.ge eq.le, t.id hj, ← Category.assoc,
      t₀.comp (small.apt hj) (small.apt hi) (small.apt hj) eq.ge eq.le, t₀.id (small.apt hj),
      Category.comp_id, Category.id_comp]
  | trans _ _ ih jh =>
    obtain ⟨hi,hj,e,sq⟩ := ih
    obtain ⟨_,hk,g',rq⟩ := jh
    refine ⟨hi,hk,e.trans g',fun a => ?_⟩
    specialize sq ((h.passport l hj hk g').admits a)
    rw [← t.comp hi hj hk e g', ← t₀.comp (small.apt hi) (small.apt hj) (small.apt hk) e g',
      Category.assoc, rq a, ← Category.assoc, sq, Category.assoc]

lemma walk_enter
    (hi : A.Fits β g F i) (hj : A.Fits β g F j)
    (a : i.tempo ≤ j.tempo) (ok : (D.Venue U x g j.data).P.Admits (orth g₀) (g₀.route g)) :
    CommSq (E i.data) (W₀ i j) (W i j) (E j.data) :=
  ⟨((h.across_road l sub ne slots ((h.tracks l).road hi hj a)).2.2.2 ok).symm⟩

end Years.Ground
end Emission
end OAI.NumberTheory.Langlands.LatticeModifications
