module

public import OAI.NumberTheory.Langlands.AF
public import OAI.CategoryTheory.Langlands.BiexactTensor

/-!
# Isomorphic linear relations and whiskering
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac


namespace RelA

open CategoryTheory.Langlands

variable {C D D' : Ac} [Abel C] [Abel D] [Abel D']
variable {X Y Z W X' Y' Z' W' : C}

/-- A commuting square comparing rows r, r' by vertical isos. -/
def Square (r : RelA X Y) (s : RelA X' Y') (e : IsoA X X') (d : IsoA Y Y') : Prop :=
  r ≫ᵣ d.hom.asRel = e.hom.asRel ≫ᵣ s

namespace Square

variable {r : RelA X Y} {r' : RelA X' Y'} {e : IsoA X X'} {d : IsoA Y Y'}

theorem refl (r : RelA X Y) : r.Square r (.refl _) (.refl _) := by simp [Square]

theorem eq (h : r.Square r' e d) : r ≫ᵣ d.hom.asRel = e.hom.asRel ≫ᵣ r' := h

theorem iff_points : r.Square r' e d ↔ ∀ x y, r x y ↔ r' (e.hom x) (d.hom y) := by
  constructor
  · intro h x y
    have := congrArg (· x (d.hom y)) h.eq
    simpa [seq_rel, d.hom_monic.eq_iff] using this
  intro h
  unfold Square
  ext x y
  obtain ⟨y,rfl⟩ := d.hom_epic y
  simpa [seq_rel, d.hom_monic.eq_iff] using h x y

theorem symm (h : r.Square r' e d) : r'.Square r e.symm d.symm :=
  iff_points.mpr fun _ _ => (iff_points.mp h _ _ |>.trans (by simp)).symm

theorem trans (h : r.Square r' e d) {s : RelA Z W} {f : IsoA X' Z} {g : IsoA Y' W}
    (k : r'.Square s f g) : r.Square s (e.trans f) (d.trans g) :=
  iff_points.mpr fun x y => by
    rw [iff_points.mp h x y, iff_points.mp k]
    simp

theorem seq (h : r.Square r' e d) {s : RelA Y Z} {s' : RelA Y' Z'} {f : IsoA Z Z'}
    (k : s.Square s' d f) : (r ≫ᵣ s).Square (r' ≫ᵣ s') e f := by
  rw [Square, seq_assoc, k.eq, ← seq_assoc, h.eq, seq_assoc]

theorem prod (h : r.Square r' e d) {s : RelA Z W} {s' : RelA Z' W'}
    {f : IsoA Z Z'} {g : IsoA W W'} (k : s.Square s' f g) :
    (r.prod s).Square (r'.prod s') (bip.iso e f) (bip.iso d g) := by
  apply iff_points.mpr
  intro x y
  rw [prod_rel, prod_rel, iff_points.mp h, iff_points.mp k]
  simp [bip.iso]

theorem asRel {f : Mor X Y} {g : Mor X' Y'} (h : f ≫ₐ d.hom = e.hom ≫ₐ g) :
    f.asRel.Square g.asRel e d := by
  rw [Square, ← seq_asRel, ← seq_asRel, h]

theorem push (h : r.Square r' e d) (s : Sb X) :
    d.hom.push (r.push s) = r'.push (e.hom.push s) := by
  rw [← asRel_push, ← seq_push, h.eq, seq_push, asRel_push]

theorem flip (h : r.Square r' e d) : r.flip.Square r'.flip d e :=
  iff_points.mpr fun _ _ => iff_points.mp h _ _

theorem pull (h : r.Square r' e d) (s : Sb Y) :
    e.hom.push (r.pull s) = r'.pull (d.hom.push s) :=
  h.flip.push _

theorem sb (h : r.Square r' e d) : (bip.iso e d).hom.push r.sb = r'.sb := by
  apply (bip.iso e d).hom_epic.pull_injective
  rw [(bip.iso e d).hom_monic.pull_push]
  ext
  simp [iff_points.mp h, bip.iso]

theorem map (h : r.Square r' e d) {F : AF C D} (ex : F.Exact) :
    (F.relMap r).Square (F.relMap r') (F.iso e) (F.iso d) := by
  simpa [Square, ex.relMap_seq] using congrArg F.relMap h.eq

theorem natural {F G : AF C D} (a : AI F G) (r : RelA X Y) :
    (F.relMap r).Square (G.relMap r) (a.app X) (a.app Y) :=
  a.relMap_natural _

/-- Naturality when both functors are composite. -/
theorem grid {F : AF C D} (ex : F.Exact) {G : AF D D'}
    {E : Ac} [Abel E] {F' : AF C E} (ex' : F'.Exact) {G' : AF E D'}
    (a : AI (F.seq G) (F'.seq G')) (r : RelA X Y) :
    (G.relMap (F.relMap r)).Square (G'.relMap (F'.relMap r)) (a.app X) (a.app Y) := by
  simpa [ex.seq_relMap, ex'.seq_relMap] using natural a r

end Square

theorem run_asRel_prod (f : Mor X Y) (g : Mor Z W) :
    f.asRel.prod g.asRel = (bip.map f g).asRel := by
  ext
  simp only [prod_rel, asRel_rel]
  constructor
  · rintro ⟨h,k⟩
    exact bip.el_ext (by simpa) (by simpa)
  · rintro rfl; simp

variable [SemTensor C]

/-- Ordered tensoring of relations: act on first factor, then second factor.
No claim to a symmetric/interchange law in general. -/
def twist (r : RelA X Y) (s : RelA Z W) : RelA (X ⊗ₒ Z) (Y ⊗ₒ W) :=
  (tRight Z).relMap r ≫ᵣ (tLeft Y).relMap s

theorem twist_asRel (f : Mor X Y) (g : Mor Z W) :
    f.asRel.twist g.asRel = (f ⊗ₐ g).asRel := by
  rw [twist, AF.relMap_asRel, AF.relMap_asRel, ← seq_asRel]
  exact congrArg Mor.asRel (wr_seq_wl ..)

theorem twist_refl (X Y : C) : (refl X).twist (refl Y) = refl _ := by
  rw [twist, AF.relMap_refl, AF.relMap_refl]
  exact refl_seq _

variable [TensorExact C] {r : RelA X Y} {r' : RelA X' Y'} {e : IsoA X X'} {d : IsoA Y Y'}

theorem Square.wl (u : IsoA Z W) (h : r.Square r' e d) :
    ((tLeft Z).relMap r).Square ((tLeft W).relMap r') (u.tensor e) (u.tensor d) := by
  let i : AI (tLeft Z) (tLeft W) :=
    ⟨fun T => (tRight T).iso u, fun g => (wl_seq_wr ..).trans (wr_seq_wl ..).symm⟩
  have a {S T} (v : IsoA S T) : ((tLeft Z).iso v).trans (i.app T) = u.tensor v :=
    IsoA.ext (wl_seq_wr ..)
  rw [← a, ← a]
  exact (h.map (tLeft_exact Z)).trans (.natural i _)

theorem Square.wr (u : IsoA Z W) (h : r.Square r' e d) :
    ((tRight Z).relMap r).Square ((tRight W).relMap r') (e.tensor u) (d.tensor u) := by
  let i : AI (tRight Z) (tRight W) :=
    ⟨fun T => (tLeft T).iso u, fun g => (wr_seq_wl ..).trans (wl_seq_wr ..).symm⟩
  have a {S T} (v : IsoA S T) : ((tRight Z).iso v).trans (i.app T) = v.tensor u :=
    IsoA.ext (wr_seq_wl ..)
  rw [← a, ← a]
  exact (h.map (tRight_exact Z)).trans (.natural i _)

theorem Square.twist {s : RelA Z W} {s' : RelA Z' W'} {f : IsoA Z Z'} {g : IsoA W W'}
    (h : r.Square r' e d) (k : s.Square s' f g) :
    (r.twist s).Square (r'.twist s') (e.tensor f) (d.tensor g) :=
  (h.wr f).seq (k.wl d)

variable [SemTensor D]

theorem Square.relMap_wl (F : STFun C D) (ex : F.toAF.Exact) (r : RelA X Y) (Z : C) :
    ((tLeft (F Z)).relMap (F.relMap r)).Square (F.relMap ((tLeft Z).relMap r))
      (F.mul Z X) (F.mul Z Y) := by
  let i : AI (F.toAF.seq (tLeft (F Z))) ((tLeft Z).seq F.toAF) :=
    ⟨fun T => F.mul Z T, fun g => by
      have := F.mul_nat (aid Z) g
      rw [AF.map_aid] at this
      exact this⟩
  exact grid ex (tLeft_exact _) i r

theorem Square.relMap_wr (F : STFun C D) (ex : F.toAF.Exact) (r : RelA X Y) (Z : C) :
    ((tRight (F Z)).relMap (F.relMap r)).Square (F.relMap ((tRight Z).relMap r))
      (F.mul X Z) (F.mul Y Z) := by
  let i : AI (F.toAF.seq (tRight (F Z))) ((tRight Z).seq F.toAF) :=
    ⟨fun T => F.mul T Z, fun g => by
      have := F.mul_nat g (aid Z)
      rw [AF.map_aid] at this
      exact this⟩
  exact grid ex (tRight_exact _) i r

theorem Square.relMap_twist (F : STFun C D) (ex : F.toAF.Exact)
    (r : RelA X Y) (s : RelA Z W) :
    ((F.relMap r).twist (F.relMap s)).Square (F.relMap (r.twist s))
      (F.mul X Z) (F.mul Y W) := by
  unfold RelA.twist
  rw [ex.relMap_seq]
  exact (relMap_wr F ex ..).seq (relMap_wl F ex ..)

end RelA
end OAI.NumberTheory.Langlands
