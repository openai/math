module

public import OAI.NumberTheory.Langlands.LatticeModifications.Vendor.CrossLens
public import OAI.NumberTheory.Langlands.LatticeModifications.VendorPort

/-!
# Support and saturation for the bridge lens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Bridge.Mount

open scoped Ac
open Filter

section
variable {N C : Ac} [Tensor N] {F : AF N C} {A : Active F} {S : Store}
  (d : Stored S A)

private def centerIso {X Y : N} (f : IsoA (F X) (F Y)) (hf : d.Supports ⊥ f.hom) :
    IsoA (d.toCenter X) (d.toCenter Y) where
  hom := d.centerMk _ hf
  inv := d.centerMk _ hf.inv
  hom_inv := d.center_ext f.hom_inv
  inv_hom := d.center_ext f.inv_hom

private lemma unpin {X Y X' Y' : d.center}
    (x : IsoA X X') (y : IsoA Y Y') (q)
    (f : Mor (F (d.orig X)) (F (d.orig Y)))
    (hf : d.Supports (X := d.orig X') (Y := d.orig Y') q
      (d.out.map x.inv ≫ₐ f ≫ₐ d.out.map y.hom)) :
    d.Supports q f := by
  have h : d.Supports (X := d.orig X) (Y := d.orig Y) q
      (d.out.map x.hom ≫ₐ (d.out.map x.inv ≫ₐ f ≫ₐ d.out.map y.hom) ≫ₐ d.out.map y.inv) :=
    ((d.supports_coeArrow _).mono bot_le).seq
      (hf.seq ((d.supports_coeArrow _).mono bot_le))
  erw [Mor.seq_assoc, Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.seq_aid,
    ← Mor.seq_assoc, ← AF.map_seq, IsoA.hom_inv, AF.map_aid, Mor.aid_seq] at h
  exact h

private lemma supports_sum {X Y} {J : Type} (s : Finset J) (f : J → Mor (F X) (F Y))
    (hf : ∀ j, d.Supports ⊥ (f j)) :
    d.Supports ⊥ (∑ j ∈ s, f j) := by
  classical
  induction s using Finset.induction with
  | empty => simpa only [Finset.sum_empty] using d.supports_zero ⊥ X Y
  | insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hf j).add ih
end

variable {I : Type} {U : UFrame I} [Serre.Available.{0}] {l : Bridge U}
  (M : l.Mount) {X Y Z : l.B.N} {X' Y' Z' : l.Seq}
  (x : l.Cross X X') (y : l.Cross Y Y') (z : l.Cross Z Z')

lemma lift_support {r q} (hq : l.Guards r q) (f : l.B.Arr X Y)
    (hf : l.B.s.Supports r f) :
    l.R.d.Supports q (M.lift x y (l.e.map f)) := by
  apply unpin _ x.right.iso y.right.iso
  change l.R.d.Supports (X := l.b _) (Y := l.b _) q (x.R y _)
  rw [key]
  apply hq.map (X := x.root) (Y := y.root)
  have h : (l.A.ctrl l.v).stored.Supports (X := X) (Y := Y) r (l.e.map f) := by
    intro m n hm
    rw [← (l.A.socket l.v).fit.map_move, ← (l.A.socket l.v).fit.map_move, hf hm]
  exact (Stored.supports_passive _ _ x.left.iso.inv).seq
    (h.seq (Stored.supports_passive _ _ y.left.iso.hom))

lemma issues₂ {r d} (hq : l.Guards r (U.cls d))
    (hb : ∀ᶠ i in U.f, (l.R.S i).Bank (d i)) :
    M.lens.Issues₂ r d := by
  intro X Y X' Y' x y f u hf hu
  obtain ⟨p, g, v, hp, hg, hv, hs⟩ := l.R.issue₂ _ _ _ d hb _ _
    (M.lift_support x y hq f hf) (M.lift_support x x hq u hu)
  exact ⟨p, g, v, ⟨hp, hg⟩, ⟨hp, hv⟩, hs⟩

private lemma add_home (s : l.S) (T : l.R.W)
    (e : IsoA (M.E (l.F s)) (l.R.eval T))
    (he : l.R.d.Supports (X := l.b s) (Y := T) ⊥
      ((M.clasp (l.home s)).iso.inv ≫ₐ e.hom)) :
    ∃ y : l.Cross (l.a s) T.1, (M.clasp y).iso.hom = e.hom := by
  let c : IsoA (l.R.eval (l.b s)) (l.R.eval T) :=
    (M.clasp (l.home s)).iso.symm.trans e
  refine ⟨⟨T.2, s, Pin.home l.a s, ⟨(centerIso l.R.d c he).symm⟩⟩, ?_⟩
  change M.E.map (l.e.eval.map (aid _)) ≫ₐ (M.iso.app s).hom ≫ₐ
    (M.clasp (l.home s)).iso.inv ≫ₐ e.hom = _
  erw [AF.map_aid, AF.map_aid, Mor.aid_seq, ← M.clasp_home, IsoA.hom_inv_seq]

lemma closed (h : l.Guards ⊥ ⊥) : M.lens.Closed := by
  intro J _ X X' x Y Y' f g c hc
  obtain ⟨s, rfl⟩ := l.onto Y
  let T : l.R.W := ⟨Y', (l.R.ok_iff _).mp c.ok⟩
  let y := l.home s
  change ∀ j, l.Cross (X j) (X' j) at x
  suffices l.R.d.Supports (X := l.b s) (Y := T) ⊥
      ((M.clasp y).iso.inv ≫ₐ c.iso.hom) by
    obtain ⟨z, hz⟩ := M.add_home s T c.iso this
    exact ⟨z, Heart.Clasp.ext _ _ hz⟩
  erw [← hc, Mor.seq_sum]
  apply supports_sum
  intro j
  erw [← Mor.seq_assoc (M.lens.E.map _), ← Mor.seq_assoc]
  let g' : Mor (x j).thread T := ⟨g j⟩
  have a : l.R.d.Supports ⊥ (M.lift y (x j) (l.e.eval.map (f j))) :=
    M.lift_support y (x j) h _ (l.B.s.supports_passive _ _)
  have b := l.R.d.supports_passive ⊥ g'
  rw [← l.R.map_passive] at b
  exact a.seq b

end OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Bridge.Mount
