module

public import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart.Inclusion
public import OAI.NumberTheory.Langlands.LatticeModifications.Graded.Hom
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Signed included grades

The hem on a sound tray gives a graded homomorphism, split-injective
page by page, agreeing across enlargements, carrying ordinary buttons
to ordinary buttons.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart

open CategoryTheory.Langlands
open Supply
open scoped Ac

variable {K N : Ac.{0}} [Tensor K] [Tensor N]
variable {m : Mill K Badge} {G : TFun K N} {B : Badges}

variable (u v : Chart m G)

/-- Totalize indexing by words. -/
def stitch (T : Tray) (g) : Mor ((u.gear T).v g) ((v.gear T).v g) := by
  classical
  let P (f : Mor ((u.gear T).v g) ((v.gear T).v g)) :=
    ∃ A ⊆ T.kit.tokens, g = deg A ∧ ArrowEq f (u.hem v (T.cell A))
  exact if h : ∃ f, P f then h.choose else 0

private theorem unit_aux {α : Type} [AddCommGroup α] (R S : Graded N α)
    (f : Mor (R.v 0) (S.v 0))
    (s : f.IsIso) (k : R.mul (zero_add 0) ≫ₐ f = f ⊗ₐ f ≫ₐ S.mul (zero_add 0)) :
    R.unit.hom ≫ₐ f = S.unit.hom := by
  obtain ⟨e,-,h⟩ := s
  let b := S.unit.hom ≫ₐ e
  have hb : b ≫ₐ f = S.unit.hom := by unfold b; rw [Mor.seq_assoc, h, Mor.seq_aid]
  apply (tRUnit (tUnit N)).hom_isIso.cancel_left.mp
  calc
    _ = (R.unit.hom ≫ₐ f) ⊗ₐ S.unit.hom ≫ₐ S.mul (zero_add 0) := by
        rw [← wr_seq_wl, Mor.seq_assoc, S.runit, tRUnit_nat]
    _ = R.unit.hom ⊗ₐ b ≫ₐ R.mul (zero_add 0) ≫ₐ f := by
        rw [k, ← Mor.seq_assoc, tMap_seq_tMap, hb]
    _ = _ := by
        rw [← wl_seq_wr, Mor.seq_assoc, ← Mor.seq_assoc (R.unit.hom ▷ₐ _),
          R.lunit, ← Mor.seq_assoc, tLUnit_nat, Mor.seq_assoc, hb, tLUnit_tUnit]

variable {u v} [ChartKit] {T : Tray} (n : T.Names)

include n

private theorem Valid.spec (hu : u.Valid T.badges) :
    (u.gear T).On T.kit.tokens ∧
    Book.Agrees T.kit.tokens (u.gear T).book (T.weaveBook u.weave) :=
  Book.grade_spec (ChartKit.weaveBook n hu.signed)

private theorem Valid.mul_spec (hu : u.Valid T.badges)
    {A D E} (p : CatWords A D E) (s : E ⊆ T.kit.tokens) :
    ArrowEq ((u.gear T).mul p.add)
      (u.weave.mult (T.cell A) (T.cell D) (T.cell E)) := by
  have eq : (u.gear T).book.mul A D E = (u.gear T).mul p.add := dite_eq_left p.add
  exact (ArrowEq.ofEq eq.symm).trans ((hu.spec n).2.mul p s)

namespace Hemmed

variable (h : Hemmed u v T.badges)
include h

theorem entry {A} (s : A ⊆ T.kit.tokens) :
    ArrowEq (u.stitch v T (deg A)) (u.hem v (T.cell A)) := by
  have hex : ∃ f : Mor ((u.gear T).v (deg A)) ((v.gear T).v (deg A)),
      ∃ D ⊆ T.kit.tokens, deg A = deg D ∧ ArrowEq f (u.hem v (T.cell D)) :=
    ⟨_, A, s, rfl, castArrow_arrowEq ((h.fst.spec n).2.obj s).symm
      ((h.snd.spec n).2.obj s).symm _⟩
  unfold stitch
  rw [dite_eq_left hex]
  obtain ⟨D, -, e, hD⟩ := hex.choose_spec
  cases deg_injective e
  exact hD

theorem stitch_mul {a b c} (p : a + b = c) :
    (u.gear T).mul p ≫ₐ u.stitch v T c =
      u.stitch v T a ⊗ₐ u.stitch v T b ≫ₐ (v.gear T).mul p := by
  by_cases ha : ¬ IsDeg T.kit.tokens a
  · have z := (tRight ((u.gear T).v b)).map_isZero ((h.fst.spec n).1 a ha)
    exact (z.eq_from _).trans (z.eq_from _).symm
  by_cases hb : ¬ IsDeg T.kit.tokens b
  · have z := (tLeft ((u.gear T).v a)).map_isZero ((h.fst.spec n).1 b hb)
    exact (z.eq_from _).trans (z.eq_from _).symm
  by_cases hc : ¬ IsDeg T.kit.tokens c
  · have z := (h.snd.spec n).1 c hc
    exact (z.eq_to _).trans (z.eq_to _).symm
  obtain ⟨A,x,rfl⟩ := not_not.mp ha
  obtain ⟨D,y,rfl⟩ := not_not.mp hb
  obtain ⟨E,z,rfl⟩ := not_not.mp hc
  have j := deg_cat p
  exact ((h.fst.mul_spec n j z).seq (h.entry n z)).transfer
    (((h.entry n x).tensor (h.entry n y)).seq (h.snd.mul_spec n j z))
    (h.mult (n.join j z) (n.fits x) (n.fits y) (n.fits z))

omit n h [Tensor N] [ChartKit] in
private theorem split_aux {X X' Y Y' : N} {f : Mor X Y} {g : Mor X' Y'} (e : ArrowEq f g) :
    (∃ r, g ≫ₐ r = aid _) → ∃ r, f ≫ₐ r = aid _ := by
  cases e
  exact id

theorem stitch_split (a) : ∃ r, u.stitch v T a ≫ₐ r = aid _ := by
  by_cases ha : IsDeg T.kit.tokens a
  · obtain ⟨A,x,rfl⟩ := ha
    exact split_aux (h.entry n x) (h.split (n.fits x))
  exact ⟨0, (Mor.seq_zero ..).trans (Eq.symm ((h.fst.spec n).1 a ha))⟩

theorem stitch_plain {A} (s : A ⊆ T.kit.tokens) (q : T.dust A = ∅) :
    ArrowEq (u.stitch v T (deg A)) (u.baseHem v (T.base A)) := by
  refine (h.entry n s).trans ?_
  unfold Tray.cell
  rw [q]
  exact h.plain (n.base_sub s)

theorem stitch_iso {A} (s : A ⊆ T.kit.tokens) (q : T.dust A = ∅) :
    (u.stitch v T (deg A)).IsIso :=
  (h.stitch_plain n s q).isIso (h.base_iso (n.base_sub s))

theorem stitch_unit :
    (u.gear T).unit.hom ≫ₐ u.stitch v T 0 = (v.gear T).unit.hom := by
  refine unit_aux _ _ _ ?_ (h.stitch_mul n _)
  rw [← deg_empty]
  exact h.stitch_iso n (Finset.empty_subset _) (Tray.dust_empty T)

theorem stitch_bill {A} (s : A ⊆ T.kit.tokens) (q : T.dust A = ∅) :
    u.bill T A ≫ₐ u.stitch v T (deg A) = v.bill T A := by
  have f := h.stitch_plain n s q
  unfold bill
  erw [dite_eq_left f.src.symm, dite_eq_left f.tgt.symm]
  exact ((castArrow_arrowEq ..).seq f).transfer (castArrow_arrowEq ..)
    (h.base₁ (n.base_sub s))

theorem stitch_agrees {m' : Mill K Badge} {u' v' : Chart m' G} {T' : Tray}
    (n' : T'.Names) (h' : Hemmed u' v' T'.badges)
    (e : T ⊆ T')
    (hu : Agrees T.badges u u') (hv : Agrees T.badges v v') {A} (s : A ⊆ T.kit.tokens) :
    ArrowEq (u.stitch v T (deg A)) (u'.stitch v' T' (deg A)) := by
  have back := (h'.entry n' (Finset.Subset.trans s (Tray.tokens_mono e))).symm
  rw [← Tray.cell_eq n' e s] at back
  exact (h.entry n s).trans ((hu.hem hv (n.fits s)).trans back)

/-- The comparison of graded awards. -/
def embroidery (n : T.Names) (h : Hemmed u v T.badges) :
    (u.gear T).Hom (v.gear T) where
  app := u.stitch v T
  unit := h.stitch_unit n
  mul := h.stitch_mul n

end Hemmed
end OAI.NumberTheory.Langlands.LatticeModifications.Dust.Chart
