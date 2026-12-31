module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime.Component
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Sponsor
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Pitch
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Radix.Bin
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.CategoryTheory.Langlands.TensorUnitCoherence

/-!
# Making a sponsor

Build a fresh torsion without needing recutting
(`../../../ArithmeticIntersections/Arith/Radix/Bin`).
Take the width-one binomial presentation from a line L with two
jointly epic sections a, b and a neutral tiled shift S on V.
Write aX, bX : X → LX.

On any quotient q : LV → Y of that presentation, put p = q ∘ aV.
This is epic by q ∘ bV = p ∘ S. Then aY ∘ q = Lp (since L is a line)
makes aY epic as well, whence aY is iso and Y torsion by the degree count.
Also

    bY ∘ p = aY ∘ p ∘ S.

It follows p could only kill the first cell of a shift tower by killing
all cells. Thus p is epic even on the first cell. As these cells get
tiny, this proves freshness.
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime

open CategoryTheory.Langlands

open ArithmeticIntersections Arith Arith.Tiling
open scoped Ac

variable {R : Arith} {L : R.C}

private noncomputable def act (a : Mor (tUnit R.C) L) (X : R.C) :
    Mor X (L ⊗ₒ X) :=
  (tLUnit X).inv ≫ₐ a ▷ₐ X

private theorem natural {X Y : R.C} (a : Mor (tUnit R.C) L) (f : Mor X Y) :
    f ≫ₐ act a Y = act a X ≫ₐ L ◁ₐ f := by
  rw [act, act, ← Mor.seq_assoc, tLUnit_inv_nat, Mor.seq_assoc,
      wl_seq_wr, Mor.seq_assoc, wr_seq_wl]

variable {V Y : R.C} {a b : Mor (tUnit R.C) L} {S : Mor V V} {q : Mor (L ⊗ₒ V) Y}

private theorem p_epic (hab : (bip.desc a b).Epic)
    (hq : q.Epic) (eq : act b V ≫ₐ q = S ≫ₐ act a V ≫ₐ q) :
    (act a V ≫ₐ q).Epic := by
  let u := tLUnit V
  have h : (bip.desc (a ▷ₐ V) (b ▷ₐ V)).Epic := by
    erw [← (tRight V).bipIso_desc]
    exact (IsoA.inv_epic _).seq ((R.rightExact_right V).map_epic hab)
  have factor : bip.desc u.hom (u.hom ≫ₐ S) ≫ₐ act a V ≫ₐ q =
      bip.desc (a ▷ₐ V) (b ▷ₐ V) ≫ₐ q := by
    apply bip.ext_out
    · simp [act, u]
    · rw [bip.inr_desc_seq, bip.inr_desc_seq, Mor.seq_assoc, ← eq]; simp [act, u]
  exact Mor.Epic.of_seq (factor.symm ▸ h.seq hq)

section

variable [IsBundle L]
  (e : IsoA (R.η L) (tUnit R.G))
  (d : R.deg L = 1)

include e

-- As in Radix.line_turn, for this pencil
private theorem twist :
    act a (L ⊗ₒ V) = L ◁ₐ act a V := by
  let A : R.Bundle := { obj := L, isBundle := inferInstance, gen := tUnit R.G, iso := e }
  have h : (tLUnit _).inv ≫ₐ a ▷ₐ L = (tRUnit _).inv ≫ₐ L ◁ₐ a := by
    apply A.map_injective (A.tensor A)
    erw [Bundle.map_seq _ (R.unit.tensor A), Bundle.map_seq _ (A.tensor R.unit),
      Bundle.map_tLUnit_inv, Bundle.map_tRUnit_inv, Bundle.map_tensor,
      Bundle.map_tensor, Bundle.map_aid]
    let g : Mor (tUnit R.G) (tUnit R.G) := R.unit.map A a
    change (tLUnit (tUnit R.G)).inv ≫ₐ g ▷ₐ _ = (tRUnit (tUnit R.G)).inv ≫ₐ _ ◁ₐ g
    rw [tLUnit_tUnit, ← tRUnit_inv_nat, ← tLUnit_tUnit, tLUnit_inv_nat]
  unfold act
  rw [← Radix.slide, h, wr_seq, Mor.seq_assoc, tAssoc_nat, ← Mor.seq_assoc, wl_seq]
  congr 1
  apply ((tLeft L).map_isIso (tLUnit V).hom_isIso).monic.cancel.mp
  change _ ≫ₐ L ◁ₐ (tLUnit V).hom = _ ≫ₐ L ◁ₐ (tLUnit V).hom
  rw [Mor.seq_assoc, tTriangle, ← wr_seq, ← wl_seq, IsoA.inv_hom, IsoA.inv_hom, tMap_aid]

include d

private theorem degree_test {f : Mor Y (L ⊗ₒ Y)} (hf : f.Epic) :
    IsTorsion Y ∧ f.Monic := by
  have ses : ShortExactA f.ker.incl f := ⟨f.ker.incl_monic, f.exact_ker, hf⟩
  have rk : R.rk L = 1 := (R.rank_iso e).trans R.rank_unit
  have : IsTorsion f.ker.obj := by
    simpa [rk_tensor, rk, R.rk_eq_zero] using (R.rk_exact ses).symm
  have deg : R.deg f.ker.obj + R.rk Y = 0 := by
    have h := R.deg_exact ses
    rw [deg_tensor, d, rk] at h
    linarith only [h]
  obtain ⟨zero, ty⟩ := (add_eq_zero_iff_of_nonneg (R.deg_nonneg _) (R.rk_nonneg _)).mp deg
  exact ⟨R.rk_eq_zero.mp ty, f.exact_ker.monic_iff.mpr ((R.deg_eq_zero.mp zero).eq_from _)⟩

variable (hab : (bip.desc a b).Epic)
include hab

private theorem phase
    (hq : q.Epic) (eq : act b V ≫ₐ q = S ≫ₐ act a V ≫ₐ q) :
    let p := act a V ≫ₐ q
    IsTorsion Y ∧ (act a Y).Monic ∧
      S ≫ₐ p ≫ₐ act a Y = p ≫ₐ act b Y := by
  intro p
  have lift : q ≫ₐ act a Y = L ◁ₐ p := by rw [natural, twist e, ← wl_seq]
  have epi : (act a Y).Epic := Mor.Epic.of_seq (f := q) (by
    rw [lift]
    exact (R.rightExact_left L).map_epic (p_epic hab hq eq))
  obtain ⟨ty, m⟩ := degree_test e d epi
  refine ⟨ty, m, ?_⟩
  change _ = S ≫ₐ p at eq
  rw [← Mor.seq_assoc, ← eq, Mor.seq_assoc, lift, natural b p]

private theorem first_epi
    (hq : q.Epic) (eq : act b V ≫ₐ q = S ≫ₐ act a V ≫ₐ q)
    {W : R.C} {n : ℕ} {t : Mor W W} (rack : Rack n S t) :
    (rack.col 0 ≫ₐ act a V ≫ₐ q).Epic := by
  let p := act a V ≫ₐ q
  let first := rack.col 0 ≫ₐ p
  let g := first.range.proj
  obtain ⟨-, mono, k⟩ := phase e d hab (S := S) (hq.seq first.range.proj_epic)
    (by rw [← Mor.seq_assoc, eq, Mor.seq_assoc, Mor.seq_assoc])
  rw [← Mor.seq_assoc (act a V)] at k
  apply first.exact_range.epic_iff.mpr
  apply (p_epic hab hq eq).cancel.mp
  rw [Mor.seq_zero]
  refine rack.ext_col fun i => ?_
  rw [Mor.seq_zero]
  induction i using Fin.induction with
  | zero => exact (Mor.seq_assoc (rack.col 0) p g).symm.trans first.exact_range.seq_eq_zero
  | succ i ih =>
    apply mono.cancel.mp
    rw [← rack.advance, Mor.seq_assoc, Mor.seq_assoc, k, ← Mor.seq_assoc, ih,
      Mor.zero_seq, Mor.zero_seq]

variable [IsBundle V]

private theorem fresh
    (hq : q.Epic) (eq : act b V ≫ₐ q = S ≫ₐ act a V ≫ₐ q)
    (tiles : Tiles S) :
    (Map.id R).IsFresh Y := by
  refine ⟨(phase e d hab hq eq).1, ?_⟩
  -- Tiny-source bound as in Radix.fresh_bin
  intro X _
  change IsZeroA (Y ⊗ₒ X)
  apply R.deg_eq_zero.mp
  refine le_antisymm (all_mul_small (y := R.rk V * R.deg X) ?_) (R.deg_nonneg _)
  intro n
  obtain ⟨W, t, ⟨r⟩⟩ := tiles n
  have : IsBundle W := IsBundle.of_monic (f := r.col 0)
    (Mor.Monic.of_seq (g := r.row 0) (by rw [r.orth, ite_eq_left rfl]; exact (Mor.IsIso.aid _).monic))
  have rk : R.rk V = (n+1 : ℝ) * R.rk W := (r.map R.η).mass
  have deg : R.deg (W ⊗ₒ X) = R.rk W * R.deg X := by simp [deg_tensor]
  rw [rk, mul_assoc, ← deg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact (Radix.epi_fee (X := W ⊗ₒ X)
    ((R.rightExact_right X).map_epic (first_epi e d hab hq eq r))).1

end

public theorem component_sponsor [Map.SpecAPI] (h : Component R) : Nonempty (Sponsor R) := by
  have := h.full
  have := h.trim
  obtain ⟨L, _, d, ⟨e⟩, a, b, hab⟩ := h.pencil
  obtain ⟨V, v, f, t⟩ := h.tiled
  have line : Pitch 1 L := d ▸ Pitch.line e
  have rk : R.rk L = 1 := (R.rank_iso e).trans R.rank_unit
  have pitch : Pitch 1 (L ⊗ₒ R.nObj V) := by
    simpa only [add_zero] using line.tensor (pitch_nObj V)
  let W := Bundle.of (L ⊗ₒ R.nObj V)
  have rank : R.rk W.obj = 1 := (rk_tensor ..).trans (by rw [rk, rk_nObj, v, one_mul])
  have deg : R.deg W.obj = 1 := pitch.deg.trans ((one_mul _).trans rank)
  let S := R.nObj.map f
  let bin : Mor (R.nObj V) W.obj := act b _ - S ≫ₐ act a _
  let Y := bin.range.quot
  have y : (Map.id R).IsFresh Y := by
    refine fresh e d hab bin.range.proj_epic ?_ (t.map R.nObj)
    simpa only [bin, Mor.sub_seq, sub_eq_zero, Mor.seq_assoc] using bin.exact_range.seq_eq_zero
  have mono : bin.Monic := by
    have epi := (R.exact.map_exact bin.exact_range).epic_iff.mpr
      (y.toIsTorsion.zero.eq_to _)
    exact (R.η_monic_iff _).mp ((len_faithful _).monic_of_rk
      (((len _).rk_epic epi).trans (rank.trans ((rk_nObj V).trans v).symm)))
  have ses : ShortExactA bin bin.range.proj := ⟨mono, bin.exact_range, bin.range.proj_epic⟩
  refine ⟨{
    spec := (Map.id R).specialization
    z := ⟨Y, y⟩
    one := ?_
    V := V
    W := W
    presentation := ⟨_, _, ses⟩
    len_V := v
    rank_W := W.rank_eq_rk.trans rank
    deg_W := deg
    tilt_W := ?_
  }⟩
  · rw [R.deg_exact ses, (pitch_nObj V).deg, zero_mul, zero_add] at deg
    exact deg
  · rw [W.tiltSup_call, (R.call_eq_zero_iff 1 W.obj).mpr pitch.le, EReal.coe_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge.Regime
