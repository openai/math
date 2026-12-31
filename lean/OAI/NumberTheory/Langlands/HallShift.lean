module

public import OAI.NumberTheory.Langlands.CubeRotor
public import OAI.NumberTheory.Langlands.LatticeModifications.Bench.Eye.Power
public import OAI.NumberTheory.Langlands.BenchLiberate
import OAI.CategoryTheory.Langlands.TensorUnitCoherence
import OAI.NumberTheory.Langlands.Active.ActiveBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# Carrying, opening and closing passive pencils

We spell out comparison formulas for `interp`, interpreting a passive
two-input pencil using `Power` as an action. `pop` closes the carried
`interp` pencil back to `interp`, so active inputs and passive
carried inputs can be compared exactly in `rk_turn`.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Active

open CategoryTheory.Langlands

variable {N C : Ac} [Tensor N] {F : AF N C} (A : Active F)
variable {X X' E : N} (u : IsoA (F (tUnit N)) (F E))

/-- The structural shuffle of last two bindings. -/
def tailShift (X E Y : N) : Mor ((X ⊗ₒ E) ⊗ₒ Y) ((X ⊗ₒ Y) ⊗ₒ E) :=
  (tBraid ..).hom ≫ₐ (tAssoc ..).inv ≫ₐ (tBraid ..).hom ▷ₐ E

theorem tailShift_eq (X E Y : N) :
    tailShift X E Y = (tAssoc ..).hom ≫ₐ X ◁ₐ (tBraid ..).hom ≫ₐ (tAssoc ..).inv := by
  apply (tBraid Y (X ⊗ₒ E)).hom_isIso.cancel_left.mp
  apply (tAssoc Y X E).hom_isIso.cancel_left.mp
  rw [tailShift, raₐ% tSymmetry, IsoA.hom_inv_seq, raₐ% tHexagon,
      ← raₐ% Langlands.wl_seq, tSymmetry, tMap_aid, Mor.aid_seq, IsoA.hom_inv, Mor.seq_aid]

theorem via_openR (g : Mor (F X) (F X')) :
    (A.addIso u X).hom ≫ₐ A.openR u g = g ≫ₐ (A.addIso u X').hom :=
  IsoA.hom_inv_seq ..

theorem via_addIso (f : Mor X X') :
    (A.addIso u X).hom ≫ₐ F.map (f ▷ₐ E) = F.map f ≫ₐ (A.addIso u X').hom := by
  rw [← A.openR_passive u f, via_openR]

theorem via_addIso_wl (Y X : N) :
    (A.addIso u (Y ⊗ₒ X)).hom ≫ₐ F.map (tAssoc ..).hom = A.wl Y (A.addIso u X).hom := by
  have h : (tRUnit _).inv ≫ₐ (tAssoc Y X _).hom = Y ◁ₐ (tRUnit X).inv := by
    apply (tRUnit (Y ⊗ₒ X)).hom_isIso.cancel_left.mp
    rw [IsoA.hom_inv_seq, ← raₐ% tAssoc_tRUnit, ← Langlands.wl_seq, IsoA.hom_inv, tMap_aid, Mor.seq_aid]
  change (F.map _ ≫ₐ A.wl _ _) ≫ₐ _ = A.wl Y (F.map _ ≫ₐ A.wl _ _)
  rw [Mor.seq_assoc, wl_assoc, ← raₐ% F.map_seq, h, A.wl_seq, wl_passive]

theorem via_shift (X Y : N) :
    A.wr (A.addIso u X).hom Y ≫ₐ F.map (tailShift X E Y) =
      (A.addIso u (X ⊗ₒ Y)).hom := by
  rw [tailShift, F.map_seq, F.map_seq, raₐ% wr_braid, ← via_addIso_wl, Mor.seq_assoc,
      ← raₐ% F.map_seq, IsoA.hom_inv, F.map_aid, Mor.aid_seq, via_addIso,
      ← raₐ% F.map_seq, tSymmetry, F.map_aid, Mor.aid_seq]

end Active

namespace LatticeModifications.Bench.Eye.Power
open Active

variable {B : Bench} {H : Heart} {e : B.Eye H} (w : e.Power)
variable {P X X' Y Y' Z E : B.N}

def interp (f : Mor (X ⊗ₒ Y) Z) : Mor (w.T (e.eval X) Y) (e.eval Z) :=
  (w.move _ _).hom ≫ₐ e.eval.map f

-- more rewrite-friendly forms of the action laws
theorem interp_wr (p : Mor X' X) (f : Mor (X ⊗ₒ Y) Z) :
    w.T.map (e.eval.map p) (aid Y) ≫ₐ w.interp f = w.interp (p ▷ₐ Y ≫ₐ f) := by
  rw [interp, interp, e.eval.map_seq]
  rw [← Mor.seq_assoc, ← Mor.seq_assoc]
  exact congrArg (· ≫ₐ _) (w.m.natural p (aid Y))

theorem interp_wl (p : Mor Y' Y) (f : Mor (X ⊗ₒ Y) Z) :
    w.T.map (aid _) p ≫ₐ w.interp f = w.interp (X ◁ₐ p ≫ₐ f) := by
  rw [interp, interp, e.eval.map_seq]
  rw [← Mor.seq_assoc, ← Mor.seq_assoc]
  rw [← e.eval.map_aid]
  exact congrArg (· ≫ₐ _) (w.m.natural (aid _) p)

private theorem iwr {R S T : H.C} (p : Mor R S) (q : Mor S T) (X : B.N) :
    w.T.map (p ≫ₐ q) (aid X) = w.T.map p (aid X) ≫ₐ w.T.map q (aid X) :=
  (w.T.right X).map_seq ..

theorem interp_assoc (f : Mor (X ⊗ₒ Y ⊗ₒ E) Z) :
    (w.T.assoc (e.eval X) Y E).hom ≫ₐ w.interp f =
      w.T.map (w.move _ _).hom (aid E) ≫ₐ w.interp ((tAssoc ..).hom ≫ₐ f) := by
  rw [interp, interp, e.eval.map_seq]
  simp only [← Mor.seq_assoc]
  apply congrArg (· ≫ₐ _)
  rw [Mor.seq_assoc (w.T.map ..)]
  exact (w.m.assoc ..).symm

theorem interp_insert (p : Mor P (Y ⊗ₒ E)) (f : Mor (X ⊗ₒ Y) Z) :
    w.T.insert p (w.interp f) ≫ₐ (w.move _ _).hom =
      w.interp (X ◁ₐ p ≫ₐ (tAssoc ..).inv ≫ₐ f ▷ₐ E) := by
  rw [ActionA.insert, Mor.seq_assoc, Mor.seq_assoc, ← interp_wl]
  apply congrArg (_ ≫ₐ ·)
  apply (w.T.assoc (e.eval X) Y E).hom_isIso.cancel_left.mp
  rw [IsoA.hom_inv_seq, interp_assoc, IsoA.hom_inv_seq, interp, interp, iwr, Mor.seq_assoc]
  exact congrArg (_ ≫ₐ ·) (w.m.natural f (aid E))

theorem interp_carried (f : Mor (X ⊗ₒ Y) Z) (E : B.N) :
    w.T.carried (w.interp f) E ≫ₐ (w.move Z E).hom =
      w.T.map (w.move X E).hom (aid Y) ≫ₐ w.interp (tailShift .. ≫ₐ f ▷ₐ E) := by
  rw [ActionA.carried, Mor.seq_assoc, interp_insert, interp_assoc, tailShift_eq]
  simp only [Mor.seq_assoc]

theorem opened (u : IsoA (e.eval (tUnit B.N)) (e.eval E))
    {g : Mor (e.eval (X ⊗ₒ Y)) (e.eval Z)}
    {p : Mor ((X ⊗ₒ Y) ⊗ₒ E) (Z ⊗ₒ E)} (hp : e.eval.map p = e.active.openR u g) :
    w.T.map (e.active.addIso u X).hom (aid Y) ≫ₐ w.interp (tailShift .. ≫ₐ p) =
      (w.move X Y).hom ≫ₐ g ≫ₐ (e.active.addIso u Z).hom := by
  have k : w.T.map (e.active.addIso u X).hom (aid Y) ≫ₐ (w.move _ _).hom =
      (w.move X Y).hom ≫ₐ e.active.wr (e.active.addIso u X).hom Y := w.wr _ _
  rw [interp, e.eval.map_seq, raₐ% k, raₐ% via_shift, hp, via_openR]

variable (u : IsoA (e.eval (tUnit B.N)) (e.eval E))

def pop (X : B.N) : IsoA (e.eval X) (w.T (e.eval X) E) :=
  (e.active.addIso u X).trans (w.move _ _).symm

theorem pop_move (X : B.N) :
    (w.pop u X).hom ≫ₐ (w.move _ _).hom = (e.active.addIso u X).hom := by
  change (_ ≫ₐ (w.move _ _).inv) ≫ₐ _ = _
  rw [Mor.seq_assoc, IsoA.inv_hom, Mor.seq_aid]

theorem closing (f : Mor (X ⊗ₒ Y) Z) :
    w.T.map (w.pop u X).hom (aid Y) ≫ₐ w.T.carried (w.interp f) E =
      w.interp f ≫ₐ (w.pop u Z).hom := by
  apply (w.move Z E).hom_isIso.cancel_right.mp
  rw [Mor.seq_assoc, interp_carried, ← raₐ% iwr, pop_move, Mor.seq_assoc,
      pop_move, w.opened u (e.active.openR_passive u f).symm, interp, Mor.seq_assoc]

/-- The rank inserting an active input agrees with a passive carried insertion,
when they correspond on opening via an active isomorphism. -/
theorem rk_turn {W : H.C} (f : Mor (X ⊗ₒ Y) Z)
    {a : Mor W (e.eval X)} {p : Mor P (X ⊗ₒ E)} (i : IsoA W (e.eval P))
    (hp : a ≫ₐ (e.active.addIso u X).hom = i.hom ≫ₐ e.eval.map p) :
    (len H.C).rk (w.T.map a (aid Y) ≫ₐ w.interp f) =
      (len H.C).rk (w.T.insert p (w.interp ((tBraid ..).hom ≫ₐ f))) := by
  let ℓ := len H.C
  have k : w.interp f ≫ₐ (e.active.addIso u Z).hom =
      w.T.map (e.active.addIso u X).hom (aid Y) ≫ₐ w.interp (tailShift .. ≫ₐ f ▷ₐ E) := by
    rw [w.opened u (e.active.openR_passive u f).symm, interp, Mor.seq_assoc]
  have hi : (w.T.map i.hom (aid Y)).Epic :=
    ((w.T.right Y).map_isIso i.hom_isIso).epic
  rw [← ℓ.rk_seq_monic _ (e.active.addIso u Z).hom_monic, Mor.seq_assoc, k,
      ← raₐ% iwr, hp, iwr, Mor.seq_assoc, ℓ.rk_epic_seq hi, interp_wr,
      ← ℓ.rk_seq_monic (w.T.insert ..) (w.move Z E).hom_monic, interp_insert]
  have hb : (e.eval.map (tBraid P Y).hom).Epic :=
    (e.eval.map_isIso (tBraid ..).hom_isIso).epic
  rw [interp, interp, ℓ.rk_epic_seq (w.move _ _).hom_epic, ℓ.rk_epic_seq (w.move _ _).hom_epic,
      tailShift, Mor.seq_assoc, Mor.seq_assoc, raₐ% tBraid_nat,
      e.eval.map_seq, ℓ.rk_epic_seq hb, wr_seq]

end LatticeModifications.Bench.Eye.Power
end OAI.NumberTheory.Langlands
