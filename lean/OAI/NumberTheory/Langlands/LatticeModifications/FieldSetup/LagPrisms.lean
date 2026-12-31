module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Book
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.Local
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.RepPrisms

/-! Local splitting for ledgers. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup

open Matrix
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] (S : FieldSetup F) (p : Nat.Primes)

variable (v : AbovePrime S.E p)

structure Pristine : Prop where
  unram (v : AbovePrime S.E p) : v.val.ramIdx ℚ = 1
  B (v : AbovePrime S.E p) : Same (S.Bv v) 1
  shear : Same (S.shearP p) 1

open Tori

variable {p}

lemma diag_Wv (hw : S.IsW S.W) (g : MGL S.n (Adele F))
    (ha : ∀ t : AbovePrime F p, MGL.eval t.val.toPlace g ∈ MGL.diag.range) :
    ∃ d, S.Bv v * mg (algebraMap _ _) (S.Wp p g) = gdiag d * S.Bv v := by
  rw [Wv _ _ hw]
  have : ∃ j, S.rowsAt v g = dg j := by
    choose a eq using ha
    refine ⟨fun σ i => Units.map (S.up v σ).toMonoidHom (a (S.down v σ) i), ?_⟩
    funext σ
    rw [rowsAt, ←eq]
    exact map_gdiag (S.up v σ) (a (S.down v σ))
  obtain ⟨j, hj⟩ := this
  rw [hj, splitW_diag]
  exact ⟨_, rfl⟩

variable {S} {J : Type} {B : Finset Nat.Primes} {L : S.Ledger J}

lemma Ledger.OK.book_suited [ReflexLaws] [Fintype J] (h : L.OK B) (hw : S.IsW S.W)
    (hp : ∀ p ∉ B, S.Pristine p) {d} (hs : L.Static d) (j) :
    (L.book d j).Suited B := by
  refine ⟨L.book_valid d hw h hs j, ?_⟩
  intro p hp0 v
  let D := L.book d j
  refine ⟨(hp _ hp0).unram _, ?_⟩
  change S.lines.Splits v (mg (Adele.padic _) (D.twist 1 * _))
  rw [map_one, one_mul]
  change S.lines.Splits v (mg _ (S.absAdele _ _ _))
  rw [S.absWp _ hw]
  have : S.lines.Splits v (S.Wp p L.h) := by
    obtain ⟨a, e⟩ := S.diag_Wv v hw L.h
      (fun t => h.apt _ (t.property.symm ▸ hp0))
    refine ⟨a, ?_⟩
    change Same (S.Bv v * _) _
    rw [e]
    simpa using ((hp _ hp0).B v).mul_left (gdiag a)
  apply this.congr
  simpa using (hp _ hp0).shear.symm.mul_left (S.Wp p L.h)

lemma Ledger.OK.shifted_diag (h : L.OK B) (hp : p ∉ B) (x) (t : AbovePrime F p) :
    MGL.eval t.val.toPlace (L.shifted x) ∈ MGL.diag.range := by
  rw [shifted, motion, map_mul]
  refine mul_mem ?_ (h.apt _ (t.property.symm ▸ hp))
  exact ⟨_, (map_gdiag (Adele.eval t.val.toPlace).toRingHom _).symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup
