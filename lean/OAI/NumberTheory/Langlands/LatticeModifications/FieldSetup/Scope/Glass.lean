module

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Input
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Pulse.ScenePath
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.LagPrisms
import OAI.NumberTheory.Langlands.Fr.FramedBasic

/-! The lens matrix in ledger coordinates. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open ArithmeticGeometry.Langlands ArithmeticShtukas
open Matrix
local notation "mg" => GeneralLinearGroup.map

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
variable {l : S.Scope p} {P : PlaceTower}
variable (X : P.Lens S.split l.v)
variable (hl : l.τ = P.cast S.split l.v)
include X hl

lemma Bf_v :
    l.Bf = mg X.fr.toRingHom (S.Bv l.v) := by
  let f := X.nr.toRingHom.comp (algebraMap S.E _)
  have h : ∃ f, l.Compatible f := by
    refine ⟨f, fun x => ?_⟩
    rw [hl]
    exact X.theta x
  have e : h.choose = f := by
    ext x
    apply (CpUnram.theta p).injective
    change CpUnram.theta p _ = _
    rw [h.choose_spec x, hl]
    exact (X.theta x).symm
  rw [Bf, dite_eq_left h, e]
  ext
  rfl

lemma Bf_eye : S.lines.eye P l.v = l.Bf := by
  have h : Nonempty (P.Lens S.split l.v) := ⟨X⟩
  rw [Pulse.Lines.eye, dite_eq_left h, Bf_v h.some hl]
  rfl

lemma Wf (hw : S.IsW S.W) (g : MGL S.n (Adele F)) :
    l.Bf * Fr.rat (S.Wp p g) =
      mg X.fr.toRingHom (S.splitW (S.rowsAt l.v g, S.rowsAt l.v g)) * l.Bf := by
  have h : Fr.rat (S.Wp p g) =
      mg X.fr.toRingHom (mg (algebraMap _ _) (S.Wp p g)) := by
    ext i j
    exact (X.fr.commutes (S.Wp p g i j)).symm
  rw [Bf_v X hl, h, ←map_mul, S.Wv _ hw, map_mul]

lemma diag_Wf (hw : S.IsW S.W) (g : MGL S.n (Adele F))
    (ha : ∀ t : AbovePrime F p, MGL.eval t.val.toPlace g ∈ MGL.diag.range) :
    ∃ d, l.Bf * Fr.rat (S.Wp p g) = gdiag d * l.Bf := by
  obtain ⟨d, hd⟩ := S.diag_Wv l.v hw g ha
  rw [S.Wv _ hw, mul_left_inj] at hd
  rw [Wf X hl hw, hd, map_gdiag]
  exact ⟨_, rfl⟩

open scoped Witt.Laurent.PAdic
open Fr

lemma Bf_int (hp : S.Pristine p) (t) :
    IntM t (l.Bf).val ∧ IntM t (l.Bf⁻¹).val := by
  have h : ∀ g : GL S.Main l.v.val.Comp, Whole g → IntM t (mg X.fr.toRingHom g).val := by
    intro g hg i j
    have hle : X.nr (g i j) ∈ unitBall (CpUnram p) := by
      rw [mem_unitBall]
      rw [←dist_zero_right, ←map_zero X.nr, X.iso.dist_eq, dist_zero_right]
      exact hg i j
    let y : unitBall (CpUnram p) := ⟨_, hle⟩
    change IsInt t (CpUnram.toFrame p y)
    rw [←CpUnram.frame_toAinf]
    exact isInt_algebraMap _
  rw [Bf_v X hl, ←map_inv]
  obtain ⟨a,b⟩ := hp.B l.v
  exact ⟨h _ (by simpa using b), h _ (by simpa using a)⟩

omit X hl
variable (l)

/-- Conjugated diagonal factor. -/
def stripes : (S.Main → (FrameC p)ˣ) →* Fr p S.Main :=
  (MulAut.conj l.Bf⁻¹).toMonoidHom.comp gdiag

lemma stripes_eq (x) : l.stripes x = l.Bf⁻¹ * gdiag x * l.Bf := by
  change _ * _ * (l.Bf⁻¹)⁻¹ = _
  rw [inv_inv]

lemma stripes_const (x : (FrameC p)ˣ) :
    l.stripes (fun _ => x) = GeneralLinearGroup.scalar _ x := by
  rw [stripes_eq]
  change _ * GeneralLinearGroup.scalar _ _ * _ = _
  rw [mul_assoc, GeneralLinearGroup.scalar_commute, inv_mul_cancel_left]

variable {l}
include X hl

lemma stripes_int (hp : S.Pristine p) {t x} (h : ∀ i, IsInt t ((x i : (FrameC p)ˣ).val)) :
    IntM t (l.stripes x).val := by
  rw [stripes_eq]
  obtain ⟨a,b⟩ := Bf_int X hl hp t
  refine (b.mul ?_).mul a
  intro i j
  rw [val_gdiag, diagonal_apply]
  split
  · exact h _
  · exact isInt_zero

lemma Wf_stripes (hw : S.IsW S.W) (g : MGL S.n (Adele F))
    (ha : ∀ t : AbovePrime F p, MGL.eval t.val.toPlace g ∈ MGL.diag.range) :
    ∃ x, Fr.rat (S.Wp p g) = l.stripes x := by
  obtain ⟨x,h⟩ := diag_Wf X hl hw g ha
  exact ⟨x, by rw [stripes_eq, mul_assoc, ←h, inv_mul_cancel_left]⟩

lemma Wf_stripes_comm (hw : S.IsW S.W) (g : MGL S.n (Adele F))
    (ha : ∀ t : AbovePrime F p, MGL.eval t.val.toPlace g ∈ MGL.diag.range) (x) :
    Commute (Fr.rat (S.Wp p g)) (l.stripes x) := by
  obtain ⟨y,h⟩ := Wf_stripes X hl hw g ha
  rw [h]
  exact (Commute.all _ _).map l.stripes

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
