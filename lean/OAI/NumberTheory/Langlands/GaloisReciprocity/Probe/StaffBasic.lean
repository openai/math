module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Staff
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.SpotNear
public import OAI.NumberTheory.Langlands.Lines
import OAI.NumberTheory.Langlands.Param.Sp
import OAI.NumberTheory.Langlands.Param.Parts
import OAI.NumberTheory.Langlands.ParamRestriction
import OAI.NumberTheory.Langlands.Param.FactorTwist
import OAI.NumberTheory.Langlands.Param.Unitary
import OAI.NumberTheory.Langlands.Nose

public section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup

section

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W]


omit [WeilDegree W] in
private lemma line_sp {P : Param (W × SU2)} (hd : P.dim = 1) :
    ∃ A : Param W, P = A.sp 0 :=
  ⟨P.multSp 0, by simpa using (P.sum_range_sp_multSp 1 hd.le).symm⟩

omit [WeilDegree W] in
private lemma line_char [ContinuousInv W] {A : Param W} (hd : A.dim = 1) (w) :
    A.char w⁻¹ * A.char w = 1 := by
  simpa using congrArg (fun B : Param W => B.char w) (Param.dual_mul_of_dim_one hd)

private lemma sp_nonzero {A : Param W} (hd : A.dim = 1) (n : ℕ) (w) :
    (A.sp n).weilPart.char w ≠ 0 := by
  rw [Param.weilPart_sp_char]
  exact mul_ne_zero (by exact_mod_cast (SU2.row_pos _ _).ne')
    (right_ne_zero_of_mul_eq_one (line_char hd w))

private lemma unit_line {P : Param (W × SU2)} (hd : P.dim = 1) (hu : P.Unitary) (w) :
    ‖P.weilPart.char w‖ = 1 := by
  have e : P.weilPart.char w = P.char (w, 1) := by
    obtain ⟨A,rfl⟩ := line_sp hd
    rw [Param.weilPart_sp_zero,Param.sp_zero,Param.char_comp]
    rfl
  rw [e]
  have h := line_char hd (w,1)
  rw [hu.char_inv,Complex.conj_mul'] at h
  have h' : ‖P.char (w,1)‖ ^ 2 = 1 := by exact_mod_cast h
  nlinarith [norm_nonneg (P.char (w,1))]

end


variable [PeriodRings]
    {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
    {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {X Y : FRep (QpBar ℓ) (AbsGal F)}
    {z : Spot F} {n : ℕ}
    [LiftAPI K]
    (g : Ground K e ι)
include g

private lemma dim_loc {X} (hx : Cool ι X) (v) : ((aut K e ι X).locFin v).dim = X.dim := by
  simp [Param.locFin,g.dim hx]

lemma Staff.string (h : Staff K e ι z.prime n X) :
    ∃ A : Param (LocalWeil z.v.Comp), A.dim = 1 ∧ (aut K e ι X).locFin z.v = A.sp n := by
  obtain ⟨A,hA⟩ := h.tall z.v rfl
  have hu := dim_loc g h.cool z.v
  rw [hA, Param.dim_sp, h.dim] at hu
  exact ⟨A,by simpa using hu,hA⟩

lemma Staff.simple (h : Staff K e ι z.prime n X) : X.Simple := by
  obtain ⟨A,hd,hA⟩ := h.string g
  have s : ((aut K e ι X).locFin z.v).Simple := by
    rw [hA,Param.simple_sp]
    exact Param.simple_of_dim_one hd
  exact (g.simple h.cool).mp (Param.simple_of_comp _ _ s)

lemma Staff.spectral_ne (h : Staff K e ι z.prime n X) : z.spectral K e ι X ≠ 0 := by
  obtain ⟨A,hd,hA⟩ := h.string g
  rw [Spot.spectral, aRead,hA,h.dim]
  exact div_ne_zero (sp_nonzero hd _ _) (by exact_mod_cast (Nat.succ_ne_zero n))


variable [SatakeAPI K]

lemma Staff.on_line [GeoAPI] {q} (h : Staff K e ι q n X) (hy : Cool ι Y) (hd : Y.dim = 1) :
    Staff K e ι q n (X.tensor Y) where
  cool := h.cool.tensor hy
  tall v hv := by
    obtain ⟨A,hA⟩ := h.tall v hv
    obtain ⟨B,hB⟩ := line_sp ((dim_loc g hy v).trans hd)
    have m : ((aut K e ι X) * (aut K e ι Y)).locFin v = _ := Param.comp_mul _ _ _
    unfold Param.locFin at hA hB
    exact ⟨B * A, by rw [g.tensor h.cool hy,m,hA,hB,mul_comm,Param.sp_zero_mul_sp]⟩
  dim := by simp [hd,h.dim]

lemma phase_line [Lines K] (hne : z.prime.val ≠ ℓ) (hx : Cool ι X) (hd : X.dim = 1) :
    z.geo ι X = z.spectral K e ι X ∧ ‖z.spectral K e ι X‖ = 1 := by
  have h := Lines.of_line (K := K) e hd hx.geom hx.wt
  rw [Spot.geo,Spot.spectral,gRead,aRead,hd,Nat.cast_one,div_one,div_one]
  exact ⟨(h.weilTrace z.v hne z.w z.neg).symm,
    unit_line ((dim_loc g hx z.v).trans hd) ((g.unitary hx).comp _) _⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
