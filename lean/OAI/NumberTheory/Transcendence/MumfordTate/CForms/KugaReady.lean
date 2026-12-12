module

public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaBridge
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.KugaAnalytic
public import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ArchProjective
public import OAI.NumberTheory.Transcendence.MumfordTate.CForms.EichlerTransport

/-!
# Kuga–Sato and Hodge theory

Extraction from Hodge filtration gives a canonical representative
for the highest Hodge classes. On global algebraic forms this is
the ordinary forms comparison. Injectivity on the same piece
for restriction to the open follows readily since the open is dense.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga

open Groups Matrix

theorem EichlerInput.assemblyStep (h : Eichler.TransportAll) :
    EichlerInput := h

def RealJump : Prop :=
  ∀ {ι : Type} [DecidableEq ι] [Fintype ι] (X : RSys ⊥ HT ι),
    ArchGeometric ⊥ X → IsRationalPoint ℚ (X.jump kappa)

/-- Readiness for realizations with the usual Hodge slot. -/
def ReadyKit : Prop :=
  RealJump → ∀ R : Rule, (∀ t, R.slot (.hod t) = FrameOp.hod t) → Ready R

namespace Space

open Detector Geo MixedTate.Elliptic

variable {M n : ℕ} {T : KSModel M}
  (S : Space T n) {ι : Type} [DecidableEq ι] [Fintype ι] (r : S.Frames ι)
  {R : Rule} (hR : ∀ t, R.slot (.hod t) = FrameOp.hod t)

include hR

lemma slot_hod (t) : (R.obj r).T (.hod t) = (r.arch ⊥).T t := by
  rw [FrameRule.obj_T, hR]
  rfl

lemma tall_iff_piece (v) :
    S.Tall r R v ↔ v ∈ (r.arch ⊥).hodgePiece id (middle n, 0) := by
  rw [Tall, RSys.mem_hodgePiece]
  refine forall_congr' fun t => ?_
  rw [S.slot_hod r hR, id_eq, hodgeChar_apply, zpow_zero, mul_one]
  rfl

variable [Mixed] [FrameMixed]

lemma tall_iff (v) :
    S.Tall r R v ↔ r.B v ∈ S.cell.F (algebraMap ℚ ℂ) (middle n) (middle n) := by
  rw [S.tall_iff_piece r hR, r.arch_piece_top, Cell.Frames.mem_F]

lemma pureWeight : (R.obj r).PureWeight RI.hod (middle n) := by
  intro z
  rw [S.slot_hod r hR]
  exact r.arch_pure ⊥ z

lemma reality (j : RealJump) : S.Reality r R where
  rat := by
    have h := j _ ((archRule ⊥).geometric_rat r)
    rw [RSys.jump, FrameRule.obj_P] at h ⊢
    exact h
  anti v ht t := by
    have hw := (S.tall_iff_piece r hR v).mp ht
    rw [S.slot_hod r hR]
    have ha : star v ∈ (r.arch ⊥).hodgePiece id ((middle n,0) : ℤ × ℤ).swap := by
      rw [← r.arch_piece_conj, mem_conjSub, star_star]
      exact hw
    have e := RSys.mem_hodgePiece.mp ha t
    rw [hodgeChar_apply, Prod.swap_prod_mk, zpow_zero, one_mul] at e
    rw [show twist kappa v = star v from rfl]
    dsimp only [id_eq, middle] at e
    rw [zpow_natCast] at e
    exact e

open AlgebraicGeometry

variable [Extraction]

local notation "sQ" => algebraMap ℚ ℂ

lemma kernel_tall (v) (hv : S.Tall r R v) (h : S.openB r v = 0) : v = 0 := by
  let x : S.cell.F sQ (middle n) (middle n) := ⟨_, (S.tall_iff r hR _).mp hv⟩
  suffices hx : x = 0 from r.bijective_B.injective
    ((congrArg Subtype.val hx).trans (map_zero r.B).symm)
  have := IsProjective.isQuasiProjective S.X.π
  apply S.X.injective_extractB sQ
  apply S.res_injective
  rw [map_zero, map_zero]
  erw [res, SFT.pull_extractB sQ S.j]
  rw [← map_zero ((T.kuga n).extractB sQ (middle n))]
  exact congrArg _ (Subtype.ext h)

lemma exists_reader : Nonempty (S.Reader r R S.extract) := by
  have := IsProjective.isQuasiProjective S.X.π
  obtain ⟨f, hf⟩ := LinearMap.exists_extend (S.X.extractB sQ (middle n))
  have e (z) (hz : z ∈ S.cell.F sQ (middle n) (middle n)) :
      f z = S.X.extractB sQ (middle n) ⟨z,hz⟩ :=
    DFunLike.congr_fun hf ⟨z,hz⟩
  refine ⟨⟨f ∘ₗ r.B, ?_, ?_⟩⟩
  · intro v hv
    rw [LinearMap.comp_apply, e _ ((S.tall_iff r hR _).mp hv), SFT.integralClass_extractB]
    rfl
  · intro s v hv
    rw [S.tall_iff r hR, LinearMap.comp_apply]
    have hx : r.B v = S.cell.period sQ (middle n) (sheetClass S.X _ s) := by
      rw [← r.D_period, ← r.D_repr]
      exact congrArg _ (funext hv)
    have hl := S.X.extendsLog_of_projective sQ s.val
    erw [hx, e _ (hl.period_mem_F sQ)]
    exact ⟨hl.period_mem_F sQ, hl.extractB sQ⟩

end Space

theorem ReadyKit.assemblyStep
    [Geo.Mixed] [FrameMixed] [Geo.Extraction]
    (h : Detector.Tate.HasAnnulusTests) :
    ReadyKit := by
  intro j R hR n M T S ι _ _ r
  exact ⟨S.pureWeight r hR, S.reality r hR j, S.kernel_tall r hR,
    S.extract, S.exists_reader r hR, Space.extract_testData h⟩

end OAI.NumberTheory.Transcendence.MumfordTate.CForms.Kuga
