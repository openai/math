module

public import OAI.NumberTheory.Langlands.WD.PureBounds
public import OAI.NumberTheory.Langlands.WD.PureTheory
public import OAI.NumberTheory.Langlands.WD.EndpointCriterion
public import OAI.NumberTheory.Langlands.PositiveCharacter

/-!
# Pure pairs determined by characters; endpoint reconstruction
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open WeilDegree

variable {k W : Type} [Field k] [CharZero k]
  [Group W] [TopologicalSpace W] [WeilDegree W] [IsAlgClosed k]
  {A B : WD k W} {s : Scale k} {w v : ℝ}

variable [PureTheory]

namespace PureFor

theorem iso_iff_ker (h : A.PureFor s w) (h' : B.PureFor s w) :
    A.Iso B ↔ A.ker.Iso B.ker := by
  refine ⟨Iso.ker, fun e => ?_⟩
  have hdual : A.dual.Iso B.dual :=
    (h.dual.iso_iff_coinv h'.dual).mpr
      (A.coinv_dual.trans (e.dual.trans B.coinv_dual.symm))
  exact A.dual_dual.symm.trans (hdual.dual.trans B.dual_dual)

theorem fss_iff_coinv (h : A.PureFor s w) :
    A.Fss ↔ A.coinv.Semisimple :=
  h.split.fss_iff_coinv

theorem iso_fss_iff_char (h : A.PureFor s w) (h' : B.PureFor s w) :
    A.fss.Iso B.fss ↔ A.r.char = B.r.char :=
  (h.fss.iso_iff_r h'.fss).trans (fss_r_iso_iff_char A B)

theorem iso_fss_iff_char_coinv (h : A.PureFor s w) (h' : B.PureFor s w) :
    A.fss.Iso B.fss ↔ A.coinv.char = B.coinv.char := by
  rw [h.fss.iso_iff_coinv h'.fss, coinv_fss, coinv_fss, FRep.fss_iso_iff_char]

theorem iso_fss_iff_char_ker (h : A.PureFor s w) (h' : B.PureFor s w) :
    A.fss.Iso B.fss ↔ A.ker.char = B.ker.char := by
  rw [h.fss.iso_iff_ker h'.fss, ker_fss, ker_fss, FRep.fss_iso_iff_char]

theorem iso_iff_char (h : A.PureFor s w) (h' : B.PureFor s w)
    (ha : A.Fss) (hb : B.Fss) :
    A.Iso B ↔ A.r.char = B.r.char := by
  rw [← h.iso_fss_iff_char h', ha.fss_eq, hb.fss_eq]

theorem iso_iff_char_coinv (h : A.PureFor s w) (h' : B.PureFor s w)
    (ha : A.Fss) (hb : B.Fss) :
    A.Iso B ↔ A.coinv.char = B.coinv.char := by
  rw [← h.iso_fss_iff_char_coinv h', ha.fss_eq, hb.fss_eq]

theorem iso_iff_char_ker (h : A.PureFor s w) (h' : B.PureFor s w)
    (ha : A.Fss) (hb : B.Fss) :
    A.Iso B ↔ A.ker.char = B.ker.char := by
  rw [← h.iso_fss_iff_char_ker h', ha.fss_eq, hb.fss_eq]

theorem iso_iff_char_pos (h : A.PureFor s w) (h' : B.PureFor s w)
    (ha : A.Fss) (hb : B.Fss) :
    A.Iso B ↔ ∀ g, 0 < deg g → A.r.char g = B.r.char g := by
  rw [h.iso_iff_char h' ha hb, FRep.char_eq_iff_pos]

end PureFor

/-- Manifests the equal-weights addendum of P7 prop:adjacent. -/
theorem pureFor_of_filtration
    {n : ℕ} (D : Fin (n + 1) → WD k W) (C : Fin n → WD k W)
    (h0 : (D 0).Iso 0) (he : ∀ i, (D i.castSucc).SES (D i.succ) (C i))
    (h : ∀ i, (C i).PureFor s w) :
    (D (Fin.last n)).PureFor s w := by
  have e := fss_iso_pi D C s (fun _ => w) h0 he h (by intros; linarith)
  rw [← pureFor_fss, e.pureFor_iff, pureFor_pi]
  exact fun i => (h i).fss

variable [EndpointCriterion]

/-- Endpoint reconstruction of an actual pure Frobenius-semisimple pair
(P7 two:d:reconstruct, final conclusion). The traces hypothesis
makes a separate coinvariant spectrum hypothesis redundant. -/
theorem iso_of_endpoints (hp : A.PureFor s w) (hf : A.Fss)
    (hd : A.r.dim ≤ B.r.dim)
    (hk : B.ker.roots (frob W) ≤ A.ker.roots (frob W))
    (hc : B.c2 ≤ A.c2)
    (hb : Module.End.IsSemisimple (B.coinv.ρ (frob W)))
    (htr : ∀ g, 0 < deg g → A.coinv.char g = B.coinv.char g) :
    A.Iso B := by
  have e : B.coinv.roots (frob W) = A.coinv.roots (frob W) :=
    congrFun (FRep.roots_eq_of_char_eq (FRep.char_eq_iff_pos.mpr htr).symm) _
  have hp' := (reconstruct_of_endpoints hp hd e.le hk hc).2.2
  have hss : B.coinv.Semisimple := B.openKer_coinv.semisimple_iff.mpr hb
  exact (hp.iso_iff_coinv hp').mpr ((hf.coinv.iso_iff_char_pos hss).mpr htr)

end OAI.NumberTheory.Langlands.WD
