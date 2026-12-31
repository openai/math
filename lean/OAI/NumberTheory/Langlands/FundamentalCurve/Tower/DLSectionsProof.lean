module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.DLSections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.FocusBuild
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ActiveRegular
public import OAI.NumberTheory.Langlands.FundamentalCurve.AtlasAPI

/-!
# Proof of DLSections
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

omit [B.R.NeutralTensor] in
theorem hasMark [B.Valid] [T.Valid] [HaveAtlas] (M : T.Level) :
    Nonempty (Mark M) := by
  obtain ⟨A,hA,-⟩ := HaveAtlas.valid T
  exact ⟨⟨_,_,_,A.proj_isTape M⟩⟩

theorem dlSections [B.Valid] [T.Valid] [SecondCountableTopology T.K] [LevelSourceAPI] [TapeMap.PhaseAPI] [HaveTiltTrick] [HaveCanSpec] [PersistenceAPI]
    [KernelAPI] [OptimizationAPI] [FiniteTestAPI] [HaveAtlas]
    (d : T.DLStructure) : T.DLSections where
  marks := hasMark
  lens _ _ r _ := r.lens d
  sections {J} _ L y e he := by
    obtain ⟨A⟩ := hasMark (L y)
    obtain ⟨r,hr⟩ := d.active y
    have := d.laws
    have := (d.stages L).attained
    have := he.base
    have : (r.venue L).base.Valid := (r.lens d).base
    have h := lens_focus d he A
    have hd {X} (p : (T.stages L).sys.pred X) :
        (e.F.bundle X).d (e.cut p) = T.d y p.val :=
      (h.d_eq (lens_focus d (r.lens d) A) p).trans ((d.realization r).d_cut _)
    have reg := h.medium.regular
    exact {
      mapped := T.map_valid he.strong he.preserves
      degree := hd
      clear := fun p => by rw [Bundle.Clear, hd, T.d_eq_zero]
      regular := reg
      optimize := by
        intro X a b hab ha w τ
        have eq : e.model.d (X := X) = stageD L y := funext hd
        rw [← eq] at ha ⊢
        obtain ⟨lo,hi,hx⟩ := exists_extremes_map e.model a b w τ reg hab ha
        exact ⟨lo,hi,reflects_extremes _ _ _ _ _ _ _ hx,hx⟩
      forward := fun M => M.valid.forwardLabel he.strong he.preserves
      sections := by
        intro M X w hw p
        have hm := lens_focus d he M
        obtain ⟨q,hq,eq⟩ := hm.realizes hw p
        exact ⟨q,hq,T.d_eq_zero.mp ((hd q).symm.trans (hm.clear hq)),eq⟩
    }

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
