module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Sundial
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Matchlight
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.ReedSend
import OAI.NumberTheory.Langlands.ArithmeticIntersections.SampleOptimization
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction
import OAI.NumberTheory.Langlands.Profile.Translate

/-! # Slot transform facts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {s : Sample P G} {M : Model s.D} {l : t.Label G} {w : ℝ} {f : Profile G}

variable [BasedUniqueAPI]

theorem Lamp.linear {i} (h : Lamp l s M w f i) {c} (v : Valid s.D c M)
    (a : Mor (tUnit R.N) (tUnit R.N)) (X) :
    i.c.map (scale M a X) = scale M a (i.c X) := by
  obtain ⟨r,j,_,rfl⟩ := h
  let b : AT j.c j.c := ⟨fun Y => j.c.map (scale M a Y),
    fun g => by rw [← AF.map_seq, ← AF.map_seq]; exact congrArg _ (tScalar_nat _ _).symm⟩
  let d : AT j.c j.c := ⟨fun Y => scale M a (j.c Y), fun g => (tScalar_nat _ _).symm⟩
  refine congrArg (fun e => AT.app e X) (show b = d from ?_)
  apply BasedUniqueAPI.at_ext j.toAddMap j.toAddMap v.generates
  intro Y
  apply (j.ciso Y).hom_monic.cancel.mp
  have n : j.c.map (M.R.obj.map (M.F.map (tScalar a Y))) ≫ₐ (j.ciso Y).hom =
      (j.ciso Y).hom ≫ₐ (M.R.obj.map (M.F.map (tScalar a Y)) ▷ₐ (r.val w).obj) :=
    j.iso.natural (tScalar a Y)
  rw [M.F.map_tScalar] at n

  refine n.trans (Eq.trans ?_ (tScalar_nat _ _).symm)
  exact congrArg ((j.ciso Y).hom ≫ₐ ·)
    (tScalar_tensor_left (C := M.R.C) (M.F.mapUnit a) (M.F.bundle Y).obj (r.val w).obj).symm

variable [BasedLifts] [BasedTestAPI] [Resolutions] [KernelAPI] [OptimizationAPI]
  [TransformAPI] [T2Space G] [SecondCountableTopology G]

theorem facts (e : SlotEstimates l s) : Facts l s := by
  have hw := e.setup.hasTape
  have hi := e.valid.infinite
  have opt := e.setup.good.optimizerLaws
  have sec := e.setup.good.sectionLaws
  have h {c w f} (hc : c = true → R.FormComplete) (ok : l.SlotOK w f) :
      Lamp l s (stage s c) w f (phi l s c w f) :=
    actual (TransformAPI.facts e.setup c hc) ok (s.D.sub.horiz_valid c hc)
      e (fun p => opt.D_mem p) sec
  have v : Valid s.D false (stage s false) := valid_horiz (by simp)
  refine ⟨valid_horiz, exists_over, h, ?_, (fun valid _ a => a.linear valid), ?_, ?_⟩
  · intro M c w f valid ok
    obtain ⟨_,he⟩ := exists_over v valid (by simp)
    exact (h (by simp) ok).prolong v valid he
  · intro M N c d e w f i j v _ he _ a b
    obtain ⟨_,_,b,rfl⟩ := b
    exact a.cmpOver v hw hi b.under he
  · intro M c w f i j z v _ a b
    obtain ⟨_,J,a,rfl⟩ := a
    obtain ⟨_,K,b,rfl⟩ := b
    obtain ⟨lifted,_,_,aff⟩ := v.translated opt.D_scales z

    have hid : Over M M (BasedMap.id M.F) := fun _ _ => BasedAddMap.id_cut M.F.toAF _
    refine a.compare v (Profile.mass_right ..) hw hi b.under hid _ aff (v.rank opt.D_scales z) ?_
    intro u _ lt n y y' hy hy'
    rw [lifted]
    congr 1
    apply s.D.sub.incl.injective
    rw [← s.D.eval_incl, opt.D_eval, hy, hy']
    exact sec.act_ker (f.mass_nonneg.trans lt.le) f z

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
