module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Passage.Echo
public import OAI.NumberTheory.Langlands.FundamentalCurve.RunnerAPI.RenewalRunnerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExistAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.DiagonalAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SmallLimit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Coherent
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bridge.Mor

/-! Runner with two fixed echoes -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Renewal

open ArithmeticIntersections Arith ED Cardinal
open scoped Ac

variable {R : Arith}

private theorem fix {I : Type} {U : UFrame I} {T : Arith}
    {f : Map R T} {θ} (ret : ReturnFilter f θ)
    (g : R.Isogeny) :
    ∀ᶠ r in ret.l, ∀ {p : Passage U (fun _ => R) R},
      Diagonal p (f.seq r.toMap) → p.IsogenyEcho (fun _ => g) g := by
  filter_upwards [ret.isoC g.src.obj, ret.isoC g.tgt.obj, ret.naturalC g.f]
    with r a d eq p h
  let j := f.seq r.toMap
  let x : IsoA (j.bundle g.src).obj g.src.obj := a.iso
  let y : IsoA (j.bundle g.tgt).obj g.tgt.obj := d.iso
  have e : j.c.map g.f ≫ₐ y.hom = x.hom ≫ₐ g.f := eq
  refine ⟨(h.bridge _).via x, (h.bridge _).via y, ?_⟩
  rw [Bridge.via_mor, h.mor, e, ← Mor.seq_assoc, x.inv_hom, Mor.aid_seq]


public theorem echoReturn [RunnerAPI] [LimitsAPI] [DiagonalAPI]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsCompactLie G]
    {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {l : t.Label G} {m : PrimeMotion P G} {s : Scalar R}
    (h : l.RunSetup m) (hs : s.Valid) (ec : ∃ Λ, R.EC Λ)
    (g₁ g₂ : R.Isogeny) :
    ∃ (p : Passage UFrame.omega (fun _ => R) R) (f : Map R R),
      Runner p f l m l m ∧
      p.IsogenyEcho (fun _ => g₁) g₁ ∧ p.IsogenyEcho (fun _ => g₂) g₂ := by
  have := h.arith
  obtain ⟨_,ec⟩ := ec
  obtain ⟨_,_,_,_,_,_,_,_,⟨d⟩,⟨ret⟩⟩ :=
    ec.smallLimit UFrame.omega
      (mk_le_aleph0.trans_lt (aleph0_lt_continuum.trans ec.large.cof_gt))
  have rr := RunnerAPI.back h hs d ec.large.cof_gt ret (reg_of_coherent R)
  obtain ⟨_,r,e₁,e₂⟩ := (rr.and ((fix (U := UFrame.omega) ret g₁).and
    (fix (U := UFrame.omega) ret g₂))).exists
  obtain ⟨di⟩ := r.diag
  exact ⟨_,_,r.toRunner,e₁ di,e₂ di⟩
