module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Perform
public import OAI.NumberTheory.Transcendence.MixedTate.MT.PathCell
public import OAI.NumberTheory.Transcendence.MixedTate.MT.Base
public import OAI.NumberTheory.Transcendence.Curves.Cobar.ArchSpec
import OAI.NumberTheory.Transcendence.Curves.PeriodBasic
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.ConjBridge
import OAI.NumberTheory.Transcendence.Groups.RSys.Generated

/-!
# Path motifs

Actual paths supply path richness. And conversely, once we have
generation by paths we can conclude containment in the curve period field.
We also treat complex conjugation directly on systems (not via paths).
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open PathSpan Curves MumfordTate Groups DAgm

variable {k : Type} [Field k]

abbrev pathObj (c : Config k) (n : ℕ) : DAgm k :=
  (Q k).obj (Cobar.path (poleSec c.p c.src c.src_ne) (poleSec c.p c.tgt c.tgt_ne) n)

lemma path_ok (c : Config k) (n : ℕ) : IsMT (pathObj c n) :=
  isMT_pole ..

variable (s : k →+* ℂ)

lemma systems_path (h : ArchPathRealization)
    (c : Config k) (n : ℕ) (P) (r : IsPathMatrix (c.poles s) (c.source s) (c.target s) n P) :
    Systems s P.toSys := by
  obtain ⟨_, a⟩ := h ⟨s⟩ c.p c.src c.tgt c.src_ne c.tgt_ne n
  obtain ⟨f, _, e⟩ := a s P r
  exact .of ⟨_, path_ok c n, f, e.symm⟩

variable [CharZero k] [Algebra.IsAlgebraic ℚ k]

lemma perform_rich [Instruments] (h : ArchPathRealization) :
    (perform s).PathRich := by
  intro P c n
  obtain ⟨d, a⟩ := h ⟨s⟩ c.p c.src c.tgt c.src_ne c.tgt_ne n
  choose f e p using fun t => a t _ (P.isPathMatrix c n t)
  let x : Pack (pathObj c n).stripped 0 :=
    ⟨.of _, f, fun t u => (e t).trans (e u).symm⟩
  exact ⟨_, isMT_iff.mp (path_ok c n), ⟨(Arch.cellIso 0 x (Iso.refl _) ≪≫ Folio.congr p).symm⟩⟩

lemma systems_min [ArchTheory] {p : RSys.Pred qbar HT} (c : p.TensorClosed)
    (h : ∀ M : DAgm k, Heart (Qpos k) M → p ((Arch.H 0 M).sys s)) :
    Systems s ≤ p := by
  refine RSys.Pred.generate_le ?_ c
  rintro _ _ _ _ ⟨_, x, r, rfl⟩
  exact c.iso (h _ (isMT_iff.mp x)) (Pack.single_iso (Arch.pack ..) (Iso.refl _) r)

lemma systems_period [ArchTheory] (F : IntermediateField qbar ℂ)
    (h : ∀ M : DAgm k, Heart (Qpos k) M → matrixField qbar ((Arch.H 0 M).sys s).P ≤ F) :
    (Systems s).periodField ≤ F :=
  RSys.Pred.periodField_le_iff.mpr (fun _ _ _ _ =>
    systems_min s (RSys.tensorClosed_matrixField_le F) h _ _ _ _)

lemma systems_curve [Instruments] [CurveTopo] [IteratedComparison] (g : (perform s).Generated) :
    (Systems s).periodField ≤ Curves.periodField := by
  refine systems_period s _ (fun _ x => g _ (RSys.tensorClosed_matrixField_le _) ?_ ?_ x)
  · rw [matrixField_le_iff]
    rintro ⟨⟩ ⟨⟩
    exact log_mem_periodField (z:=tatePeriod) (by rw [tatePeriod, Complex.exp_two_pi_mul_I]; exact qbar.one_mem)
  · intro c n P hp
    exact matrixField_le_iff.mpr (IsPathMatrix.period hp (fun i => Folio.emb_mem s (c.p i))
      (Folio.emb_mem s c.src) (Folio.emb_mem s c.tgt))

end OAI.NumberTheory.Transcendence.MixedTate.MT
namespace OAI.NumberTheory.Transcendence.MixedTate
open MT PathSpan Curves MumfordTate Groups DAgm

theorem MTPaths.assemblyStep [FreeLine] (h : ArchPathRealization) : MTPaths := by
  intro _ _ _ _ _ _ hp hx hy
  refine pred_pathMatrix_tangent tensorClosed_isMixedTate ?_ hp hx hy
  intro α _ _ p x y hp hx hy dx dy ne n
  let c : Config qbar :=
    { α := α
      p := ⟨fun i => ⟨p i, hp i⟩, fun _ _ e => p.injective (congrArg Subtype.val e)⟩
      src := ⟨x.1, hx.1⟩
      tgt := ⟨y.1, hy.1⟩
      src_ne i e := (mem_poleDomain ..).mp dx i (congrArg Subtype.val e)
      tgt_ne i e := (mem_poleDomain ..).mp dy i (congrArg Subtype.val e)
      ne e := ne (congrArg Subtype.val e) }
  exact systems_path (algebraMap qbar ℂ) h c n _ (pathMatrix_isPathMatrix dx dy n)

open RSys

private theorem bridge_period [ArchTheory]
    {s t : qbar →+* ℂ} (e : Complex.conjAe.toRingEquiv.toRingHom.comp s = t)
    {X : Cell (SchFT qbar)} {n : Type} [Fintype n] [DecidableEq n]
    (a : X.Frames s 0 n) (b : X.Frames t 0 n) (d : a.d = b.d)
    {F : IntermediateField qbar ℂ} (hb : matrixField qbar b.hsys.dual.P ≤ F) :
    matrixField qbar (twist Complex.conjAe.toRingEquiv a.period) ≤ F := by
  rw [dual_P, matrixField_glDual] at hb
  rw [← mul_inv_cancel_left b.period (twist _ _)]
  refine matrixField_mul_le hb (matrixField_le_iff.mpr ?_)
  intro i j
  change (b.period⁻¹ * twist Complex.conjAe.toRingEquiv a.period).val i j ∈ F
  rw [a.conj_bridge b (conj_pt e) d, Matrix.map_apply, eq_ratCast]
  simp

theorem MTConj.assemblyStep [ArchTheory] [BettiDescent] : MTConj := by
  let F := IsMixedTate.periodField
  let s := algebraMap qbar ℂ
  let σ := Complex.conjAe.toRingEquiv
  let t := σ.toRingHom.comp s
  let G : IntermediateField qbar ℂ :=
    { F.toSubfield.comap σ.toRingHom with
      algebraMap_mem' := fun x => F.algebraMap_mem ⟨_, Folio.emb_mem t x⟩ }
  suffices (Systems s).periodField ≤ G from fun _ h => this h
  let u : qbar →+* qbar := t.codRestrict qbar (Folio.emb_mem t)
  have sub : Systems t ≤ IsMixedTate :=
    Arch.systems_le (show s.comp u = t from rfl)
  apply systems_period
  intro M x
  let a := Arch.frames 0 M s
  let b := Arch.frames 0 M t
  have hb : IsMixedTate b.hsys.dual :=
    sub _ _ _ _ (.of ⟨M, isMT_iff.mpr x, b, rfl⟩)
  change matrixField qbar (glDual a.period) ≤ G
  rw [matrixField_glDual, matrixField_le_iff]
  suffices matrixField qbar (twist σ a.period) ≤ F from fun i j => (matrixField_le_iff.mp this i j : _ ∈ F)
  exact bridge_period rfl a b ((Arch.pack ..).common ..) (Pred.matrixField_le_periodField hb)

end OAI.NumberTheory.Transcendence.MixedTate
