module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.Tie
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Swatch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock.LockSecant
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Relay
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke.CodeSpool
import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Yoke.YokeSecant
import OAI.NumberTheory.Langlands.WireSys.Emb.Factor
import OAI.NumberTheory.Langlands.FundamentalCurve.Diag.Gauze.Descend
import OAI.NumberTheory.Langlands.FundamentalCurve.Diag.Ribbon

/-!
# Quilting at the diagonal layer

Adapting FoldQuilt. Spaced secants at pure times centralize the diagonal,
so we get exact preservation upstairs in UL of R.unary. This gives
*R-level* Swatch approximations at a spaced sequence.
Spools come from the L level by descent through averaging with
an extra spectator.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock

open WireSys

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L R : T.Lock)
  {X : B.R.N}

open LatticeModifications.Slot

variable [HaveDiagLength] [B.Valid] [T.Valid] [SecondCountableTopology T.K] [T.ProductLaws]

open scoped Ac
open Filter

variable [RankQuotients.{0}] [T.SecantLaws]

/-- A secant at neutral offsets, through R level. -/
theorem farFold_secant {I : Type} {U : UFrame I} {S : WireSys B.R.N}
    (Q : UL U (fun _ => R.unary) S)
    (r : I → T.Z) (hr : ∀ n, R.NeutralOffset (r n))
    (ht : Tendsto (fun n => (r n).1.toAdd) U.f atTop) :
    ∃ d : (L.FarWire R).Emb S, ∀ {X} (x : (L.FarWire R).pred X),
      d x = Q.cls fun n => (L.farFold R (r n) (hr n)).sp x := by
  obtain ⟨V, ⟨Qv⟩⟩ := (bdd_const U L.unary).exists_ul
  obtain ⟨W, ⟨Qw⟩⟩ := (bdd_const U T.unary).exists_ul
  obtain ⟨e, he⟩ := farYoke.folded_secant Qv r ht
  let f := (Qv.mapEmb Qw (fun _ => L.unarySub.incl)).comp (e.comp (L.farEmb R))
  let g := Q.mapEmb Qw (fun _ => R.unarySub.incl)
  have h {X} (x : (L.FarWire R).pred X) :
      g (Q.cls fun n => (L.farFold R (r n) (hr n)).sp x) = f x := by
    simp only [f, g, Emb.comp_app, he, UL.mapEmb_cls, incl_farFold]
  have le : f.range ≤ g.range :=
    Emb.range_le_iff.mpr fun x => ⟨_, h x⟩
  refine ⟨f.liftThrough g le, fun x => g.injective ?_⟩
  rw [Emb.app_liftThrough, h]

variable {Y : B.R.N}

private theorem farFold_spaced {x : (L.FarWire R).pred (X ⊗ₒ Y)} (hx : Swatch x)
    (ε : ℝ) (he : 0 < ε) :
    ∃ r : ℕ → T.Z, Spaced r ∧ ∃ hr : ∀ n, R.NeutralOffset (r n),
      ∀ i, ∃ y, Swatch y ∧ dist y ((L.farFold R (r i) (hr i)).sp x) ≤ ε := by
  let z (n : ℕ) : T.Z := (Multiplicative.ofAdd (n*2), 1)
  have hz (n) : R.NeutralOffset (z n) := by
    intro k _; ext <;> simp [z]
  obtain ⟨S, ⟨Q⟩⟩ := (bdd_const UFrame.omega R.unary).exists_ul
  have ht : Tendsto (fun n => (z n).1.toAdd) UFrame.omega.f atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (by norm_num : (0 : ℝ) < 2)).mono_left
      UFrame.omega_le_atTop
  obtain ⟨e, eq⟩ := L.farFold_secant R Q z hz ht
  obtain ⟨a, ha, sw⟩ := (hx.emb e).ul Q
  have freq : ∃ᶠ n in atTop, dist (a n) ((L.farFold R (z n) (hz n)).sp x) ≤ ε := by
    have ev := (Q.eq_iff.mp (ha.trans (eq x))).eventually (ge_mem_nhds he)
    exact ev.frequently.filter_mono UFrame.omega_le_atTop
  obtain ⟨f, hf, near⟩ := extraction_of_frequently_atTop freq
  refine ⟨z ∘ f, ?_, fun i => hz _, fun i => ⟨a (f i), sw _, near i⟩⟩
  intro i j hij
  change 2 ≤ |(f i : ℝ)*2 - f j*2|
  rcases lt_or_gt_of_ne hij with hij | hij
  · have : (f i : ℝ) + 1 ≤ f j := by exact_mod_cast hf hij
    exact le_trans (by linarith) (neg_le_abs _)
  · have : (f j : ℝ) + 1 ≤ f i := by exact_mod_cast hf hij
    exact le_trans (by linarith) (le_abs_self _)

variable (A : T.Atlas) [A.Valid]
include A

omit [RankQuotients.{0}] [T.SecantLaws] in
private lemma farFold_spool (x : (L.FarWire R).pred X) (ε : ℝ) (he : 0 < ε)
    (z : T.Z) (hz : R.NeutralOffset z) {r} (sp : Spaced r)
    (hr : ∀ i, R.NeutralOffset (r i)) :
    Nonempty (Spool ((L.farFold R z hz).sp x)
      (fun i => (L.farFold R (r i) (hr i)).sp x) ε) := by
  have : T.unary.Attained := (T.axis ()).attained (by
    intro X p _
    exact T.axis_surjective () p)
  have : T.unary.Independent := (T.axis ()).independent
  have : CompactSpace R.H := isCompact_iff_compactSpace.mp R.closed.isCompact
  obtain ⟨V, ⟨P⟩⟩ := Diag.ribbon A
  obtain ⟨Q⟩ := P.restrict_closed R.H R.closed
  obtain ⟨s⟩ := farYoke.has_spool A (L.farEmb R x) ε he z sp
  refine Q.descend_spool ?_ L.unarySub.incl R.unarySub.incl ?_ s _ _
    (L.incl_farFold R z hz x) (fun i => L.incl_farFold R _ (hr i) x)
  · intro X p
    apply (T.axis ()).isometry.isEmbedding.continuous_iff.mpr
    change Continuous fun g : R.H => T.axis () (T.D.action.act (1, g) p)
    simp_rw [← T.actAt_axis]
    exact (T.continuous_actAt ..).comp (continuous_const.prodMk continuous_subtype_val)
  · intro X p
    exact ⟨by rintro ⟨u, rfl⟩ g; exact u.property g g.property,
      fun h => ⟨⟨_, fun g hg => h ⟨g, hg⟩⟩, rfl⟩⟩

theorem farFold_repeats (z : T.Z) (hz : R.NeutralOffset z)
    {x : (L.FarWire R).pred (X ⊗ₒ Y)} (hx : Swatch x) :
    Quilted ((L.farFold R z hz).sp x) := by
  intro ε he
  have he' : 0 < ε / 11 := by positivity
  obtain ⟨r, sp, hr, near⟩ := L.farFold_spaced R hx _ he'
  obtain ⟨s⟩ := L.farFold_spool R A x _ he' z hz sp hr
  exact (show 11 * (ε/11) = ε by ring) ▸ s.weave he'.le
    (fun i => by rw [Spec.rk_sp, Spec.rk_sp]) near

/-- A Swatch in the diagonal layer specializes at offset 1 to a
quilted cut at R level. No openness assumption is needed. -/
theorem farTie_repeats {x : (L.FarWire R).pred (X ⊗ₒ Y)} (hx : Swatch x) :
    Quilted ((L.farTie R).sp x) :=
  L.farFold_repeats R A _ _ hx

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Lock
