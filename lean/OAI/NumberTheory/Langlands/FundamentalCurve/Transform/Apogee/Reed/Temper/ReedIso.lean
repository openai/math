module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Swivel
import OAI.NumberTheory.Langlands.FundamentalCurve.Recipe
import OAI.NumberTheory.Langlands.ColumnLift
import OAI.NumberTheory.Langlands.LiftBroad
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.SubSat
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.BasedCovers
import OAI.NumberTheory.Langlands.Profile.Mass

/-! # Reed comparison -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {s : Sample P G} {M : Model s.D} {l : t.Label G} {w : ℝ} {f : Profile G}
  {N : Model s.D}

namespace Reed


variable {r : Reed M t} {q : Reed N t} {g : Profile G}

theorem Temper.bridge (a : r.Temper l w f) (b : q.Temper l w g)
    (mass : g.mass = f.mass) (hw : WireClass.all.HasTape t) (hi : t.uses.Infinite)
    (m : BasedTMap M.F N.F)
    (on : ∀ v, w ≤ v → f.mass < v → ∀ (n : (t.T v).Neutral)
       (y z : s.D.sub.sys.pred n.inN),
       s.D.sub.incl y = l.kernel v f → s.D.sub.incl z = l.kernel v g →
       m.cut (M.cut y) = N.cut z) :
    ∃ x : m.Plate (r.val w) (q.val w), ∀ (X : R.N) (τ : Raise t X),
      w ≤ τ.v → f.mass < τ.v → ((m.frame X).tensor x).cut (τ.out r w) = τ.out q w := by
  let u := Set.Ici w
  let v : Set ℝ := {z | w ≤ z ∧ f.mass < z}
  have nn {z} (hz : z ∈ v) : (t.T z).Neutral := hw (f.mass_nonneg.trans hz.2.le)
  have up {z z'} (hz : z ∈ v) (hz' : z ≤ z') : z' ∈ v :=
    ⟨hz.1.trans hz', hz.2.trans_le hz'⟩
  have cofinal : ∀ z ∈ u, ∃ z' ∈ v, z ≤ z' := by
    intro z hz
    obtain ⟨y,hy⟩ := exists_gt (max z f.mass)
    obtain ⟨hy,hy'⟩ := max_lt_iff.mp hy
    exact ⟨y,⟨le_trans hz hy.le, hy'⟩,hy.le⟩
  have mz {z} (hz : z ∈ v) : g.mass < z := mass.trans_lt hz.2
  choose! i hai using fun z (hz : z ∈ v) =>
    m.covers_quotient (a.epi hz.1 hz.2 (nn hz)) (b.epi hz.1 (mz hz) (nn hz)) (by
      obtain ⟨y,iy,ky⟩ := a.kernel hz.1 hz.2 (nn hz)
      obtain ⟨y',iy',ky'⟩ := b.kernel hz.1 (mz hz) (nn hz)
      have h := m.isSat_sub (Bundle.isSat_ker _ (r.val z) (r.ev z (nn hz)))
      rw [ky, on z hz.1 hz.2 _ _ _ iy iy', ← ky'] at h
      rw [← h.sat_eq, Bundle.sat_ker])
  let A := r.column.map m.c
  let B := q.column
  have ra : A.Regular t.uses u := a.col.map m.exactC
  have nat : A.Natural B t.uses v i := by
    refine ⟨?_⟩
    intro p y z hp hy le
    have hz := up hy le
    suffices m.c.Covers (i y) (i z) (r.rad p y z) (q.rad p y z) from this.eq.symm
    refine AF.Covers.of_pre ?_ (hai y hy) (b.epi hy.1 (mz hy) _)
    rw [a.eval_rad hp hy.1 le hy.2 _ (nn hz), b.eval_rad hp hy.1 le (mz hy) _ (nn hz)]
    exact (m.covers_wire _).seq (hai z hz)
  obtain ⟨p,hp⟩ := hi.nonempty
  obtain ⟨p',hp',une⟩ := hi.exists_notMem_finset {p}
  have d : p ≠ p' := by simpa [eq_comm] using une
  obtain ⟨j,hj,e⟩ := b.col.extend ra.toLaws (fun _ _ h k => le_trans (show w ≤ _ from h) k)
    hp hp' d (fun _ h => h.1) cofinal nat
  have iso (y) (hy : y ∈ u) : (j y).IsIso := by
    obtain ⟨z,hz,le⟩ := cofinal y hy
    have hv := up hz (show z ≤ z+z-y by linarith)
    exact hj.isIso ra b.col hp hp' d hy le hz.1 (by rw [e z hz]; exact (hai _ hz).tgt)
      (by rw [e _ hv]; exact (hai _ hv).tgt.monic)
  let x (y) (hy : y ∈ u) : m.Plate (r.val y) (q.val y) := ⟨(iso y hy).iso⟩
  refine ⟨x w (le_refl w), ?_⟩
  intro X τ le hz
  refine extractGrade_cut m _ (y := x _ le) ?_ (hj.rad τ.used (le_refl w) le).symm
  change _ ≫ₐ j τ.v = _
  rw [e _ ⟨le,hz⟩]
  exact (hai _ ⟨le,hz⟩).eq

end Reed

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
