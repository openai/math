module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Reed.Temper.ReedIso
import OAI.NumberTheory.Langlands.FundamentalCurve.JetCompare

/-! # Comparing lenses; height translation and naturality comparison engine -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

section

variable {C : Ac.{0}} {R S : Arith} {F : AF C R.B} {H : AF C S.B}

private theorem cutContinuous (m : BasedAddMap F H) {c : ℝ}
    (h : m.ScalesRank c) (X) : Continuous (m.cut (X := X)) := by
  refine (LipschitzWith.of_dist_le_mul (K := ⟨|c|,abs_nonneg c⟩) ?_).continuous
  intro p q
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self c) dist_nonneg)
  have r (p : (F.bundle X).Cut) : rk (m.cut p) = c * rk p := (m.rank_cut p).trans (h _)
  have i (p q : (F.bundle X).Cut) : m.cut (p ⊓ q) = m.cut p ⊓ m.cut q :=
    m.cutHom.app_inf p q
  simp only [dist_eq_rdist, rdist, gap, ← i, r]
  exact le_of_eq (by ring)

end

variable {R : Arith} [R.NeutralTensor] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
  {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {s : Sample P G} {M : Model s.D} {l : t.Label G} {w : ℝ} {f : Profile G}
  {N : Model s.D}


structure Under (l : t.Label G) (w : ℝ) (f : Profile G)
    (q : Reed N t) (k : Flash N (q.val w)) : Prop where
  temper : q.Temper l w f
  rank : k.ScalesRank (t.mult * f.mass)
  aff : ∃ a b, k.Affine a b
  lower {X : R.N} (y : s.D.sub.sys.pred X) (τ : Raise t X) :
    w ≤ τ.v → f.mass < τ.v → τ.On l s y → τ.out q w ≤ k.cut (N.cut y)

variable {r : Reed M t} {q : Reed N t}
  {j : Flash M (r.val w)} {k : Flash N (q.val w)}

theorem Lens.under (h : Lens l w f q k) : Under l w f q k :=
  ⟨h.temper,h.rank,⟨_,_,h.aff⟩, h.lower⟩

theorem Lens.compare [BasedUniqueAPI] {c} (v : Valid s.D c M)
    {g : Profile G} (mass : g.mass = f.mass) (hw : WireClass.all.HasTape t) (hi : t.uses.Infinite)
    (a : Lens l w f r j) (b : Under l w g q k)
    {e} (he : Over M N e)
    (m : BasedTMap M.F N.F) {x y} (aff : m.Affine x y)
    (rank : ∀ X, N.R.rank (m.g X) = M.R.rank X)
    (on : ∀ v, w ≤ v → f.mass < v → ∀ (n : (t.T v).Neutral)
       (y z : s.D.sub.sys.pred n.inN),
       s.D.sub.incl y = l.kernel v f → s.D.sub.incl z = l.kernel v g →
       m.cut (M.cut y) = N.cut z) :
    Nonempty (AI (j.c.seq m.c) (e.c.seq k.c)) := by
  obtain ⟨z,hz⟩ := a.temper.bridge b.temper mass hw hi m on
  let p := j.seq (carry m z)
  let p' := e.toBasedAddMap.seq k
  have rp : p.ScalesRank (t.mult * f.mass) := fun X => (rank _).trans (a.rank _)
  have rp' : p'.ScalesRank (t.mult * f.mass) := fun X =>
    (b.rank _).trans (by rw [mass,e.rank_eq])
  have cmp (X : R.N) (U : (M.F.bundle X).Cut) : p.cut U = p'.cut U := by
    obtain ⟨u,rfl⟩ := v.full U
    have hc : Continuous (M.cut (X := X)) := (isometry_iff_dist_eq.mpr M.emb.dist_app).continuous
    have cls := isClosed_eq ((cutContinuous p rp X).comp hc) ((cutContinuous p' rp' X).comp hc)
    refine cls.closure_subset (closure_mono ?_ (a.attained X (max w f.mass) u))
    rintro y ⟨τ,h,hy,eq⟩
    change p.cut _ = p'.cut _
    obtain ⟨le,lt⟩ := max_lt_iff.mp h
    apply eq_of_le_of_rk_ge
    · rw [BasedAddMap.seq_cut, BasedAddMap.seq_cut, carry_cut, ←eq, hz X τ le.le lt, he]
      exact b.lower y τ le.le (mass.trans_lt lt) hy
    · exact le_of_eq (((p'.rank_cut _).trans (rp' _)).trans ((p.rank_cut _).trans (rp _)).symm)
  obtain ⟨_,_,aff'⟩ := b.aff
  have e1 : e.Affine 1 0 := fun X => by simp [e.deg_eq]
  obtain ⟨i,_⟩ := compare_ai p p' v.generates (seq_continuous a.aff aff a.rank)
    (seq_continuous e1 aff' (r := 1) (by simp [e.rank_eq])) (fun _ => cmp _)
  exact ⟨i⟩

theorem Lamp.cmpOver [BasedUniqueAPI] {c} (v : Valid s.D c M) {i}
    (hw : WireClass.all.HasTape t) (hi : t.uses.Infinite)
    (a : Lamp l s M w f i) (b : Under l w f q k)
    {e} (he : Over M N e) :
    Nonempty (AI (i.c.seq e.c) (e.c.seq k.c)) := by
  obtain ⟨_,_,a,rfl⟩ := a
  have e1 : e.Affine 1 0 := fun X => by simp [e.deg_eq]
  refine a.compare v rfl hw hi b he _ e1 e.rank_eq ?_
  intro u _ _ n y z hy hz
  have eq : y = z := s.D.sub.incl.injective (hy.trans hz.symm)
  rw [he,eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
