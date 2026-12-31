module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.RaiseMap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Matchlight
import OAI.NumberTheory.Langlands.Profile.Mass
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-! # Slot transform square for a strong extension -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee

open ArithmeticIntersections Arith Extension
open scoped Ac

variable {R S : Arith} [Ambient R] [Ambient S] {P : PrimePlaces R} {Q : PrimePlaces S}
  {L : ℝ} {t : Tape P L} {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsTopologicalGroup G] [CompactSpace G]
  {l : t.Label G} {s : Sample P G} {s' : Sample Q G}
  {g : Map R S} {hs : g.Strong} (car : hs.wireEmb.Carries s.D s'.D)
  {N : Model s'.D}

theorem mapped (hs : g.Strong) (v) (n : (t.T v).Neutral) :
    ((t.map g Q).T v).Neutral := by
  exact S.neutral_ofN (hs.neutral n.inN)

/-- Use the same slot column on the pulled-back model. -/
def Reed.pull (q : Reed N (t.map g Q)) : Reed (pullModel car N) t where
  val := q.val
  rad := q.rad
  ev v n := q.ev v (mapped hs v n)

variable (q : Reed N (t.map g Q)) {w : ℝ}

@[implicit_reducible]
def Flash.pull (k : Flash N (q.val w)) :
    Flash (pullModel car N) ((q.pull car).val w) :=
  k.restrict hs.neutral.toAF


omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G] in
theorem Raise.out_pull (w : ℝ) {X} (τ : Raise t X) :
    τ.out (q.pull car) w = (τ.map Q hs).out q w := by
  unfold Raise.out
  dsimp only
  congr 4

  change N.R.obj.map (N.F.map (hs.neutral.map τ.step)) ≫ₐ
    N.R.obj.map (N.F.map (hs.neutral.mul X _).inv ≫ₐ (N.F.mul _ _).inv) =
     N.R.obj.map (N.F.map (hs.neutral.map τ.step ≫ₐ (hs.neutral.mul X _).inv)) ≫ₐ
      N.R.obj.map (N.F.mul _ _).inv
  simp only [AF.map_seq, Mor.seq_assoc]

variable {q} [T2Space G] [SecondCountableTopology G] [KernelAPI] [OptimizationAPI]
    {f : Profile G}
    (h : SlotSetup l s) (h' : SlotSetup (l.map g Q) s')
    (ker : ∀ v f, (l.map g Q).kernel v f = g.g.sub (l.kernel v f))

include h ker in
theorem Reed.Temper.pull (hq : q.Temper (l.map g Q) w f) :
    (q.pull car).Temper l w f where
  col := hq.col
  epi a b n := hq.epi a b (mapped hs _ n)
  eval_rad hp a b c n n' := hq.eval_rad hp a b c (mapped hs _ n) (mapped hs _ n')
  kernel := by
    intro v a b n
    have nn := f.mass_nonneg.trans b.le
    let y : s.D.sub.sys.pred n.inN :=
      ⟨l.kernel v f, (h.good.optimizerLaws.D_mem _).mpr (h.good.sectionLaws.core_ker nn f)⟩
    obtain ⟨z,hz,kz⟩ := hq.kernel a b (mapped hs _ n)
    have e : car.emb y = z := by
      apply s'.D.sub.incl.injective
      erw [hz, ker]
      exact hs.wireEmb_app (s.D.sub.incl y)
    refine ⟨y,rfl,?_⟩
    rw [pullModel_cut,e]
    exact kz

include h h' ker

theorem Under.pull {k} (u : Under (l.map g Q) w f q k) :
    Under l w f (q.pull car) (k.pull car q) where
  temper := u.temper.pull car h ker
  rank := u.rank
  aff := u.aff
  lower y τ a b on := by
    rw [Raise.out_pull, pullModel_cut]
    exact u.lower _ _ a b (Raise.map_on car τ h h' ker y (f.mass_nonneg.trans b.le) on)

/-- Compare slot transforms along strong extension. -/
theorem square [BasedUniqueAPI] {M : Model s.D} {c i j e}
    (hi : t.uses.Infinite) (v : Valid s.D c M) (he : Lift car M N e)
    (a : Lamp l s M w f i) (b : Lamp (l.map g Q) s' N w f j) :
    Nonempty (AI (i.c.seq e.c) (e.c.seq j.c)) := by
  obtain ⟨_,_,b,rfl⟩ := b
  exact a.cmpOver v h.hasTape hi (b.under.pull car h h' ker)
    (show Over M (pullModel car N) e from he)

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
