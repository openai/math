module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Wider
public import OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee.Swivel
import OAI.NumberTheory.Langlands.ColumnLift
import OAI.NumberTheory.Langlands.FundamentalCurve.Recipe

/-! # Slot transform on form completion -/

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
variable (r : Reed M t) (e : BasedMap M.F N.F)

def send : Reed N t where
  val u := e.bundle (r.val u)
  rad p u v := e.c.map (r.rad p u v)
  ev v n := (e.ciso n.inN).inv ≫ₐ e.c.map (r.ev v n)

def glow (u) : e.Plate (r.val u) ((r.send e).val u) := ⟨IsoA.refl _⟩

section
omit [MeasurableSpace G] [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
theorem rad_glow (p u v) :
    (r.glow e u).Arrow (r.glow e v) (r.rad p u v) ((r.send e).rad p u v) := by
  change _ ≫ₐ aid _ = aid _ ≫ₐ _
  erw [Mor.seq_aid, Mor.aid_seq]
  rfl

theorem ev_glow (v) (n : (t.T v).Neutral) :
    (e.frame n.inN).Arrow (r.glow e v) (r.ev v n) ((r.send e).ev v n) := by
  change _ ≫ₐ aid _ = (e.ciso _).hom ≫ₐ (e.ciso _).inv ≫ₐ _
  rw [Mor.seq_aid, ← Mor.seq_assoc, IsoA.hom_inv, Mor.aid_seq]

theorem raise_glow {X : R.N} (τ : Raise t X) (w) :
    ((e.frame X).tensor (r.glow e w)).cut (τ.out r w) = τ.out (r.send e) w :=
  extractGrade_cut e.toBasedTMap _ (r.ev_glow ..) (r.rad_glow ..)

end

variable {r e}

theorem Temper.send (h : r.Temper l w f) (he : Over M N e) :
    (r.send e).Temper l w f where
  col := h.col.map e.exactC
  epi a b n := (e.ciso n.inN).inv_epic.seq (e.exactC.map_epic (h.epi a b n))
  eval_rad := by
    intro u v p hp a b c n n'
    have i := (r.ev_glow e u n).seq (r.rad_glow e p u v)
    have j := (e.frame_arrow (show Mor n.inN n'.inN from t.radT p u v)).seq (r.ev_glow e v n')
    rw [h.eval_rad hp a b c n n'] at i
    apply (e.frame n.inN).i.hom_epic.cancel.mp
    exact Eq.trans (Eq.symm i) j
  kernel := by
    intro v a b n
    obtain ⟨q,hq,eq⟩ := h.kernel a b n
    refine ⟨q,hq,?_⟩
    rw [← he, ← eq, ← BasedTMap.frame_cut]
    have i := (r.ev_glow e v n).pull ⊥
    have bot : (r.glow e v).cut ⊥ = ⊥ := by
      rw [TMap.Plate.cut, AF.subVia, AF.sub_bot, Mor.push_bot]
    rw [bot,Mor.pull_bot,Mor.pull_bot] at i
    exact i.symm

end Reed

theorem Lamp.prolong {c d} [BasedLiftAPI d] [BasedTestAPI] {i}
    (hi : Lamp l s M w f i) (h : Valid s.D c M) (k : Valid s.D d N)
    {e} (he : Over M N e) : ∃ i', Lamp l s N w f i' := by
  obtain ⟨r,j,hj,_⟩ := hi
  let m := j.seq (carry e.toBasedTMap (r.glow e w))
  obtain ⟨n,na,nr,nc⟩ := wider h k m
    (fun X => (e.deg_eq _).trans (hj.aff X)) (fun X => (e.rank_eq _).trans (hj.rank X))
  refine ⟨_, r.send e, n, ⟨hj.temper.send he,nr,na,?_,?_⟩,rfl⟩
  · intro X y τ a b on
    rw [nc, BasedAddMap.seq_cut, carry_cut, ← Reed.raise_glow]
    exact (TMap.Plate.le_iff _ e.rank_eq).mpr (hj.lower y τ a b on)
  · intro X a
    apply (hj.attained X a).mono
    rintro y ⟨τ,b,on,eq⟩
    refine ⟨τ,b,on,?_⟩
    rw [nc,BasedAddMap.seq_cut,carry_cut, ← Reed.raise_glow, eq]

end OAI.NumberTheory.Langlands.FundamentalCurve.Transform.Apogee
