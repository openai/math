module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Voucher.Watermark
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ballot

/-! # Separation and phase price agreement -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Voucher

open ArithmeticIntersections Arith Jet
open scoped Ac

variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
  [IsCompactLie G]
variable {L : ℝ}
variable {R : Arith} {P : PrimePlaces R} {t : Tape P L}
variable [R.Ambient]
variable {l : t.Label G} {m : PrimeMotion P G}
local notation "S" => m.D.sub.stage false
local notation "J" => m.atSlot false l

namespace Scene

open Filter Topology
variable {I : Type} {U : UFrame I} {k : Kit l m} {B : Batch I k}
variable {T : Arith} {Q : PrimePlaces T} {a : Passage U (fun _ => R) T}
variable [GoodModelAPI]
variable (s : Scene B a Q)
variable {p q : Nat.Primes} {u v w : ℝ} {A C D : Box L}
variable {f g : Profile G}

lemma wall_deg (A : Box L) (w) : (s.tape.S A w).deg = (t.S A w).deg :=
  tendsto_nhds_unique (s.wall A w).tendsto_deg (s.toLive.wall_deg A w)

section

variable [LengthComplete T.G]

lemma cheaper (ef : l.Eligible f) (A : Box L) (w) :
    (t.S A w).d (l.slotK A w f) ≤ (s.tape.S A w).d (s.label.slotK A w f) :=
  (s.postmark A w f).upper (s.toLive.fog_limit A w ef)

lemma sep : s.label.Separation := by
  intro K O hk ho le
  obtain ⟨δ,pos,h⟩ := k.separation K O hk ho le
  refine ⟨δ,pos,fun x hx sm => ?_⟩
  obtain ⟨c,lim,n⟩ := h x hx sm
  refine ⟨c,lim,fun A fit => ?_⟩
  obtain ⟨f,hf⟩ := n A fit
  have ef : l.Eligible f := ⟨hf.regular⟩
  refine ⟨f,?_,hf.lsc,hf.le,hf.upper,le_trans ?_ hf.cost⟩
  · exact fun C w => Bundle.d_ne_bot.mp (ne_of_gt
      ((bot_lt_iff_ne_bot.mpr (Bundle.d_ne_bot.mpr (ef.regular C w))).trans_le
        (s.cheaper ef C w)))
  · simp only [Tape.Label.qdeg, s.mult, k.mult, s.wall_deg, div_one]
    gcongr
    exact EReal.toReal_le_toReal (s.cheaper ef A 0)
      (Bundle.d_ne_bot.mpr (ef.regular A 0)) (Bundle.d_ne_top _ _)

end

variable [LimitSpecAPI]
variable [SampleAPI] [EvalMPAPI] [EvalRank]
variable {t' : Tape Q L} {l' : t'.Label G} {m' : PrimeMotion Q G} {F : Map R T}
variable (r : Ballot a F l m l' m')

include r

lemma run : Ballot a F l m s.label m' := by
  let := r.ambient
  refine { r with
    uses := s.uses.symm
    right := {
      tape := s.valid
      label := s.label_valid
      separation := s.sep
      motion := r.right.motion
      horizon := r.right.horizon
      subset := by rw [s.uses,r.uses]; exact r.right.subset
      localAt := ?_
      full := s.full
      mult := s.mult } }
  intro p hp
  rw [← r.retained] at hp
  rw [← funext (r.motion hp)]
  exact s.watermark r.diag.some hp

def pennant (z : ℝ) : Pennant Q L G := ⟨s.tape,s.label,z⟩

lemma pennant_valid (z) : (s.pennant z).Valid l' m' :=
  ⟨(s.run r).right, s.uses.trans r.uses⟩

variable [SetupPricesAPI] [RatesAPI]

lemma rates : SameRates l s.label := (s.run r).fair_rates

omit [RatesAPI] in
lemma prices : s.label.Prices m' := (s.run r).fair.prices

lemma ok (hf : l.SlotOK 0 f) (w) : s.label.SlotOK w f :=
  (s.rates r).slotOK ▸ hf.all_width w

lemma equal_fare (hf : l.SlotOK 0 f) (w) :
    (s.label.slots.slot w f).deg = (l.slots.slot w f).deg := by
  rw [(s.prices r).deg (s.ok r hf w), k.prices.deg (hf.all_width w),
    (s.rates r).cost hf.eligible]

end Scene
end OAI.NumberTheory.Langlands.FundamentalCurve.Voucher
