module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Trial
public import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.Reader.ReaderPlay
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.ExtensionSeq
import OAI.NumberTheory.Langlands.FundamentalCurve.Watch.TrialBased
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.CompactBasic

/-! Window tests through readers. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level

open ArithmeticIntersections Arith Watch Filter

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} (L : T.Level) [L.CompactLaws]

theorem continuous_by_eval {A : Type*} [TopologicalSpace A] {f : L.CompactPt × A → ℝ}
    (hf : ∀ v, Continuous (fun p : (B.compact v).Eval × A => f (L.compactPt v p.1,p.2))) :
    Continuous f := by
  rw [continuous_def]
  intro s hs
  rw [isOpen_iff_forall_mem_open]
  rintro ⟨x,a⟩ h
  let v := x.label
  let g := Prod.map (L.compactPt v) (id : A → A)
  let K := g '' ((f ∘ g) ⁻¹' s)ᶜ
  have hk : IsClosed K :=
    ((L.continuous_compactPt v).isProperMap.prodMap isProperMap_id).isClosedMap _
      (hs.preimage (hf v)).isClosed_compl
  refine ⟨_, ?_, ((CompactPt.isOpen_label v).preimage continuous_fst).inter hk.isOpen_compl,
    ⟨rfl,?_⟩⟩
  · rintro ⟨y,b⟩ ⟨hy,hk'⟩
    have : y ∈ Set.range (L.compactPt v) := by rw [range_compactPt]; exact hy
    obtain ⟨e,rfl⟩ := this
    exact not_not.mp fun h' => hk' ⟨(e,b),h',rfl⟩
  · rintro ⟨_,hh,he⟩
    exact hh (show f (g _) ∈ s from he.symm ▸ h)

def uprightRead {v} (e : (B.compact v).Eval) : Reader L.H (B.compact v) where
  i := (L.horiz false).realize.toTMap
  rank := (L.horiz false).realize.rank_eq
  e := e
  c := 1
  pos := zero_lt_one

variable {L}
variable {S : Arith} {v : S.Place}

def Reads (r : Reader L.H v) (x : L.CompactPt) : Prop :=
  ∀ X d, r.e.trace (r.i.c X) (r.c*d) = r.c * x.trace X d

theorem readsEval {v} (e : (B.compact v).Eval) :
    Reads (L.uprightRead e) (L.compactPt v e) := by
  intro X d
  rw [trace_compactPt]; simp [uprightRead]

theorem Reads.matchEval {r : Reader L.H v} {x : L.CompactPt} (h : Reads r x) :
    r.Match (L.uprightRead x.eval) where
  trace X d := by
    rw [h, mul_div_cancel_left₀ _ r.pos.ne']
    change x.trace X d = x.trace X (1*d) / 1
    simp
  calibrated {a b} ha hab := by
    obtain ⟨g,m⟩ := L.tight x.label ha hab
    have n := m.between x.eval
    refine ⟨g,⟨?_,?_⟩,?_⟩
    · rw [h]
      have l : x.trace g.U.quot a = _ := n.lower
      rw [l,max_eq_left ha.le,max_eq_left (mul_pos r.pos ha).le,mul_left_comm]
    · apply iSup_le
      intro t
      obtain ⟨d,rfl⟩ : ∃ d, r.c*d = t := ⟨_,mul_div_cancel₀ t r.pos.ne'⟩
      rw [h,h]
      refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_ r.pos.le)
      exact (ENNReal.ofReal_le_ofReal_iff (x.eval.trace_nonneg ..)).mp
        ((le_iSup (fun d => ENNReal.ofReal (x.trace g.U.quot d)) d).trans n.upper)
    · simpa [uprightRead] using n

def HasTurns (L : T.Level) : Prop :=
  ∀ z Y, L.H.rank ((L.D.translate false z).g Y) = L.H.rank Y

def turnRead (ht : L.HasTurns) (x : L.CompactPt) (z : L.Z) :
    Reader L.H (B.compact x.label) where
  i := (L.D.translate false z).toTMap.seq (L.horiz false).realize.toTMap
  rank _ := ((L.horiz false).realize.rank_eq _).trans (ht z _)
  e := x.eval
  c := z.scale
  pos := z.scale_pos

theorem readsTurn (ht : L.HasTurns) (x : L.CompactPt) (z : L.Z) :
    Reads (turnRead ht x z) (z • x) :=
  fun _ _ => x.trace_translate z _ _

variable [RankQuotients.{0}] [ChamberGrade] [EvalRank] [SlopeTensor B.R]
    [∀ v, (B.compact v).canSpec.Good] [RangeAPI] [L.H.IsDense]
    {C : Ac.{0}} {V : C → Type} {I : Type} {X : C} (F : AF C L.H.B)

theorem Reads.play [v.canSpec.Good] [SlopeTensor S]
    {r : Reader L.H v} {x : L.CompactPt} (h : Reads r x) (d)
    (F : AF C L.H.B) (t : PPTrial V I X) (y age) :
    r.play d F t y age = r.c * x.trialLen d F t (fun i => y _ i) age := by
  rw [h.matchEval.play]
  simp [Reader.play, uprightRead, CompactPt.trialLen]

private theorem playEval (v) (e : (B.compact v).Eval) d (F : AF C L.H.B) (t : PPTrial V I X)
    (y : ∀ {Y}, V Y → Sb (L.H.gen (F Y))) age :
    (L.compactPt v e).trialLen d F t y age =
      e.trialLen (B.compact v).canSpec d (F.seq (L.horiz false).realize.bundleAF) t
        (fun i => (L.horiz false).realize.g.sub (y i)) age := by
  simpa [Reader.play,uprightRead] using
    ((readsEval (L := L) e).play d F t (fun _ => y) age).symm

theorem trialLaws [L.LongWindow] (ht : L.HasTurns) : L.TrialLaws where
  trialLen_compactPt := playEval
  trialLen_translate x z d F t y age :=
    calc
      _ = (turnRead ht x z).play d F t (fun _ => y) age :=
        (trial_seq (L.D.translate false z).toAddMap
          (L.horiz false).realize.toAddMap x.eval _ _ F t y _).symm
      _ = _ := (readsTurn ht x z).play d F t _ age
  continuous_trialLen F t := by
    apply continuous_by_eval L
    intro v
    simp only [playEval]
    refine Place.Eval.continuous_trialLen _ _ _ continuous_fst
      (continuous_fst.comp continuous_snd) ?_ ?_
    · intro _ _
      exact (L.uprightRead (v := v) Classical.ofNonempty).isometry_sub.continuous.comp
        ((continuous_apply _).comp ((continuous_apply _).comp
          (continuous_fst.comp (continuous_snd.comp continuous_snd))))
    · exact fun _ => (continuous_apply _).comp (continuous_snd.comp (continuous_snd.comp continuous_snd))
  trialLen_atTop F t y age ε hε := by
    have h : 0 < ε / 3 := by positivity
    obtain ⟨X,Y,est⟩ := Reader.reduce_long F t (fun _ => y) h
    filter_upwards [eventually_gt_atTop 0, trace_atTop (L := L) X _ h,
      trace_atTop (L := L) Y _ h] with d hd hx hy x
    have k := est (L.uprightRead x.eval) hd age
    simp only [Reader.play,uprightRead,one_mul] at k
    apply k.trans
    change |x.trace X d / d - _| + |x.trace Y d / d - _| + _ < ε
    linarith only [hx x,hy x]

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level
