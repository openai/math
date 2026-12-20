module

public import OAI.NumberTheory.RankCircuits.Virtual.Implement

/-!
# Quote of probes; boundedness
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip
variable {K α β : Type} [Field K] {v : K →+* L}
  {t : Test S L α} {z : Sig S L α} {p q : Tape S L α} {f : β → α}
  {ts us : Multiset (Test S L α)} {c : Config S K α}

variable [Finite α] [Nonempty α]

omit [Nonempty α] in
lemma can_pay (v : K →+* L) (c : Config S K α) (ts) (t : Test S L α) :
    ∃ a, Accept t a t.d ∧ Near (worst v c ts) t a t.d := by
  obtain ⟨i,h⟩ := t.window.bounded
  obtain ⟨M,x,n⟩ := (worst_theory v c ts).model t.center
  obtain ⟨u,bound⟩ := exp_bound ‖x.eval t.word‖
  refine ⟨max (t.h-u) (|t.d| *i.b), ?_, ?_⟩
  · intro k g
    cash [(h g).1,(h g).2,i.pos]
  intro V _ v r hr
  rw [← n, Model.Symbol.eval]
  rcases V.eq_empty_or_nonempty with rfl|⟨k,hk⟩
  · rw [M.act.empty,norm_zero]; exact Real.exp_nonneg _
  · exact (M.contraction _ v _).trans
      (bound.trans (Real.exp_le_exp.mpr (by cash [hr k hk] unfold [depth])))

variable (E : Eng S v)

/-- Price with spectral probes. -/
def quote (c : Config S K α) (ts : Multiset (Test S L α)) : EReal :=
  E.cost c (implement v ts).choose

lemma Impl.quote (i : Impl v ts p) (hc : Valid c ts) :
    quote E c ts = E.cost c p := (implement v ts).choose_spec.uniq E i hc


omit [Finite α] [Nonempty α] [NormedField L] in
lemma valid_test (hc : Valid c ts) (ht : t.Held c) : Valid c (ts + {t}) :=
  ⟨hc.config,by simpa [or_imp,forall_and] using And.intro (fun t => hc.held t) ht⟩

lemma quote_test (I : Integral v) (hc : Valid c ts) (ht : t.Held c)
    {a b} (ok : Accept t a b) (near : Near (worst v c ts) t a b) :
    quote E c (ts + {t}) ≤ quote E c ts + ↑(fee t.F t.U a b) := by
  obtain ⟨p,i⟩ := implement v ts
  obtain ⟨q,z,P,d⟩ := prepare v t (used_fin p)
  have apart : Apart p (q + finalTape t z) := by rwa [Apart,P.footprint]
  rw [(i.add (.single P) apart).quote E (valid_test hc ht),i.quote E hc]
  apply P.buy (W:=i.site E hc) d ht ok
  have model := i.theory (W:=(i.site E hc).after P.physical) I le_self_add hc
  exact fun V sub u b h => (model.le _ _).trans (near V sub u b h)

lemma quote_lower (hc : Valid c ts) : E.cost c 0 ≤ quote E c ts := by
  obtain ⟨p,i⟩ := implement v ts
  rw [i.quote E hc]
  let W : World S v α := ⟨⟨c,hc.config.good,0,physical_zero⟩,E⟩
  have : E.cost c 0 ≤ E.cost c (0+p) := i.mono (W:=W) (apart_zero _).symm hc.held
  simpa using this

lemma quote_upper (I : Integral v) (hc : Valid c ts) :
    ∃ b : ℝ, ∀ E : Eng S v, quote E c ts ≤ E.cost c 0 + b := by
  induction ts using Multiset.induction_on with
  | empty =>
    refine ⟨0,fun E => ?_⟩
    rw [Impl.zero.quote E hc,EReal.coe_zero,add_zero]
  | cons t ts ih =>
    have ht := hc.held t (by simp)
    have g : Valid c ts := ⟨hc.config,fun r m => hc.held r (Multiset.mem_cons_of_mem m)⟩
    obtain ⟨a,ok,near⟩ := can_pay v c ts t
    obtain ⟨b,u⟩ := ih g
    refine ⟨b + fee t.F t.U a t.d, fun E => ?_⟩
    rw [← Multiset.singleton_add,add_comm _ ts,EReal.coe_add,← add_assoc]
    exact (quote_test E I g ht ok near).trans (add_le_add (u E) le_rfl)

end OAI.NumberTheory.RankCircuits.Virtual
