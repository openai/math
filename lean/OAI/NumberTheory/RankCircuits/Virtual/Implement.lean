module

public import OAI.NumberTheory.RankCircuits.Virtual.Probe

/-!
# Implementations; probe duplication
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

/-- Implementation of a test multiset on disjoint slots. -/
inductive Impl (v : K →+* L) : Multiset (Test S L α) → Tape S L α → Prop
| zero : Impl v 0 0
| single {t : _} {p : _} {z : _} : Prep v t p z → Impl v {t} (p + finalTape t z)
| add {ts : _} {p : _} {us : _} {q : _} : Impl v ts p → Impl v us q → Apart p q → Impl v (ts+us) (p+q)

lemma Prep.footprint (P : Prep v t p z) :
    used (p + finalTape t z) = used p := by
  rw [used_add,used_single,Extra.vars,union_eq_left.mpr P.owns]

lemma Impl.physical (i : Impl v ts p) : Physical p := by
  induction i with
  | zero => exact physical_zero
  | single P => rw [Physical,P.footprint]; exact P.physical
  | add _ _ _ h g => exact h.add g

lemma Impl.copy (i : Impl v ts p) (hf : Function.Surjective f) :
    Impl v (ts.map (ATest.pull f)) (copy f p) := by
  induction i with
  | zero => rw [Multiset.map_zero,copy_zero]; exact .zero
  | single P =>
    rw [Multiset.map_singleton,copy_add,copy_single]
    exact .single (P.copy hf)
  | add _ _ d h g =>
    rw [Multiset.map_add,copy_add]
    exact .add h g (by rwa [Apart,used_copy hf,used_copy hf])

variable [Finite α] [Nonempty α] {W : World S v α}

lemma implement_fresh (v : K →+* L) (ts : Multiset (Test S L α))
    {D} (d : Set.Finite D) : ∃ p, Impl v ts p ∧ Disjoint D (used p) := by
  induction ts using Multiset.induction_on with
  | empty => exact ⟨0,.zero, by simp [used_zero]⟩
  | cons t _ ih =>
    obtain ⟨p,i,dp⟩ := ih
    obtain ⟨q,z,P,g⟩ := prepare v t (d.union (used_fin p))
    rw [← P.footprint,disjoint_union_left] at g
    rw [← Multiset.singleton_add]
    exact ⟨_,.add (.single P) i g.2.symm, by rw [used_add,disjoint_union_right]; exact ⟨g.1,dp⟩⟩

lemma implement (v : K →+* L) (ts : Multiset (Test S L α)) : ∃ p, Impl v ts p := by
  obtain ⟨p,i,-⟩ := implement_fresh v ts finite_empty
  exact ⟨p,i⟩

lemma Impl.pass (i : Impl v ts p) (mem : t ∈ ts)
    (has : p ≤ W.tape) (held : t.Held W.c) : Pass W.profile t := by
  induction i with
  | zero => simp at mem
  | single P =>
    obtain rfl := Multiset.mem_singleton.mp mem
    exact ((P.here held).2 (le_self_add.trans has)).pass (le_add_self.trans has)
  | add _ _ _ l r =>
    rcases Multiset.mem_add.mp mem with a | b
    · exact l a (le_self_add.trans has)
    · exact r b (le_add_self.trans has)

lemma Impl.theory (i : Impl v ts p) (I : Integral v)
    (has : p ≤ W.tape) (g : Valid W.c ts) : Theory v W.c ts W.profile :=
  ⟨W.realistic,fun hx hy _ _ h => W.profile_transport hx hy h,
    fun x _ z f a b c _ => W.profile_wall x z f a b c,
    fun ht => i.pass ht has (g.held _ ht),
    fun hz _ hx hr => World.sensor I hz hx hr⟩

lemma Prep.buy (P : Prep v t p z) (d : Apart W.tape p) (h : t.Held W.c)
    {a b} (ok : Accept t a b) (near : Near (W.after P.physical).profile t a b) :
    W.eng.cost W.c (W.tape + (p + finalTape t z)) ≤ W.eng.cost W.c W.tape + ↑(fee t.F t.U a b) := by
  rw [← add_assoc,← (P.here h).1 d]
  exact ((P.here (W:=W.after P.physical) h).2 le_add_self).buy
    (Subset.trans P.owns P.physical) ok near

lemma Impl.mono (i : Impl v ts p) (d : Apart W.tape p)
    (h : ∀ t ∈ ts, t.Held W.c) :
    W.eng.cost W.c W.tape ≤ W.eng.cost W.c (W.tape + p) := by
  induction i generalizing W with
  | zero => rw [add_zero]
  | single P =>
    rw [← add_assoc]
    exact ((P.here (h _ (by simp))).1 (apart_add.mp d).1).ge.trans (W.eng.mono_tap W.good ..)
  | add i _ g l r =>
    obtain ⟨a,b⟩ := apart_add.mp d
    rw [← add_assoc]
    exact (l a (fun _ m => h _ (Multiset.mem_add.mpr (.inl m)))).trans
      (r (W := W.after i.physical) (apart_add.mpr ⟨b.symm,g.symm⟩).symm
        (fun _ m => h _ (Multiset.mem_add.mpr (.inr m))))

lemma Impl.dup_le (i : Impl v ts p) (d : Apart W.tape p)
    (j : Impl v us q) (has : q ≤ W.tape)
    (h : ∀ t ∈ ts, t.Held W.c ∧ t ∈ us) :
    W.eng.cost W.c (W.tape + p) ≤ W.eng.cost W.c W.tape := by
  induction i generalizing W with
  | zero => rw [add_zero]
  | @single t _ _ P =>
    obtain ⟨held,mem⟩ := h t (by simp)
    have pass := j.pass (W := W.after P.physical) mem (has.trans le_self_add) held
    simpa only [fee,mul_zero,add_zero,EReal.coe_zero] using
      P.buy (apart_add.mp d).1 held (show Accept t 0 0 by simp [Accept])
        (by unfold Near depth; simpa [Pass] using pass)
  | add i _ g l r =>
    obtain ⟨a,b⟩ := apart_add.mp d
    rw [← add_assoc]
    refine le_trans ?_ (l a has (fun _ m => h _ (Multiset.mem_add.mpr (.inl m))))
    exact r (W := W.after i.physical) (apart_add.mpr ⟨b.symm,g.symm⟩).symm
      (has.trans le_self_add) (fun _ m => h _ (Multiset.mem_add.mpr (.inr m)))

abbrev Eng (S : Scene) (v : K →+* L) := Engine S (Row S L) v

variable (E : Eng S v)

def Impl.site (i : Impl v ts p) (g : Valid c ts) : World S v α :=
  ⟨⟨c,g.config.good,p,i.physical⟩,E⟩

lemma Impl.dup (i : Impl v ts p) (j : Impl v ts q) (g : Valid c ts) (d : Apart p q) :
    E.cost c (p+q) = E.cost c p :=
  le_antisymm (j.dup_le (W:=i.site E g) d i le_rfl fun _ m => ⟨g.held _ m,m⟩)
    (j.mono (W:=i.site E g) d g.held)

lemma Impl.uniq_disj (i : Impl v ts p) (j : Impl v ts q) (g : Valid c ts) (d : Apart p q) :
    E.cost c p = E.cost c q := by
  rw [← i.dup E j g d, add_comm, j.dup E i g d.symm]

lemma Impl.uniq (i : Impl v ts p) (j : Impl v ts q) (g : Valid c ts) :
    E.cost c p = E.cost c q := by
  obtain ⟨r,k,d⟩ := implement_fresh v ts ((used_fin p).union (used_fin q))
  rw [disjoint_union_left] at d
  rw [i.uniq_disj E k g d.1,j.uniq_disj E k g d.2]

end OAI.NumberTheory.RankCircuits.Virtual
