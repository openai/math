module

public import OAI.NumberTheory.Langlands.AF.AFPair
import OAI.NumberTheory.Langlands.AbelSbBasic

/-!
# Good predicates detect a category

Suppose, on a family of interpretations of an additive signature, we
have a goodness condition on predicates on any wire. Require closure
under finite meets and joins, containing the graphs of maps from the
signature, and that a product is good iff both factors are good.
Then goodness is preserved by positive primitive operations, even
using extra arrows if their graphs are good.

For our application, a direct version in `Abel` with arrows defined to
be families is convenient; cf. the general PP toolkit in
`OAI.NumberTheory.Langlands.PPDefs`.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

variable {C : Ac} {I : Type*} {B : I → Ac} [∀ i, Abel (B i)]

/-- A goodness predicate, closed under primitive lattice operations
and containing generators. -/
structure GP (F : ∀ i, AF C (B i)) where
  Good : ∀ {X : C}, (∀ i, Sb (F i X)) → Prop
  bot (X : C) : Good (fun i => (⊥ : Sb (F i X)))
  top (X : C) : Good (fun i => (⊤ : Sb (F i X)))
  inf {X : C} {S T : ∀ i, Sb (F i X)} : Good S → Good T → Good fun i => S i ⊓ T i
  sup {X : C} {S T : ∀ i, Sb (F i X)} : Good S → Good T → Good fun i => S i ⊔ T i
  prod_iff {X Y : C} (S : ∀ i, Sb (F i X)) (T : ∀ i, Sb (F i Y)) :
    Good (fun i => (F i).prodSb (S i) (T i)) ↔ Good S ∧ Good T
  graph {X Y : C} (f : Mor X Y) : Good fun i => (F i).graphSb ((F i).map f)

namespace GP

open bip

variable {F : ∀ i, AF C (B i)} (P : GP F)
variable {X Y Z : C}

theorem congr {S T : ∀ i, Sb (F i X)} (h : P.Good S)
    (e : ∀ i v, v ∈ S i ↔ v ∈ T i) : P.Good T := by
  have : S = T := funext fun i => Sb.ext (e i)
  exact this ▸ h

theorem prod {S : ∀ i, Sb (F i X)} {T : ∀ i, Sb (F i Y)}
    (hs : P.Good S) (ht : P.Good T) : P.Good fun i => (F i).prodSb (S i) (T i) :=
  (P.prod_iff S T).mpr ⟨hs, ht⟩

theorem push_fst {S : ∀ i, Sb (F i (bip X Y))} (h : P.Good S) :
    P.Good fun i => ((F i).map fst).push (S i) := by
  refine ((P.prod_iff (Y := Y) _ (fun _ => ⊤)).mp ?_).1
  refine P.congr (P.sup h (P.prod (P.bot X) (P.top Y))) fun i v => ?_
  rw [AF.prodSb, AF.prodSb, Mor.pull_top, inf_top_eq, inf_top_eq, Mor.pull_bot, Mor.pull_push]

theorem push_snd {S : ∀ i, Sb (F i (bip X Y))} (h : P.Good S) :
    P.Good fun i => ((F i).map snd).push (S i) := by
  refine ((P.prod_iff (X := X) (fun _ => ⊤) _).mp ?_).2
  refine P.congr (P.sup h (P.prod (P.top X) (P.bot Y))) fun i v => ?_
  rw [AF.prodSb, AF.prodSb, Mor.pull_top, top_inf_eq, top_inf_eq, Mor.pull_bot, Mor.pull_push]

/-- The induced goodness on families of morphisms. -/
def Arrow (f : ∀ i, Mor (F i X) (F i Y)) : Prop :=
  P.Good fun i => (F i).graphSb (f i)

theorem map (f : Mor X Y) : P.Arrow fun i => (F i).map f := P.graph f

variable {f : ∀ i, Mor (F i X) (F i Y)}

theorem push (hf : P.Arrow f) {S} (h : P.Good S) :
    P.Good fun i => (f i).push (S i) := by
  refine P.congr (P.push_snd (P.inf (P.prod h (P.top Y)) hf)) fun i v => ?_
  rw [Mor.mem_push, (F i).exists_pair, Mor.mem_push]
  simp

theorem pull (hf : P.Arrow f) {T} (h : P.Good T) :
    P.Good fun i => (f i).pull (T i) := by
  refine P.congr (P.push_fst (P.inf hf (P.prod (P.top X) h))) fun i v => ?_
  rw [Mor.mem_push, (F i).exists_pair]
  simp [and_assoc]

theorem range (hf : P.Arrow f) : P.Good fun i => (f i).range := by
  simpa only [Mor.push_top] using P.push hf (P.top X)

theorem ker (hf : P.Arrow f) : P.Good fun i => (f i).ker := by
  simpa only [Mor.pull_bot] using P.pull hf (P.bot Y)

/-- Substitute variables into a good relation and existentially quantify a block. -/
private theorem bind {W : C}
    {S : ∀ i, Sb (F i X)} (hs : P.Good S)
    {T : ∀ i, Sb (F i Y)} (ht : P.Good T)
    (a : Mor (bip Z W) X) (b : Mor (bip Z W) Y)
    {U : ∀ i, Sb (F i Z)}
    (h : ∀ i z, (∃ w, (F i).map a ((F i).pair z w) ∈ S i ∧
      (F i).map b ((F i).pair z w) ∈ T i) ↔ z ∈ U i) : P.Good U := by
  refine P.congr (P.push_fst (P.inf (P.pull (P.map a) hs) (P.pull (P.map b) ht))) fun i z => ?_
  rw [Mor.mem_push, (F i).exists_pair, ← h]
  simp

theorem seq (hf : P.Arrow f)
    {g : ∀ i, Mor (F i Y) (F i Z)} (hg : P.Arrow g) :
    P.Arrow fun i => f i ≫ₐ g i := by
  refine P.bind hf hg
    (lift (fst ≫ₐ fst) snd)
    (lift snd (fst ≫ₐ snd)) ?_
  simp [AF.map_lift_apply]

theorem add (hf : P.Arrow f)
    {g : ∀ i, Mor (F i X) (F i Y)} (hg : P.Arrow g) :
    P.Arrow fun i => f i + g i := by
  -- existentially bind y=g(x), then f(x)=out-y
  refine P.bind hg hf
    (lift (fst ≫ₐ fst) snd)
    (lift (fst ≫ₐ fst) (fst ≫ₐ snd - snd)) ?_
  simp [AF.map_lift_apply, eq_sub_iff_add_eq]

theorem zero (X Y : C) : P.Arrow fun i => (0 : Mor (F i X) (F i Y)) := by
  simpa only [AF.map_zero] using P.map (0 : Mor X Y)

theorem id (X : C) : P.Arrow fun i => aid (F i X) := by
  simpa only [AF.map_aid] using P.map (aid X)

theorem neg (hf : P.Arrow f) : P.Arrow fun i => -f i := by
  simpa only [AF.map_neg, AF.map_aid, Mor.seq_neg, Mor.seq_aid]
    using P.seq hf (P.map (-aid Y))

theorem inv (e : ∀ i, IsoA (F i X) (F i Y))
    (h : P.Arrow fun i => (e i).hom) : P.Arrow fun i => (e i).inv := by
  refine P.congr (P.pull (P.map (lift snd fst)) h) fun i v => ?_
  rw [Mor.mem_pull, AF.map_lift_apply, AF.pair_mem_graphSb, AF.mem_graphSb]
  constructor
  · intro hv; rw [← hv]; simp
  · intro hv; rw [← hv]; simp

end GP
end OAI.NumberTheory.Langlands
