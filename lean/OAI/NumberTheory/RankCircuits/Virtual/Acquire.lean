module

public import OAI.NumberTheory.RankCircuits.Virtual.Names
public import Mathlib.Topology.Instances.EReal.Lemmas

/-!
# Virtual acquisition via price continuations

A CPS version of the plan: express the ability to acquire taps/extras
directly via its consequences for price bounds.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Virtual

open Spectrum Set Filter Topology
open scoped Classical RealInnerProductSpace
open Real (exp)

variable {S : Scene} {L : Type} [NormedField L]

open Chip

variable {K α : Type} [Field K] {v : K →+* L}

/-- A physical tape. -/
def Physical (u : Tape S L α) := used u ⊆ rows S L

/-- Good config + physical tape. -/
structure Base (S : Scene) (K L α : Type) [Field K] [NormedField L] where
  c : Config S K α
  good : c.Good
  tape : Tape S L α
  physical : Physical tape

/-- A local world. -/
structure World (S : Scene) (v : K →+* L) (α : Type) extends Base S K L α where
  eng : Engine S (Row S L) v

namespace World

variable [Finite α] (W : World S v α)

/-- Admissible extensions; no new physical rows, and designated rows
can only appear together with their split. -/
structure Ok (u : Tape S L α) : Prop where
  seed : W.tape ≤ u
  keeps : used u ∩ rows S L ⊆ used W.tape
  designated {z s} : name z s ∈ used u → Extra.split (name z s) z s ∈ u

lemma ok : W.Ok W.tape :=
  ⟨le_rfl, inter_subset_left,fun h => (not_rows _ _ (W.physical h)).elim⟩

variable [Nonempty α]

def Bound (D : Base S K L α) (t : Tape S L α) (b : ℝ) :=
  W.eng.cost D.c (t + D.tape) ≤ W.eng.cost W.c t + b

/-- Can enforce P for price b: a price bound proved for extensions
having P passes to one without, adding b. -/
def Can (b : ℝ) (P : Tape S L α → Prop) :=
  ∀ ⦃D t r⦄, W.Ok t →
    (∀ u, t ≤ u → W.Ok u → P u → W.Bound D u r) → W.Bound D t (r+b)

variable {W} {t u : Tape S L α} {P Q : Tape S L α → Prop}
    {a b : ℝ} {D : Base S K L α}

lemma Can.apply (h : W.Can 0 P) (ht : W.Ok t)
    (g : ∀ u, t ≤ u → W.Ok u → P u → W.Bound D u a) : W.Bound D t a := by
  simpa using h ht g

lemma can_close (h : ∀ r > a, W.Can r P) : W.Can a P := by
  intro D t r ht g
  let C := W.eng.cost W.c t
  have htend : Tendsto (fun x : ℝ => C + ↑(r+x)) (𝓝[>] a) (𝓝 (C + ↑(r+a))) :=
    (EReal.continuousAt_add (p := (C,↑(r+a))) (by simp) (.inr (EReal.coe_ne_top _))).tendsto.comp
      (tendsto_const_nhds.prodMk_nhds (EReal.tendsto_coe.mpr
        (tendsto_const_nhds.add (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id))))
  exact ge_of_tendsto htend (Eventually.mono self_mem_nhdsWithin fun x hx => h x hx ht g)

lemma Can.weaken (h : W.Can a P) (hab : a ≤ b) : W.Can b P :=
  fun _ _ _ ht g => le_trans (h ht g) (by gcongr)

lemma Can.map (h : W.Can a P) (g : ∀ u, P u → Q u) : W.Can a Q :=
  fun _ _ _ ht f => h ht fun u le ok hu => f u le ok (g u hu)


lemma Can.pair (h : W.Can a P) (g : W.Can b Q) (m : Monotone P) :
    W.Can (a+b) (fun u => P u ∧ Q u) := by
  intro D t r ht f
  rw [add_comm a,← add_assoc]
  exact h ht fun _ le ok hu => g ok fun u le' ok' hu' => f u (le.trans le') ok' ⟨m le' hu,hu'⟩

lemma can_of (h : ∀ u, W.Ok u → P u) : W.Can 0 P := by
  intro D t r ht f
  rw [add_zero]
  exact f t le_rfl ht (h t ht)

/-- Transfer a bound backwards through an extension step. -/
lemma Bound.step (g : W.Bound D u a)
    (mono : W.eng.cost D.c (t + D.tape) ≤ W.eng.cost D.c (u + D.tape))
    (inc : W.eng.cost W.c u ≤ W.eng.cost W.c t + b) :
    W.Bound D t (a+b) := by
  rw [Bound,add_comm a b,EReal.coe_add,← add_assoc]
  exact mono.trans (le_trans g (by gcongr))

variable {z w : Sig S L α} {p q : Line S.Site} {s : Shape S.Site}

omit [Nonempty α] in
lemma Ok.tap (ht : W.Ok t) (hz : vars z ⊆ used t) : W.Ok (t + {.tap z p}) := by
  have hu : used (t + {.tap z p}) = used t := by
    rw [used_add,used_single,Extra.vars,union_eq_left.mpr hz]
  exact ⟨ht.seed.trans le_self_add, by rw [hu]; exact ht.keeps,
    fun h => Multiset.mem_add.mpr (.inl (ht.designated (hu ▸ h)))⟩

omit [Nonempty α] in
lemma Ok.split (ht : W.Ok t) (hz : vars z ⊆ used t) :
    W.Ok (t + {.split (name z s) z s}) := by
  have hu : used (t + {.split (name z s) z s}) = insert (name z s) (used t) := by
    rw [used_add,used_single,Extra.vars,union_insert,union_eq_left.mpr hz]
  refine ⟨ht.seed.trans le_self_add,?_,?_⟩
  · rw [hu]
    rintro r ⟨(rfl | hr),h⟩
    · exact (not_rows _ _ h).elim
    · exact ht.keeps ⟨hr,h⟩
  · intro w s' h
    rw [hu] at h
    rcases h with h | h
    · obtain ⟨rfl,rfl⟩ := name_inj h
      simp
    · exact Multiset.mem_add.mpr (.inl (ht.designated h))

lemma Can.tap (h : W.Can 0 P)
    (step : ∀ u, P u → vars z ⊆ used u ∧
      W.eng.cost W.c (u + {.tap z p}) ≤ W.eng.cost W.c u + b) :
    W.Can b (Lit z p) := by
  intro D t r ht f
  refine h.apply ht ?_
  intro u le ok hu
  obtain ⟨hz,g⟩ := step u hu
  refine Bound.step (f _ (le.trans le_self_add) (ok.tap hz) (lit_mem (by simp))) ?_ g
  rw [add_right_comm u _ D.tape]
  exact W.eng.mono_tap D.good z p

/-- Recipe present or virtually acquirable. -/
def Exposes (W : World S v α) (r) (z : Sig S L α) (s) :=
  W.Can 0 (fun t => Extra.split r z s ∈ t)

lemma Can.split (h : W.Can 0 P)
    (step : ∀ u, P u → vars z ⊆ used u ∧
      ∀ r, r ∉ used u → W.eng.cost W.c (u + {.split r z s}) = W.eng.cost W.c u) :
    W.Exposes (name z s) z s := by
  intro D t b ht f
  refine h.apply ht ?_
  intro u le ok hu
  obtain ⟨hz,g⟩ := step u hu
  by_cases hr : name z s ∈ used u
  · rw [add_zero]; exact f u le ok (ok.designated hr)
  refine Bound.step (f _ (le.trans le_self_add) (ok.split (s := s) hz) (by simp)) ?_ (by simp [g _ hr])
  rw [add_right_comm u _ D.tape]
  apply W.eng.mono_split D.good _ _ _ _ (fun x => hr (hz x))
  rw [used_add]
  exact not_or.mpr ⟨hr, fun x => not_rows _ _ (D.physical x)⟩

lemma exposes_mem {r} (h : Extra.split r z s ∈ W.tape) : W.Exposes r z s :=
  can_of fun _ ok => Multiset.mem_of_le ok.seed h

/-- If P would make a physical operation free, can include it in the price of P. -/
lemma Can.finish (h : W.Can b P) {d : Config S K α} {t} (gd : d.Good) (pt : Physical t)
    (free : ∀ u, W.Ok u → P u → W.eng.cost d (u + t) = W.eng.cost W.c u) :
    W.eng.cost d (W.tape+t) ≤ W.eng.cost W.c W.tape + b := by
  change W.Bound ⟨d,gd,t,pt⟩ W.tape b
  rw [← zero_add b]
  refine h W.ok ?_
  intro u _ ok hu
  simpa [Bound] using (free u ok hu).le

lemma Can.install_tap (h : W.Can b (Lit z p)) (phys : vars z ⊆ rows S L) :
    W.eng.cost W.c (W.tape + {.tap z p}) ≤ W.eng.cost W.c W.tape + b :=
  h.finish W.good (by rwa [Physical,used_single,Extra.vars]) fun _ _ lit =>
    W.eng.free_tap W.good (Eventually.mono lit fun _ => Free.weaken)

/-- A split is virtually available; for input confined to the seed
it can actually be installed at any fresh physical row. -/
structure Ready (W : World S v α) (z : Sig S L α) (s : Shape S.Site) : Prop where
  get : ∃ r, W.Exposes r z s
  install : vars z ⊆ used W.tape → ∀ r ∈ rows S L, r ∉ used W.tape →
    W.eng.cost W.c (W.tape + {.split r z s}) = W.eng.cost W.c W.tape

lemma Can.ready (h : W.Can 0 P)
    (step : ∀ u, P u → vars z ⊆ used u ∧
      ∀ r, r ∉ used u → W.eng.cost W.c (u + {.split r z s}) = W.eng.cost W.c u) :
    W.Ready z s := by
  refine ⟨⟨_,h.split step⟩, fun phys r row fresh => le_antisymm ?_
    (W.eng.mono_split W.good _ _ _ fresh (fun x => fresh (phys x)))⟩
  rw [← add_zero (W.eng.cost _ W.tape), ← EReal.coe_zero]
  apply h.finish W.good
  · rw [Physical,used_single,Extra.vars]
    exact insert_subset row (phys.trans W.physical)
  · exact fun u ok hu => (step u hu).2 r (fun x => fresh (ok.keeps ⟨x,row⟩))

/-- Virtual tap. -/
def Tap (W : World S v α) (z : Sig S L α) (p : Line S.Site) :=
  W.Can 0 (Lit z p)

end World
end OAI.NumberTheory.RankCircuits.Virtual
