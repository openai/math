module

public import OAI.NumberTheory.RankCircuits.Sharp.Test.Decoder
public import OAI.NumberTheory.RankCircuits.DeskTheory.Vanish

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Spectrum NumberField

namespace Stage

lemma Hue.closed {K : Type} [Field K] {R : Stage K} (h : R.Hue)
    {x y : R.A} (hx : R.Pos x) (hy : R.Pos y)
    (x' : h.ink.On x) (y' : h.ink.On y) :
    h.ink.On (x*y) := by
  intro p
  refine ((Form.mul.post (Blade.slice p.i)).double
    (fun _ _ => p.loc _) hx hy).port ?_
  intro i j a b e
  apply Port.ok.slice
  by_cases ha : 0 < a
  · exact h.ideal (x' ⟨i,a,ha,e.left⟩) _
  · rw [mul_comm]
    exact h.ideal (y' ⟨j,b,by cash [e.eq,p.pos],e.right⟩) _

end Stage

namespace Radio

variable {K : Type} [Field K] [NumberField K] [IsGalois ℚ K]
  {S : Scene} {p : Nat.Primes} {α : Type} [Finite α]
  (u : Radio K S p α)

variable (h : u.R.Hue)

def still : Subalgebra K (α → K) where
  carrier := {x | h.ink.On (u.tune x)}
  add_mem' := by
    simp only [Set.mem_ofPred_eq,map_add]
    intro _ _; exact Stage.Port.On.add
  mul_mem' := by
    simp only [Set.mem_ofPred_eq,map_mul]
    intro x y; exact h.closed (u.tune_pos x) (u.tune_pos y)
  algebraMap_mem' c := by
    simp only [Set.mem_ofPred_eq,map_smul,map_one, Algebra.algebraMap_eq_smul_one]
    exact Stage.Port.On.one.smul h.ideal.scalar _

def Blind (a b : α) := ∀ x ∈ u.still h, x a = x b

def Frozen {β : Type*} (x : α → β) := ∀ ⦃a b⦄, u.Blind h a b → x a = x b

lemma Frozen.comp {β γ : Type*} {u} {h} {x : α → β}
    (hx : (u : Radio K S p α).Frozen h x) (f : β → γ) :
    u.Frozen h (f ∘ x) :=
  fun _ _ g => congrArg f (hx g)

lemma frozen_tune (x : α → K) : u.Frozen h x ↔ h.ink.On (u.tune x) := by
  refine ⟨fun hx => DeskTheory.Proof.mem_of_sep (u.still h) x ?_,
    fun hx _ _ g => g x hx⟩
  intro a b e
  by_contra! hn
  exact e (hx hn)

lemma frozen_oa (x : α → 𝓞 K) : u.Frozen h x ↔ h.ink.On (u.hear x) :=
  (show u.Frozen h x ↔ u.Frozen h (fun a => (x a : K)) from
    ⟨(·.comp _),fun p _ _ g => Subtype.ext (p g)⟩).trans (u.frozen_tune h _)

lemma like (x y : α → 𝓞 K) :
    h.Like (u.hear x) (u.hear y) ↔ u.Frozen h (x-y) := by
  rw [frozen_oa,map_sub]; rfl

lemma frozen_split (x y : α → K) {l : Line} {a b : ℝ} (e : -b < a)
    (hx : u.R.Slope l a (u.tune x)) (hy : u.R.Slope (-l) b (u.tune y))
    (hz : u.Frozen h (x+y)) : u.Frozen h x := by
  obtain ⟨t,lt,gt⟩ := exists_between e
  rw [frozen_tune,map_add] at hz
  rw [frozen_tune]
  intro o
  rw [Stage.matches_split hx hy gt lt o]
  exact h.all _ (hz o) t

abbrev zero : u.R.Hue := Stage.Hue.zero _

lemma frozen_vanish_int (x : α → 𝓞 K) :
    u.Frozen u.zero x ↔ u.w.Vanish x := by
  rw [u.frozen_oa]
  change (⊥ : u.R.Port).On _ ↔ _
  rw [Stage.Port.stable_bot.on_iff]
  simp only [Stage.Port.bot_iff]
  constructor
  · refine fun g => World.vanish_of_sep u.pos ?_
    intro F a b e
    obtain ⟨i,hi⟩ := not_forall.mp (mt coeff_ext e)
    exact ⟨fun a => coeff i (x a),hi,
      fun U hu p => (u.ehear_zero F U x).mp (g F U hu p) i⟩
  · exact fun g F U hu p => (u.ehear_zero F U x).mpr
      (fun i => g F U hu p (fun v => coeff i v))

lemma codec (Z : Type*) [Inhabited Z] {β : Type} (x : α → β) :
    ∃ enc : β → 𝓞 K,
      (u.Frozen h x ↔ u.Frozen h (enc ∘ x)) ∧
      ∀ l : β → Z, ∃ g : 𝓞 K → Z, l ∘ x = g ∘ (enc ∘ x) := by
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat (Set.range x)
  let e : Set.range x ↪ 𝓞 K :=
    Function.Embedding.trans ⟨f,hf⟩ (Infinite.natEmbedding _)
  let enc := Function.extend Subtype.val e (fun _ => 0)
  have eq a : enc (x a) = e (Set.rangeFactorization x a) :=
    Subtype.val_injective.extend_apply _ _ (Set.rangeFactorization x a)
  refine ⟨enc,⟨(·.comp _),?_⟩,fun l => ?_⟩
  · intro g a b hb
    have := g hb
    rw [Function.comp_apply,Function.comp_apply,eq,eq] at this
    exact congrArg Subtype.val (e.injective this)
  · exact ⟨Function.extend e (l ∘ Subtype.val) (fun _ => default), funext fun a => by
      rw [Function.comp_apply, Function.comp_apply, Function.comp_apply,eq,e.injective.extend_apply]
      rfl⟩

lemma frozen_vanish {β : Type} (x : α → β) :
    u.Frozen u.zero x ↔ u.w.Vanish x := by
  let : Inhabited (Ainf p) := ⟨0⟩
  obtain ⟨enc,hx,e⟩ := u.codec u.zero (Ainf p) x
  rw [hx,u.frozen_vanish_int]
  refine ⟨fun g F U hu hp l => ?_, (·.comp _)⟩
  obtain ⟨z,eq⟩ := e l
  rw [eq]
  exact g F U hu hp z

lemma Decoder.frozen_quiet {u : Radio K S Encoder.two α}
    {ϖ : 𝓞 K} {r : ℕ} (d : u.Decoder ϖ r) {β : Type} (x : α → β) :
    u.Frozen d.hue x ↔ u.w.Quiet x := by
  let : Inhabited (Ainf Encoder.two) := ⟨0⟩
  obtain ⟨enc,hx,e⟩ := u.codec d.hue (Ainf Encoder.two) x
  rw [hx,u.frozen_oa,d.ink_iff]
  refine ⟨fun g l k => ?_, fun g l k => g (l ∘ enc) k⟩
  obtain ⟨z,eq⟩ := e l
  rw [eq]
  exact g z k

end Radio

end OAI.NumberTheory.RankCircuits.Sharp
