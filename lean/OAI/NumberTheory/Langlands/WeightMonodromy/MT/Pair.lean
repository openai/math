module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Book
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Splits

/-!
# Products and relabeling of tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

variable {G : Geo finiteKit} {B : Bank} {A : AL} {X Y : L} {b c : Board}

lemma Ready.shrink {x : State B.geo X} {n : X → Ω} {h} (hx : Ready B c h x n)
    (hbc : b ≤ c) : Ready B b h x n :=
  ⟨hx.nonneg,hx.low,fun t ht => hx.actual t (rear_mono hbc ht)⟩

lemma Ready.give {x : State B.geo X} {y : State B.geo Y} {n : X → Ω} {m : Y → Ω} {h}
    (hx : Ready B b h x n) (hc : Cedes b.slots x n y m)
    (hy : LowAll y 0) : Ready B b h y m :=
  ⟨hx.nonneg,hy,fun t ht => hc.sees (rear_reads t ht) (hx.actual t ht)⟩

lemma Ready.improve {x y : State B.geo X} {n : X → Ω} {h}
    (hx : Ready B b h x n) (hy : Improves y x) : Ready B b h y n :=
  hx.give (fun _ r _ _ => hy r _) (hy.low hx.low)

lemma Actual.improve {x y : State G X} {n : X → Ω} {Q}
    (hx : Actual x n Q) (hy : Improves y x) : Actual y n Q :=
  fun t ht => hy.sees (hx t ht)

namespace Tape

variable {s t u : Set Slot} (T : Tape s) (U : Tape t)

section prod

variable (hu : u = s ∪ t) (hd : Disjoint s t)

lemma prod_comp_left {α : Type*} {f : Ω → α} (hf : ReadsOnly s f) :
    f ∘ (T.prod U hu hd).draw = fun a => (f ∘ T.draw) a.1 :=
  funext fun _ => prod_apply_left _ _ _ _ _ hf

lemma prod_comp_right {α : Type*} {f : Ω → α} (hf : ReadsOnly t f) :
    f ∘ (T.prod U hu hd).draw = fun a => (f ∘ U.draw) a.2 :=
  funext fun _ => prod_apply_right _ _ _ _ _ hf

lemma cedes_left (x : State G T.A.lab) (y : State G U.A.lab) :
    Cedes s x T.draw (x ⊗ₑ y) (T.prod U hu hd).draw := by
  intro A r f hf
  rw [prod_comp_left _ _ _ _ hf]
  exact (miss_tens_fst _ x y (f ∘ T.draw)).le

lemma cedes_right (x : State G T.A.lab) (y : State G U.A.lab) :
    Cedes t y U.draw (x ⊗ₑ y) (T.prod U hu hd).draw := by
  intro A r f hf
  rw [prod_comp_right _ _ _ _ hf]
  exact (miss_tens_snd _ x y (f ∘ U.draw)).le

variable [FiniteAPI G] (x : State G (T.A.lab.prod U.A.lab))

lemma cedes_fst : Cedes s x (T.prod U hu hd).draw (grade x).1 T.draw := by
  intro A r f hf
  rw [prod_comp_left _ _ _ _ hf]
  exact miss_fst ..

lemma cedes_snd : Cedes t x (T.prod U hu hd).draw (grade x).2 U.draw := by
  intro A r f hf
  rw [prod_comp_right _ _ _ _ hf]
  exact miss_snd ..

end prod

section gate

variable (R : Tape s)

lemma cedes_gate (x : State G T.A.lab) :
    Cedes s x T.draw (push (T.gate R) x) R.draw := by
  intro A r f hf
  have e : (f ∘ R.draw) ∘ T.gate R = f ∘ T.draw := funext (T.gate_apply R hf)
  rw [miss_push,e]

end gate

/-- A piece recovering a sub-tape. -/
def Projects (p : Piece U.A.lab T.A.lab) : Prop :=
  ∀ a i, i ∈ s → U.draw a i = T.draw (p a) i

lemma projects_all : T.Projects T (.all _) := fun _ _ _ => rfl

lemma projects_left (hu : u = s ∪ t) (hd : Disjoint s t) :
    T.Projects (T.prod U hu hd) (.fst T.A.lab U.A.lab) :=
  prod_draw_left T U hu hd

variable {T U} {p : Piece U.A.lab T.A.lab}

lemma Projects.comp {α : Type*} (hp : T.Projects U p)
    {f : Ω → α} (hf : ReadsOnly s f) : f ∘ U.draw = (f ∘ T.draw) ∘ p :=
  funext fun a => hf.dependsOn (hp a)

lemma Projects.trans {V : Tape u} {q : Piece V.A.lab U.A.lab}
    (hp : T.Projects U p) (hq : U.Projects V q) (hs : s ⊆ t) :
    T.Projects V (p.comp q) :=
  fun a i hi => (hq a i (hs hi)).trans (hp _ _ hi)

lemma Projects.pull (R : Tape t) (hp : T.Projects U p) (hs : s ⊆ t) :
    T.Projects R (p.pull (R.gate U)) :=
  fun a i hi => (R.gate_draw U a i (hs hi)).symm.trans (hp _ _ hi)

end Tape

section

variable (T : Tape b.slots) (U : Tape c.slots)
    (hd : Disjoint b.slots c.slots)

lemma Ready.prod [B.OK] [TapAPI B] {x : T.Space B} {y : U.Space B} {h}
    (hx : Ready B b h x T.draw) (hy : Ready B c h y U.draw) :
    Ready B (b ⊔ c) h (x ⊗ₑ y) (T.prod U (Board.slots_sup b c) hd).draw := by
  have hl := low_tens (B := B) hx.low hy.low
  have rx := hx.give (T.cedes_left U (Board.slots_sup b c) hd x y) hl
  have ry := hy.give (T.cedes_right U (Board.slots_sup b c) hd x y) hl
  refine ⟨hx.nonneg,hl,?_⟩
  rw [rear_sup]
  exact fun t ht => ht.elim (rx.actual t) (ry.actual t)

variable [FiniteAPI B.geo] {x : State B.geo (T.A.lab.prod U.A.lab)} {h : ℝ}

lemma Ready.prod_fst (hx : Ready B (b ⊔ c) h x (T.prod U (Board.slots_sup b c) hd).draw) :
    Ready B b h (grade x).1 T.draw :=
  (hx.shrink le_sup_left).give (T.cedes_fst ..) (low_grade_fst hx.low)

lemma Ready.prod_snd (hx : Ready B (b ⊔ c) h x (T.prod U (Board.slots_sup b c) hd).draw) :
    Ready B c h (grade x).2 U.draw :=
  (hx.shrink le_sup_right).give (T.cedes_snd ..) (low_grade_snd hx.low)

end

lemma transfer_gate (T U : Tape b.slots) (h : ℝ) (z : T.Space B) :
    Transfer B b.slots T h z U h (push (T.gate U) z) := by
  refine ⟨push (T.gate U),fun x y => (dist_push _ x y).le,T.cedes_gate U,?_⟩
  intro x hx
  exact ⟨hx.give (T.cedes_gate ..) (low_push _ hx.low), fun _ _ => by rw [bill_push]⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
