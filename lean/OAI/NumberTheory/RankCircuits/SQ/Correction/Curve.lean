/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.SQ.Correction.Carry
public import OAI.NumberTheory.RankCircuits.SQ.RichPenalty

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.SQ.Correction

open Growth NSA Tally HX
open scoped Classical

set_option synthInstance.maxSize 4096

open Square Square.Curve
open HX.Obj
open scoped HX.Sizes

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t} {q : Correction t}
variable {X Y Z : C.Obj} {X' Y' Z' : HPrime → H.Obj}

namespace Port

def prod (P Q : q.Port H) : q.Port H where
  atPrime i := P.atPrime i ×ₕ Q.atPrime i
  legal₀ := by legal
  mod_at i := by
    rw [dim_prod]
    rtrop only [P.mod_at i, Q.mod_at i]

@[legal] theorem legal_prod : Legal (@prod G _ H t q) := by unfold prod; legal

end Port

namespace Label

def cost (a : q.Label W X X') (U : X.Sub) : G.R := penalty q.c (a.reading U)

def mark (a : q.Label W X X') (U : X.Sub) : G.R := a.raw.mark U - a.cost U

def red (a : q.Label W X X') := a.raw.red

def prod (a : q.Label W X X') (b : q.Label W Y Y') :
    q.Label W (X ×ₕ Y) (fun p => X' p ×ₕ Y' p) where
  raw := a.raw ×ᵥ b.raw
  port := a.port.prod b.port
  sensor s i := (a.sensor s i).prod (b.sensor s i)
  sensorsLegal := by
    have : Legal X' := a.legal_hot
    have : Legal Y' := b.legal_hot
    legal

@[legal] theorem legal_cost : Legal (@cost G _ C _ H t W q) := by unfold cost; legal
@[legal] theorem legal_mark : Legal (@mark G _ C _ H t W q) := by unfold mark; legal
@[legal] theorem legal_red : Legal (@red G _ C _ H t W q) := by unfold red; legal
@[legal] theorem legal_prod : Legal (@prod G _ C _ H t W q) := by unfold prod; legal

def Arrow (a : q.Label W X X') (b : q.Label W Y Y')
    (f : X ⟶ₕ Y) (f' : ∀ p, X' p ⟶ₕ Y' p) : Prop :=
  a.raw.Arrow b.raw f f' ∧ ∃ g : a.port.Map b.port, Legal g ∧
    ∀ s i, (g i).comp (a.sensor s i) = (b.sensor s i).comp (f' (q.prime i))

attribute [rich_unfold] Port.peek Port.read reading

@[rich] theorem penalty_cost {I : NSA.Obj.{3}}
    {x : I → C.Obj} {y : I → HPrime → H.Obj}
    {a : ∀ i, q.Label W (x i) (y i)} {U : ∀ i, (x i).Sub}
    (hx : Petit x) (hy : Petit y) (ha : Petit a) (hu : Richly U) :
    Penalty (fun i => (a i).cost (U i)) := by
  have := W.warm
  unfold cost
  rich

end Label

/-- Corrected work curve. -/
def curve (q : Correction t) (W : Curve C H t) : Curve C H q.roof where
  Bundle := q.Label W
  space := q.labelSpace W
  mark' := Label.mark
  red' := Label.red
  prod' := Label.prod
  Arrow' := Label.Arrow
  legal_hot' := Label.legal_hot
  legal_mark' := Label.legal_mark
  legal_red' := Label.legal_red
  legal_prod' := Label.legal_prod
  fertile := W.fertile
  warm := W.warm
  reward_mark' := by unfold Label.mark; rich
  rich_red' := by unfold Label.red; rich

namespace Label

def out (a : q.Label W X X') : (q.curve W).Bundle X X' := a

@[legal] theorem legal_out : Legal (@out G _ C _ H t W q) := by
  legal_intro I A hA A' hA' a ha; exact ha

variable (a : q.Label W X X') (b : q.Label W Y Y')

theorem cost_nonneg (U : X.Sub) : 0 ≤ a.cost U :=
  penalty_nonneg q.nn _ (a.legal_reading_at U)

theorem cost_le_full (U : X.Sub) : a.cost U ≤ q.c * a.port.total.dim :=
  penalty_le_full _ _ (a.legal_reading_at U)

theorem mod_cost (U : X.Sub) : t.r.Mod (a.cost U) := by
  rtrop only [a.cost_nonneg U, a.cost_le_full U, q.nn, q.le_one, a.port.mod_total]

theorem mark_out (U : X.Sub) : a.out.mark U = a.mark U := rfl
theorem red_out : a.out.red = a.raw.red := rfl
theorem prod_out : (a.out ×ᵥ b.out) = (a.prod b).out := rfl

theorem rebate_out (f : X ⟶ₕ Y) (U : X.Sub) (V : Y.Sub) :
    a.out.rebate b.out f U V + q.credit a.raw b.raw f U V = a.raw.rebate b.raw f U V :=
  q.credit_add a.raw b.raw f U V

theorem spec_iff (p : HPrime) (f : X ⟶ₕ Y) (f' : X' p ⟶ₕ Y' p) :
    a.out.Spec b.out p f f' ↔ a.raw.Spec b.raw p f f' := by
  constructor <;> intro h <;> exact ⟨h.mem,h.graph⟩

variable [W.Sound]

theorem cost_bot : a.cost ⊥ = 0 := by
  rw [cost, show a.reading ⊥ = fun _ => ⊥ from funext fun _ => Port.read_bot ..,
    penalty_bot q.nn]

theorem mark_bot : a.mark ⊥ = 0 := by rw [mark, cost_bot, a.raw.mark_bot, sub_zero]

theorem mark_top : t.r.Mod (a.mark ⊤) := by
  unfold mark
  rtrop only [a.raw.mark_top, a.mod_cost ⊤]

theorem mark_upper (U : X.Sub) : t.r.Mod (max (a.mark U) 0) := by
  unfold mark
  rtrop only [a.raw.mark_upper U, a.cost_nonneg U]

theorem arrow_zero : a.Arrow b 0 (fun _ => 0) :=
  ⟨a.raw.arrow_zero _, (fun _ => 0), by legal, fun _ _ => by ext; simp⟩

theorem arrow_id : a.Arrow a (Hom.id _) (fun _ => Hom.id _) :=
  ⟨a.raw.arrow_id, (fun _ => Hom.id _), by legal, fun _ _ => by simp⟩

theorem arrow_inl : a.Arrow (a.prod b) (Hom.inl X Y) (fun _ => Hom.inl _ _) :=
  ⟨a.raw.arrow_inl b.raw, (fun i => Hom.inl (a.port.atPrime i) (b.port.atPrime i)),
    by legal, fun _ _ => by apply Hom.ext; intro x; simp [prod, Port.prod]⟩

theorem arrow_inr : b.Arrow (a.prod b) (Hom.inr X Y) (fun _ => Hom.inr _ _) :=
  ⟨a.raw.arrow_inr b.raw, (fun i => Hom.inr (a.port.atPrime i) (b.port.atPrime i)),
    by legal, fun _ _ => by apply Hom.ext; intro x; simp [prod, Port.prod]⟩

theorem arrow_fst : (a.prod b).Arrow a (Hom.fst X Y) (fun _ => Hom.fst _ _) :=
  ⟨a.raw.arrow_fst b.raw, (fun i => Hom.fst (a.port.atPrime i) (b.port.atPrime i)),
    by legal, fun _ _ => by apply Hom.ext; intro x; simp [prod, Port.prod]⟩

theorem arrow_snd : (a.prod b).Arrow b (Hom.snd X Y) (fun _ => Hom.snd _ _) :=
  ⟨a.raw.arrow_snd b.raw, (fun i => Hom.snd (a.port.atPrime i) (b.port.atPrime i)),
    by legal, fun _ _ => by apply Hom.ext; intro x; simp [prod, Port.prod]⟩

variable {a b} {c : q.Label W Z Z'}
  {f : X ⟶ₕ Y} {f' : ∀ p, X' p ⟶ₕ Y' p}

theorem Arrow.add {g g'} (h : a.Arrow b f f') (k : a.Arrow b g g') :
    a.Arrow b (f+g) (fun p => f' p + g' p) := by
  obtain ⟨hf,g₁,h₁,e₁⟩ := h
  obtain ⟨hg,g₂,h₂,e₂⟩ := k
  refine ⟨hf.add hg, fun i => g₁ i + g₂ i, by legal, fun s i => Hom.ext fun x => ?_⟩
  simpa using congrArg₂ (·+·) (Hom.congr (e₁ s i) x) (Hom.congr (e₂ s i) x)

theorem Arrow.neg (h : a.Arrow b f f') :
    a.Arrow b (-f) (fun p => -f' p) := by
  obtain ⟨hf,g,hg,e⟩ := h
  refine ⟨hf.neg, fun i => -g i, by legal, fun s i => Hom.ext fun x => ?_⟩
  simpa using congrArg (-·) (Hom.congr (e s i) x)

theorem Arrow.comp {g g'} (k : b.Arrow c g g') (h : a.Arrow b f f') :
    a.Arrow c (g.comp f) (fun p => (g' p).comp (f' p)) := by
  obtain ⟨hf,g₁,h₁,e₁⟩ := h
  obtain ⟨hg,g₂,h₂,e₂⟩ := k
  refine ⟨hg.comp hf, fun i => (g₂ i).comp (g₁ i), by legal, fun s i => ?_⟩
  rw [Hom.comp_assoc, e₁, ← Hom.comp_assoc, e₂, Hom.comp_assoc]

end Label

instance [W.Sound] : (q.curve W).Sound where
  mod_dim a := (Label.raw a).mod_dim
  mark_bot a := Label.mark_bot a
  mark_top a := Label.mark_top a
  mark_upper a := Label.mark_upper a
  red_top a := (Label.raw a).red_top
  dim_red a := (Label.raw a).dim_red
  red_mono a := (Label.raw a).red_mono
  arrow_zero a b := Label.arrow_zero a b
  arrow_add := Label.Arrow.add
  arrow_neg := Label.Arrow.neg
  arrow_id a := Label.arrow_id a
  arrow_comp := Label.Arrow.comp
  arrow_inl a b := Label.arrow_inl a b
  arrow_inr a b := Label.arrow_inr a b
  arrow_fst a b := Label.arrow_fst a b
  arrow_snd a b := Label.arrow_snd a b
  arrow_red h := h.1.red

instance [H.Rolls] [W.IsFree] : (q.curve W).IsFree where
  free_red a := (Label.raw a).free_red

theorem Port.tiny_error (P : q.Port H) : t.h.Tiny (HP.error P.total.dim) := by
  unfold HP.error HP.size
  rtrop only [P.mod_total]

namespace Label

/-- Our pole transfer criterion: one port map carrying across all samples. -/
def Compatible (a : q.Label W X X') (b : q.Label W Y Y') (f : X ⟶ₕ Y) : Prop :=
  ∃ g, ∀ s, Carries a.raw (a.sensor s) b.raw (b.sensor s) f g

theorem legal_sensor_at (a : q.Label W X X') (s : q.samples) :
    Legal (a.sensor s) := by
  have : Legal X' := a.legal_hot; legal

variable {a : q.Label W X X'} {b : q.Label W Y Y'}
  {f : X ⟶ₕ Y} {f' : ∀ p, X' p ⟶ₕ Y' p}

theorem Arrow.compatible [W.Sound] (h : a.Arrow b f f') : a.Compatible b f := by
  obtain ⟨hf,g,hg,e⟩ := h
  exact ⟨g, fun s => ⟨fun i => ⟨_, hf.spec (q.mem i), e s i⟩, hg,
    a.legal_sensor_at s, b.legal_sensor_at s⟩⟩

theorem Compatible.grade_cost [W.Sound] (h : a.Compatible b f) (U : X.Sub) (V : Y.Sub) :
    a.cost (f.stop U V) + b.cost (f.pass U V)
      ≤ₐ[t.h.v] a.cost U + b.cost V + q.credit a.raw b.raw f U V := by
  obtain ⟨g,hg⟩ := h
  have : Legal X' := a.legal_hot
  have : Legal Y' := b.legal_hot
  have key := penalty_grade q.c (Hom.block g)
    (a.reading U) (b.reading V) (a.reading (f.stop U V)) (b.reading (f.pass U V))
    (q.credit a.raw b.raw f U V) fun s => by
      unfold reading
      rw [Sub.leak_eq_zero.mpr ((hg s).stop U V), zero_add]
      exact (hg s).pass U V
  unfold cost
  rtrop only [key, a.port.tiny_error, b.port.tiny_error]

theorem Arrow.grade_mark [W.Graded] (h : a.Arrow b f f') (U : X.Sub) (V : Y.Sub)
    (hu : t.h.Mod (a.mark U)) (hv : t.h.Mod (b.mark V)) :
    a.mark U + b.mark V + a.out.rebate b.out f U V
      ≤ₐ[t.h.v] a.mark (f.stop U V) + b.mark (f.pass U V) := by
  unfold mark at *
  have raw := Graded.grade_mark h.1 U V
    (by rtrop only [hu,a.mod_cost U]) (by rtrop only [hv,b.mod_cost V])
  rtrop only [raw, h.compatible.grade_cost U V, a.rebate_out b f U V]

end Label

instance [W.Graded] : (q.curve W).Graded where
  grade_mark := Label.Arrow.grade_mark

end OAI.NumberTheory.RankCircuits.SQ.Correction
