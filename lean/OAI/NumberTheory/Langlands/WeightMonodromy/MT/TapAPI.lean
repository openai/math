module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Bank.Laws
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Sound

import Mathlib.Data.ZMod.Basic

/-!
# Tap calculus (interface)

Consequences of `B.OK` by EN and finite meter calculus.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Analysis.Langlands.Square Filter

class TapAPI (B : Bank) : Prop where
  /-- Nonlinear computation at true taps. -/
  sees_tap {p} (hp : IsTap p) {A : AL} {X : L}
      {x : State B.geo X} {f : X → A} (h : Sees (B.shade A p) x f)
      (C : AL) (e : A → C) :
    Sees (B.shade C p) x (e ∘ f)

  /-- Join two angular readings. -/
  read_sup {p q} (hp : Reg p) (hq : Reg q) {m : Model B}
      {A : AL} {f : Ω → A} (h : m.Read (B.shade A p) f) (k : m.Read (B.shade A q) f) :
    m.Read (B.shade A (p ⊔ q)) f

  /-- Rear supply. -/
  typeOn {m : Model B} {s} (hs : Region s)
      {A : AL} {f : Ω → A} (h : m.Clear sᶜ f) :
    m.TypeOn s f

  /-- Fragment insertion at a finite height with exact recovery. -/
  insert {s : Cut} (hs : MeasurableSet s) {h} (hh : 0 ≤ h)
      {X : L} {x : State B.geo X} (hx : LowAll x 0) (A : AL) (f : X → A) :
    ∃ y : State B.geo (X.prod A.lab), LowAll y 0 ∧
      Sees (B.screen A sᶜ h) y (fun a => a.2) ∧
      Sees (B.screen A s h) y (fun a => f a.1 - a.2) ∧
      ∀ {D : AL} (t : Em B.geo D) (g : X → D),
        miss t y (fun a => g a.1) = miss t x g

  /-- Logical fragment. For a paying (`Uses`) fragment use `frag`. -/
  split {s : Cut} (hs : MeasurableSet s) {m : Model B}
      {A : AL} {f : Ω → A} (h : m.Read (Em.c B.geo A 0) f) :
    ∃ g : Ω → A, m.Clear sᶜ g ∧ m.Clear s (fun ω => f ω - g ω)

namespace Model

variable {B : Bank} [FiniteAPI B.geo]
    {p q : Profile} {s t : Cut} {m : Model B} {A : AL}
    {X Y : Type*} {f : Ω → X}

section

variable [B.OK]

lemma Tap.mono (h : m.Tap p f) (hp : Reg p) (hq : Reg q) (he : q ≤ᵐ[ω] p) :
    m.Tap q f :=
  ⟨h.cyl,fun A e => (h.read A e).mono (B.shade_mono A hq hp he)⟩

omit [FiniteAPI B.geo] in
lemma tap_zero (m : Model B) {S} (h : Uses S f) :
    m.Tap (fun _ => 0) f := by
  refine ⟨h.cyl, fun A e => ?_⟩
  rw [Bank.shade_const]
  exact ⟨h.cyl.map e,m.low A _ ((h.map e).mono (Set.subset_univ _))⟩

lemma TypeOn.mono_ae (h : m.TypeOn s f)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (he : s ≤ᵐ[ω] t) :
    m.TypeOn t f := by
  intro a ha
  refine (h a ha).mono (reg_patch hs.compl _) (reg_patch ht.compl _) ?_
  filter_upwards [he] with z hz
  change z ∈ s → z ∈ t at hz
  by_cases zs : z ∈ s
  · simp [patch,zs,hz zs]
  by_cases zt : z ∈ t <;> simp [patch,zs,zt,ha]

end

lemma tap_const (m : Model B) (p : Profile) (x : X) :
    m.Tap p (fun _ => x) :=
  ⟨ReadsOnly.const _,fun _ _ => read_const ..⟩

section

variable [TapAPI B]

lemma Read.tap (hp : IsTap p) {g : Ω → A}
    (h : m.Read (B.shade A p) g) :
    m.Tap p g :=
  ⟨h.cyl, fun C e => h.yields (h.cyl.map e) fun _ ht =>
    TapAPI.sees_tap hp ht C e⟩

omit [FiniteAPI B.geo] in
lemma Tap.sup (h : m.Tap p f) (k : m.Tap q f) (hp : Reg p) (hq : Reg q) :
    m.Tap (p ⊔ q) f :=
  ⟨h.cyl,fun A e => TapAPI.read_sup hp hq (h.read A e) (k.read A e)⟩

omit [FiniteAPI B.geo] in
lemma Clear.typeOn {α : Type} [AddCommGroup α] [Finite α] {g : Ω → α}
    (h : m.Clear sᶜ g) (hs : Region s) :
    m.TypeOn s g := TapAPI.typeOn (A := labOf α) hs h

omit [FiniteAPI B.geo] in
lemma typeOn_leaf (m : Model B) (i : ℕ) (hs : Region s)
    (α : Type) [AddCommGroup α] [Finite α] :
    m.TypeOn s (leaf i s α) :=
  (m.clear_leaf i hs.meas α).typeOn hs

end

lemma Read.pair_shade [B.OK] (hp : Reg p)
    {C : AL} {a : Ω → A} {b : Ω → C}
    (ha : m.Read (B.shade A p) a)
    (hb : m.Read (B.shade C p) b) :
    m.Read (B.shade (A.prod C) p) (fun ω => (a ω, b ω)) := by
  let l : A →+ A.prod C := AddMonoidHom.inl A C
  let r : C →+ A.prod C := AddMonoidHom.inr A C
  have e := (ha.comp l (B.shade_additive A _ hp l)).add
    (hb.comp r (B.shade_additive C _ hp r))
  have hω : ∀ ω, (a ω,b ω) = l (a ω) + r (b ω) := by
    intro ω
    change _ = (a ω + 0, 0 + b ω)
    rw [add_zero,zero_add]
  rw [funext hω]
  exact e

end Model

lemma ReadsOnly.code {X : Type*} {f : Ω → X} (h : Cyl f) :
    ∃ (A : AL) (e : X → A) (d : A → X),
      Nat.card A = Nat.card (Set.range f) ∧ ∀ ω, d (e (f ω)) = f ω := by
  classical
  let S := Set.range f
  let : Fintype S := h.finite_range.fintype
  let n := Fintype.card S
  have : NeZero n := by
    have : Nonempty S := ⟨⟨f 0, 0, rfl⟩⟩
    exact ⟨Fintype.card_pos.ne'⟩
  let e : S ≃ ZMod n := Fintype.equivOfCardEq (ZMod.card n).symm
  refine ⟨labOf (ZMod n),fun x => if hx : x ∈ S then e ⟨x,hx⟩ else 0,
    fun a => (e.symm a).1,Nat.card_congr e.symm,fun ω => ?_⟩
  dsimp only
  rw [dite_eq_left (show f ω ∈ S from ⟨ω,rfl⟩), Equiv.symm_apply_apply]

namespace Model

variable {B : Bank} [FiniteAPI B.geo] [B.OK] [TapAPI B]
  {X Y : Type*} {m : Model B} {f : Ω → X} {g : Ω → Y}

lemma Tap.pair {p} (hf : m.Tap p f) (hg : m.Tap p g)
    (hp : IsTap p) :
    m.Tap p (fun ω => (f ω,g ω)) := by
  obtain ⟨A,a,d,_,e⟩ := hf.cyl.code
  obtain ⟨C,b,d',_,e'⟩ := hg.cyl.code
  have h := Read.pair_shade hp.reg (hf.read A a) (hg.read C b)
  simpa only [e,e'] using (h.tap hp).map (fun z => (d z.1,d' z.2))

lemma TypeOn.pair {s} (hf : m.TypeOn s f) (hg : m.TypeOn s g)
    (hs : Region s) :
    m.TypeOn s (fun ω => (f ω,g ω)) := by
  obtain ⟨A,a,d,_,e⟩ := hf.cyl.code
  obtain ⟨C,b,d',_,e'⟩ := hg.cyl.code
  have h : m.TypeOn s (fun ω => (a (f ω),b (g ω))) := by
    refine TapAPI.typeOn (A := A.prod C) hs ?_
    intro t ht
    exact Read.pair_shade (reg_patch hs.meas.compl t)
      ((hf t ht).read A a) ((hg t ht).read C b)
  simpa only [e,e'] using h.map (fun z => (d z.1,d' z.2))

lemma Hot.pair (hf : m.Hot f) (hg : m.Hot g) :
    m.Hot (fun ω => (f ω,g ω)) :=
  fun c => (hf c).pair (hg c) (IsTap.const c)

end Model

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
