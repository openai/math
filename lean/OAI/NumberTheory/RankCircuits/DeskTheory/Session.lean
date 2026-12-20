module

public import OAI.NumberTheory.RankCircuits.DeskTheory.Lab
public import OAI.NumberTheory.RankCircuits.Spectrum.Arena
public import OAI.NumberTheory.RankCircuits.WAPI

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

abbrev Exams (S : Scene) (v : FinPlace K) (Ω : Type) :=
  Multiset (ATest S (Cp v.1) Ω)

/-- Spectral session consisting of a configuration with installed probe tests. -/
@[ext] structure Session (S : Scene) (v : FinPlace K) (Ω : Type) where
  c : Config S K Ω
  ts : Exams S v Ω

namespace Session

variable {x y z : Session S v Ω} {y' : Session S v Ω'} {h : ℝ} {a : Ω → α}

omit [NumberField K] in
/-- Session validity at an exposed port. -/
structure Open (x : Session S v Ω) (h : ℝ) (a : Ω → α) : Prop where
  valid : Spectrum.Valid x.c x.ts
  held : x.c.Holds (S.core h) a

def Sub (x y : Session S v Ω) : Prop :=
  (∃ d, y.c = x.c + d) ∧ (∃ us, y.ts = x.ts + us)

/-- Shift-pullback extension. -/
structure Grows (x : Session S v Ω) (f : Ω' → Ω) (m : ℝ) (y : Session S v Ω') : Prop where
  surj : Function.Surjective f
  cfg : ∃ d, y.c = Config.pull f (Config.shift m x.c) + d
  exams : ∃ us, y.ts = (x.ts.map (ATest.shift m)).map (ATest.pull f) + us

def ask (x : Session S v Ω) (us : Exams S v Ω) : Session S v Ω := ⟨x.c,x.ts + us⟩

def put (x : Session S v Ω) (c : Config S K Ω) : Session S v Ω := ⟨x.c + c,x.ts⟩

abbrev valid (x : Session S v Ω) := Spectrum.Valid x.c x.ts

section
omit [NumberField K]

lemma Open.comp (hx : x.Open h a) (f : α → β) : x.Open h (f ∘ a) :=
  ⟨hx.valid,hx.held.comp f⟩

lemma Open.word (hx : x.Open h a) (u : Word S (Cp v.1) α) :
    (u.map a).All (x.c.Holds (S.core h)) :=
  (Word.all_map ..).mpr (Word.all_of_forall (fun _ => hx.held.comp _) _)

lemma Open.grows {f m} (hx : x.Open h a) (g : x.Grows f m y') (vy : y'.valid) :
    y'.Open (h+m) (a ∘ f) := by
  obtain ⟨d,hc⟩ := g.cfg
  refine ⟨vy,?_⟩
  rw [hc, ← Scene.shift_core]
  exact ((hx.held.shift m).pull f).add

lemma Sub.refl (x : Session S v Ω) : x.Sub x := ⟨⟨0,by simp⟩,⟨0,by simp⟩⟩

lemma Sub.trans (a : x.Sub y) (b : y.Sub z) : x.Sub z := by
  obtain ⟨⟨d,d'⟩,u,u'⟩ := a
  obtain ⟨⟨e,e'⟩,w,w'⟩ := b
  exact ⟨⟨d+e,by rw [e',d',add_assoc]⟩,u+w,by rw [w',u',add_assoc]⟩

lemma Sub.grows (q : x.Sub y) : x.Grows id 0 y where
  surj := Function.surjective_id
  cfg := by rw [Config.shift_zero,Config.pull_id]; exact q.1
  exams := by
    have : ATest.pull (S := S) (L := Cp v.1) (id : Ω → Ω) = id := by ext t; simp [ATest.pull]
    have eq : ATest.shift (S := S) (L := Cp v.1) (α := Ω) 0 = id := by ext t; simp [ATest.shift]
    rw [this,eq,Multiset.map_id,Multiset.map_id]
    exact q.2

lemma Open.sub (hx : x.Open h a) (q : x.Sub y) (vy : y.valid) : y.Open h a := by
  simpa using hx.grows q.grows vy

lemma ask_sub (x : Session S v Ω) (us) : x.Sub (x.ask us) :=
  ⟨⟨0, by simp [ask]⟩,⟨us,rfl⟩⟩

lemma put_sub (x : Session S v Ω) (d) : x.Sub (x.put d) :=
  ⟨⟨d,rfl⟩,⟨0,by simp [put]⟩⟩

lemma ask_add (x : Session S v Ω) (us rs) :
    x.ask (us+rs) = (x.ask us).ask rs := by simp [ask, add_assoc]

lemma put_add (x : Session S v Ω) (d e) :
    x.put (d+e) = (x.put d).put e := by simp [put, add_assoc]

@[simp] lemma ask_zero (x : Session S v Ω) : x.ask 0 = x := by simp [ask]
@[simp] lemma put_zero (x : Session S v Ω) : x.put 0 = x := by simp [put]

lemma valid_ask (hx : x.valid) {us : Exams S v Ω} (hu : ∀ t ∈ us, t.Held x.c) :
    (x.ask us).valid :=
  ⟨hx.config, fun t ht => (Multiset.mem_add.mp ht).elim (hx.held t) (hu t)⟩

private lemma all_add {p : S.Site} {c d : Config S K Ω} {L : Type} {w : Word S L Ω}
    (h : w.All (c.Holds p)) : w.All ((c+d).Holds p) := by
  induction w with
  | leaf => exact Holds.add h
  | add _ _ i j | mul _ _ i j => exact ⟨i h.1,j h.2⟩
  | cut _ _ _ _ i => exact i h

lemma valid_put (hx : x.valid) {d : Config S K Ω} (hd : d.Good) : (x.put d).valid :=
  ⟨hx.config.add hd, fun t ht => all_add (hx.held t ht)⟩

end

variable [Finite Ω] [Nonempty Ω] [Finite Ω'] [Nonempty Ω']
variable (R : Arena C v.2)

abbrev cost (x : Session S v Ω) := R.cost x.c x.ts

def signal (x : Session S v Ω) (h : ℝ) (a : Ω → α) : Word S (Cp v.1) α → ℝ :=
  R.N x.c x.ts h ∘ Word.map a

lemma signal_comp (x : Session S v Ω) (h) (a : Ω → α) (f : α → β) (u) :
    x.signal R h a (u.map f) = x.signal R h (f ∘ a) u := by
  rw [signal,signal,Function.comp_apply,Word.map_map]; rfl

lemma Sub.cost (q : x.Sub y) (vx : x.valid) (vy : y.valid) : x.cost R ≤ y.cost R := by
  obtain ⟨⟨d,hc⟩,u,ht⟩ := q
  change Spectrum.Valid .. at vy
  unfold Session.cost
  rw [hc,ht] at vy ⊢
  exact R.mono vx vy

lemma Open.realizable (hx : x.Open h a) : Realizable.{1} (x.signal R h a) :=
  R.model hx.valid hx.held

lemma Open.world (hx : x.Open h a) : ∃ w : World S v.1 α, w.N = x.signal R h a := by
  obtain ⟨M,z,g⟩ := hx.realizable R
  exact ⟨⟨M,z⟩, funext g⟩

lemma Open.grows_signal (hx : x.Open h a) {f m} (g : x.Grows f m y') (vy : y'.valid) (u) :
    y'.signal R (h+m) (a ∘ f) u ≤ x.signal R h a u := by
  obtain ⟨d,hc⟩ := g.cfg
  obtain ⟨us,ht⟩ := g.exams
  unfold signal
  simp only [Function.comp_apply, ← Word.map_map]
  change Spectrum.Valid .. at vy
  rw [hc,ht] at vy ⊢
  exact R.extend hx.valid m g.surj (hx.word u) vy

lemma Open.sub_signal (hx : x.Open h a) (q : x.Sub y) (vy : y.valid) (u) :
    y.signal R h a u ≤ x.signal R h a u := by
  simpa using hx.grows_signal R q.grows vy u

lemma Open.transport (hx : x.Open h a) {k} (hy : x.Open k a)
    (F : Frame S) (U : Set F.M) (hu : IsCell U) (d : ℝ)
    (hd : ∀ q ∈ U, (k-h)*q.fst ≤ d) (u) :
    x.signal R k a (Word.cut F U hu u) ≤ Real.exp d * x.signal R h a (Word.cut F U hu u) :=
  R.transport hx.valid (hx.word u) (hy.word u) F hu d hd


end Session

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
