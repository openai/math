module

public import OAI.NumberTheory.RankCircuits.DeskTheory.ScanFee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.DeskTheory.Proof


open Config Clock Filter
open scoped Topology NumberField

variable {S : Scene} {K : Type} [Field K] [NumberField K] {C : Costs S K}
variable {Ω Ω' α β : Type}

open Spectrum

variable {v : FinPlace K}

abbrev Hot (S : Scene) (v : FinPlace K) := ports S (some v)

structure Translator (S : Scene) (v : FinPlace K) where
  c : ℝ
  dial : WLabel S → ℝ → ℤ

namespace Translator

variable (T U : Translator S v)

def wick (c : ℝ) : Translator S v where
  c := c
  dial l d := (l.eventually_ready v.1 0 (d-c)).exists.choose

def fixed (c : ℝ) (j : ℤ) : Translator S v := ⟨c, fun _ _ => j⟩

def scan (q : Query (Hot S v) Ω) : Exams S v Ω :=
  WLabel.compile q.l q.f (T.dial q.l q.d) T.c 0 (q.d-T.c)

def translate : Tape (Hot S v) Ω →+ Exams S v Ω where
  toFun w := w.bind T.scan
  map_zero' := by simp
  map_add' _ _ := by simp

def run (d : Config S K Ω) (w : Tape (Hot S v) Ω) : Session S v Ω :=
  ⟨d,T.translate w⟩

def Ready (w : Tape (Hot S v) Ω) :=
  ∀ q ∈ w, WLabel.Ready v.1 q.l (T.dial q.l q.d) 0 (q.d-T.c)

variable {w u : Tape (Hot S v) Ω} {x : Config S K Ω}

section
omit [NumberField K]

lemma wick_ready (c) (w : Tape (Hot S v) Ω) : (wick c).Ready w := by
  intro q _
  exact (WLabel.eventually_ready v.1 q.l 0 (q.d-c)).exists.choose_spec

lemma fixed_ready (c) (w : Tape (Hot S v) Ω) : ∀ᶠ j in atBot, (fixed c j).Ready w := by
  classical
  have e : ∀ᶠ j in atBot, ∀ q ∈ (↑w.toFinset : Set (Query (Hot S v) Ω)), WLabel.Ready v.1 q.l j 0 (q.d-c) :=
    (eventually_all_finite w.toFinset.finite_toSet).mpr
      (fun _ _ => WLabel.eventually_ready ..)
  exact e.mono fun _ t q h => t q (by simpa)

lemma single (q : Query (Hot S v) Ω) : T.translate {q} = T.scan q :=
  Multiset.singleton_bind ..

lemma read (d) (l : WLabel S) (f : Ω → Ainf v.1) :
    T.translate (Tape.read d l f) = l.compile f (T.dial l d) T.c 0 (d-T.c) :=
  T.single ⟨d,l,f⟩

lemma pull (a : Ω' → Ω) (w : Tape (Hot S v) Ω) :
    T.translate (Tape.pull a w) = (T.translate w).map (ATest.pull a) := by
  change (Multiset.map _ _).bind _ = ((Multiset.bind ..).map _)
  rw [Multiset.bind_map,Multiset.map_bind]
  simp only [scan,WLabel.compile_pull]

lemma mem (t) : t ∈ T.translate w ↔ ∃ q ∈ w, t ∈ T.scan q := Multiset.mem_bind

lemma valid (h : Legit T.c x w) : (T.run x w).valid := by
  refine ⟨h.valid,?_⟩
  intro t ht
  obtain ⟨q,hq,i⟩ := (T.mem _).mp ht
  exact WLabel.compile_held _ _ _ _ _ _ _ (h.held q hq) t i

lemma exposed (h : Legit T.c x w) {q} (hq : q ∈ w) : (T.run x w).Open T.c q.f :=
  ⟨T.valid h,h.held q hq⟩

lemma fixed_mix (c : ℝ) (j : ℤ) {t : ℝ} {r : Tape (Hot S v) Ω}
    (m : Tape.Mix t w u r) :
    ATest.Mix t ((fixed c j).translate w) ((fixed c j).translate u)
      ((fixed c j).translate r) := by
  induction m with
  | refl => exact .refl _
  | add _ _ i k =>
    rw [map_add,map_add,map_add]
    exact .add i k
  | read d e l f =>
    rw [read,read,read]
    have g := WLabel.compile_mix l f j c t 0 0 (d-c) (e-c)
    rw [show (1-t)*0+t*0 = 0 by ring,
      show (1-t)*(d-c)+t*(e-c) = ((1-t)*d+t*e)-c by ring] at g
    exact g

end

variable [Finite Ω] [Nonempty Ω] {R : Arena C v.2}

lemma free_tape {y : Session S v Ω} (r : T.Ready w)
    (h : ∀ q ∈ w, y.Open T.c q.f ∧ y.Has R T.c q.l 0 (q.d-T.c) q.f) :
    (y.ask (T.translate w)).cost R ≤ y.cost R := by
  induction w using Multiset.induction_on generalizing y with
  | empty => simp
  | @cons q w ih =>
    rw [← Multiset.singleton_add, map_add, single, Session.ask_add]
    have hq : q ∈ q ::ₘ w := by simp
    have sub : w ⊆ q ::ₘ w := fun _ i => Multiset.mem_cons.mpr (Or.inr i)
    obtain ⟨o,p⟩ := h q hq
    have vy := Session.valid_ask (us := T.scan q) o.valid
      (WLabel.compile_held _ _ _ _ _ _ _ o.held)
    refine (ih (fun a i => r a (sub i)) ?_).trans (o.scan_free (r q hq) p)
    intro a i
    obtain ⟨s,u⟩ := h a (sub i)
    exact ⟨s.sub (y.ask_sub _) vy,u.subsession s (y.ask_sub _) vy⟩

variable (R) [World.Rules S v.1]

lemma installed (r : T.Ready w) (h : Legit T.c x w) {q} (hq : q ∈ w) :
    (T.run x w).Has R T.c q.l 0 (q.d-T.c) q.f :=
  (T.exposed h hq).installed (r q hq) (fun _ i => (T.mem _).mpr ⟨q,hq,i⟩)

lemma cost_le (r : T.Ready w) (s : U.Ready w) (h : Legit T.c x w)
    (k : Legit U.c x w) :
    (T.run x w).cost R ≤ (U.run x w).cost R := by
  have sub : (T.run x w).Sub ((U.run x w).ask (T.translate w)) :=
    ⟨⟨0,(add_zero x).symm⟩,U.translate w,add_comm ..⟩
  have vy := Session.valid_ask (us := T.translate w) (U.valid k) (T.valid h).held
  refine (sub.cost R (T.valid h) vy).trans (T.free_tape r ?_)
  intro q i
  have o : (U.run x w).Open T.c q.f := ⟨U.valid k,h.held q i⟩
  exact ⟨o,(U.installed R s k i).recenter (U.exposed k i) o⟩

lemma cost_eq (r : T.Ready w) (s : U.Ready w) (h : Legit T.c x w)
    (k : Legit U.c x w) :
    R.cost x (T.translate w) = R.cost x (U.translate w) :=
  le_antisymm (T.cost_le U R r s h k) (U.cost_le T R s r k h)

omit [World.Rules S v.1] in
lemma wick_add (c : ℝ) (x : Config S K Ω) (w : Tape (Hot S v) Ω) {d l f}
    (o : ((wick c).run x w).Open c f)
    (p : ((wick c).run x w).Has R c l 0 (d-c) f) :
    R.cost x ((wick c).translate (w + Tape.read d l f)) ≤
    R.cost x ((wick c).translate w) := by
  rw [map_add,read]
  exact o.scan_free ((l.eventually_ready v.1 0 (d-c)).exists.choose_spec) p

end Translator

open Translator

variable [World.Rules S v.1]

def hotLab (R : Arena C v.2) : Lab C (.fin v) (Hot S v) where
  cost h x w := R.cost x ((wick h).translate w)
  base _ _ hx := by rw [map_zero]; exact R.base hx
  prod {α β} _ _ _ _ {h} _ _ hx _ _ hy := by
    rw [Tape.prod, map_add, Translator.pull, Translator.pull]
    exact R.prod ((wick h).valid hx) ((wick h).valid hy)
  pull {α β} _ _ _ _ {h} _ _ hx e := by
    rw [Translator.pull]
    exact R.pull ((wick h).valid hx) e
  mono {α} _ _ {h} _ _ _ _ hx hy := by
    have g : Spectrum.Valid _ ((wick h).translate _) := (wick h).valid hy
    rw [map_add] at g ⊢
    exact R.mono ((wick h).valid hx) g
  free {α} _ _ {h} _ _ hx _ _ _ hp := R.free ((wick h).valid hx) hp
  anchor hx hy := cost_eq _ _ R (wick_ready _ _) (wick_ready _ _) hx hy
  convex {α} _ _ {h} _ _ _ {w u r} hx hy hz _ hs mix tm := by
    obtain ⟨j,rx,ry,rz⟩ := ((fixed_ready h w).and ((fixed_ready h u).and (fixed_ready h r))).exists
    rw [cost_eq _ _ R (wick_ready h w) rx hx hx,
      cost_eq _ _ R (wick_ready h u) ry hy hy, cost_eq _ _ R (wick_ready h r) rz hz hz]
    exact R.convex ((fixed h j).valid hx) ((fixed h j).valid hy) ((fixed h j).valid hz)
      hs mix (fixed_mix h j tm)
  exact {α} _ _ {h x w} hx {d l f} ha hd := by
    have o : ((wick h).run x w).Open h f := ⟨(wick h).valid hx,ha⟩
    exact wick_add R h x w o (o.has_exact ⟨o.valid,hd⟩)
  shallow {α} _ _ {h x w} hx {d e l f} hf le := by
    have o : ((wick h).run x w).Open h f := (wick h).exposed hx hf
    exact wick_add R h x w o
      (((wick h).installed R (wick_ready h w) hx hf).shallow o (sub_le_sub_right le h))
  diff {α} _ _ {h x w} hx {d l f g} hf hg := by
    have o : ((wick h).run x w).Open h f := (wick h).exposed hx hf
    have u : ((wick h).run x w).Open h g := (wick h).exposed hx hg
    exact wick_add R h x w ⟨o.valid, fun _ _ e => congrArg₂ (·-·) (o.held e) (u.held e)⟩
      (((wick h).installed R (wick_ready h w) hx hf).diff
        ((wick h).installed R (wick_ready h w) hx hg) o u)

end OAI.NumberTheory.RankCircuits.DeskTheory.Proof
