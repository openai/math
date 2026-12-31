module

public import OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio.Harpsichord

/-!
# An instrument sings coherently
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio.Harpsichord

open CategoryTheory.Langlands

set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}
  {U : UFrame I} {r : Station I l y}
variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K} {f : Fleet R p}
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {P : Reserve} {v : Viewport U}

open scoped Ac
open Depths

variable {k : ℕ} {N : Plinth r.v k} {a : Badge}

open Role

variable {b : Audio f C P v} {D : Program} {n : ℕ}
  (h : Harpsichord b N D n)

def pitch (h : Harpsichord b N D n) (j) := (h.panels j).pitch

lemma agrees {A} (atom : A = {a}) (x : r.Valid U A) (e : Plays A k) :
    ∃ l : Lyric (plain x) b N D n a,
      (∀ j i m, h.pitch j i m a = l.pitch j i m) ∧
      ∀ j, Agrees (h.panels j) D n (l.line j) := by
  subst A
  obtain ⟨l, hl⟩ := h.reads a x e
  have hp : ∀ j i m, h.pitch j i m a = l.pitch j i m := fun j i m => (hl j i m).1
  refine ⟨l, hp, fun j => ?_⟩
  have w := l.well j (hp j)
  unfold PlaysWell at w
  unfold Agrees
  filter_upwards [w] with i hi m hm t g
  have stop := (hi m hm).killed t g
  have eq := (hl j i m).2 t g
  exact (b.strike_atom r (by rw [eq]; exact stop)).trans eq

variable [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)]
  [∀ i, Subsingleton (Eval (C i))] [Serre.Available.{u}] [U.CI]
  (pier : Pier.{u} f l) (slow : f.SlowService.{u} l)
include pier slow

/-- A singleton prompt at a variable membership proof. -/
private lemma drift {A B : Badges} {j : Badge} {v' : r.Valid U B}
    (t : Lyric (plain v') b N D n j) (eq : B = {j})
    (slot : Plays A k) (valid : r.Valid U A)
    (w : Tempo r U N A a) (sub : B ⊆ A) (passive : a ∉ B)
    (q : BandPitch N) (m : ℕ) (h : ∀ i pass, q i pass j = t.pitch m i pass)
    (e : Plays (plain v').A k) :
    Drifter e a D n q (t.line m) := by
  subst B
  exact t.quietly_drift pier slow slot valid w (sub (by simp))
    (fun eq => passive (Finset.mem_singleton.mpr eq.symm)) q m h e

lemma song {A} (x : r.Valid U A) (e : Plays A k) (w : Tempo r U N A a) :
    ∃ T : ℕ → (plain x).Line b N,
      SongLine e a D n h.pitch T ∧ ∀ j, Agrees (h.panels j) D n (T j) := by
  induction hc : A.card using Nat.strong_induction_on generalizing A with | h m ih =>
  by_cases atom : A = {a}
  · obtain ⟨t, hp, ha⟩ := h.agrees atom x e
    exact ⟨_, t.sing e w h.pitch hp, ha⟩
  obtain ⟨s, g, w', lt, j, ej⟩ := snip (X := plain x) rfl e w atom
  obtain ⟨T, song, hT⟩ := ih _ (lt.trans_eq hc) s.left.valid g.x w' rfl
  obtain ⟨t, hp, ha⟩ := h.agrees ej s.right.valid g.y
  refine ⟨fun j => (h.panels j).word D.H x, ?_,
    fun _ => .of_forall fun _ _ _ _ _ => rfl⟩
  refine g.sing (T := T) (W := t.line) pier ?_ song ?_
  · intro j
    have a := hT j
    have r' := ha j
    unfold Agrees Panel.word at a r'
    unfold Cleave.Cites
    filter_upwards [a, r', v.wide D.H] with i a r' wide m hm t y
    refine (b.strike_split r D.Hpos.le wide _ s ⟨_, w'.mem⟩
      (ej.symm ▸ Finset.singleton_nonempty _)).trans ?_
    exact congrArg₂ _ (a m hm t y) (r' m hm t y)
  · exact fun d => drift pier slow t ej e x w s.cat.right g.passive _ d (hp d) g.y

end OAI.NumberTheory.Langlands.LatticeModifications.Glass.Audio.Harpsichord
