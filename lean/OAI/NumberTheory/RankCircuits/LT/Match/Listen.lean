module
public import OAI.NumberTheory.RankCircuits.LT.Match.Panel

/-! Panel eigenvectors and real readings. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.LT.Match

open XL.Auto Amp Filter Topology
open scoped Classical

variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E]
  {S : Set Nat.Primes} {m : Score E S}

variable {f : GL2 (Ade K) → ℂ} {l : Line K S}

structure Tuned (S : Set Nat.Primes) (f : GL2 (Ade K) → ℂ) : Prop where
  ne : f ≠ 0
  eig {A} : Gen S A → ∃ x, Note f A x ∧ Note f (star A) (star x)

namespace Tuned
variable (a : Tuned S f)
include a

lemma note {A} (h : Gen S A) : ∃ x, Note f A x :=
  (a.eig h).imp fun _ => And.left

lemma mirror {A x} (h : Gen S A) (k : Note f A x) : Note f (star A) (star x) := by
  obtain ⟨y,n,s⟩ := a.eig h
  rwa [k.unique n a.ne]

lemma line (ball : ∀ j : Key K S, Note f j.v.eK 1) :
    ∃ l : Line K S, Plays f l := by
  obtain ⟨ω,hω⟩ := hear_char GL2.scalar a.ne (fun z => a.note (.center z))
  choose t ht using fun j => a.note (.fin .t j)
  choose x hx using fun v h => a.note (.sky v h)
  exact ⟨⟨ω,t,x⟩,hω,ball,ht,hx⟩

lemma split (j : Key K S) : Note f j.v.eK 0 ∨ Note f j.v.eK 1 := by
  obtain ⟨x,n⟩ := a.note (.fin .ball j)
  exact n.split a.ne j.v.eK_mul_self

lemma star_tone (h : Plays f l) (j : Key K S) :
    l.center j.v.P * star (l.tone j) = l.tone j := by
  have n : Note f (star j.v.T) (star (l.tone j)) :=
    a.mirror (.fin .t j) (h.tone j)
  replace n := (h.zed j).mul n
  rw [Spot.Z_mul_star_T] at n
  exact n.unique (h.tone j) a.ne

lemma star_z (h : Plays f l) (j : Key K S) :
    l.center j.v.P * star (l.center j.v.P) = 1 := by
  have n : Note f (star j.v.Z) (star (l.center j.v.P)) :=
    a.mirror (.center _) (h.zed j)
  replace n := n.mul (h.zed j)
  rw [Spot.star_Z_mul_Z] at n
  rw [mul_comm]
  exact n.unique (.one h.cont) a.ne

omit a in
private lemma star_adams {x z : ℂ} {n : ℕ} (hx : z * star x = x)
    (hz : z * star z = 1) (hn : z ^ n = 1) :
    star (adams n x z) = adams n x z := by
  have e : star (adams n x z) = adams n (star x) (star z) :=
    map_adams n x z (starRingEnd ℂ)
  rw [e]
  have k := adams_scale n z (star x) (star z)
  rwa [hx, sq, mul_assoc, hz, mul_one, hn, one_mul, eq_comm] at k

lemma real (P : Side m K) (h : Plays f l) (r : P.Root l)
    (c : Chan E S) : star (P.read l c) = P.read l c := by
  cases c with
  | land j =>
    exact star_adams (a.star_tone h _) (a.star_z h _) (r.pow j)
  | sky v b =>
    have n := h.knob (P.arch v) b
    have s := a.mirror (.sky _ _) n
    rw [Knob.star_ade] at s
    exact s.unique n a.ne

end Tuned

lemma Plays.transfer (h : Plays f l) {g : GL2 (Ade K) → ℂ}
    (t : ∀ A, Gen S A → ∀ x, Note f A x → Note g A x) :
    Plays g l where
  center z := t _ (.center z) _ (h.center z)
  sphere j := t _ (.fin .ball j) _ (h.sphere j)
  tone j := t _ (.fin .t j) _ (h.tone j)
  knob v b := t _ (.sky v b) _ (h.knob v b)

end OAI.NumberTheory.RankCircuits.LT.Match
