module

public import OAI.NumberTheory.RankCircuits.XL.Sys.Buoy
public import OAI.NumberTheory.RankCircuits.XL.Sys.Euler
public import OAI.NumberTheory.RankCircuits.XL.Gal.Frames
public import OAI.NumberTheory.RankCircuits.XL.Sys.Stock

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Sys

open Nat (Primes)
open North Gal Auto Module Filter
open scoped Topology

variable {p : Primes}

structure Flow (b : Bay p) : Prop where
  diagnostic : Diagnostic p b.seed.trFr
  floats (x : b.H) : Floats p x
  spills {L : Level} (h : Calm p L) : Spills (b.pier L)
  es {q : Primes} (h : q ≠ p) {x : b.H} (hx : Sph q x) :
    b.tr (loc q (frob q)) x = Hec q x
  ringing : Ringing b.current (chi p)
  alt {q : Primes} {x : b.H} : Fiber.Inert q x → x ∈ Fiber.Alt q b.H
  spectral {S : Submodule ℤ_[p] b.H} (h : b.Post S) (B : Submodule (QL p) b.sea)
    (hit : ∀ V, ∀ x ∈ Wave.over (QL p) S, x ≠ 0 → b.Eigen V x → x ∈ B) :
    Wave.over (QL p) S ≤ B

class Current : Prop where
  flow {p : Primes} (b : Bay p) : Flow b
  plays {p : Primes} {V : GRep p} {x} (h : Plays V x) :
    ∃ (b : Bay p) (W : b.packets) (y : b.sea),
      W.Fits V ∧ y ≠ 0 ∧ b.Eigen W y ∧ ∀ z, (y z).val = x z

namespace Bay

variable (b : Bay p)

lemma ice [Sea] {q : Primes} (h : q ≠ p) : ∃ n, Fiber.Case q b.H n :=
  (Sea.buoyant b).ice q h

variable [Current]

lemma flow : Flow b := Current.flow b

lemma tr_gq (g f : GQ) (x : b.H) :
    b.tr g (f • x) = f • b.tr g x := b.flow.ringing.move _ _ _

lemma tr_comm (g f : GQ) : Commute (b.tr g) (b.tr f) := b.flow.ringing.comm _ _

lemma lap_gq (g f : GQ) (x : b.sea) :
    b.lap g (f • x) = f • b.lap g x :=
  Wave.ext fun _ => b.tr_gq _ _ _

lemma lap_frob {q} (h : q ≠ p) {x : b.sea} (hx : Sph q x) :
    b.lap (loc q (frob q)) x = Hec q x :=
  Wave.ext fun z => by rw [lap_sample, Wave.hec_apply, b.flow.es h (Wave.sph.mp hx z)]

variable {b} {V : b.packets} {x : b.sea}

lemma Eigen.gq (hx : b.Eigen V x) (f : GQ) : b.Eigen V (f • x) :=
  fun _ => by rw [lap_gq, hx, smul_comm]

lemma Eigen.frob (hx : b.Eigen V x) {q} (h : q ≠ p) (hs : Sph q x) :
    Hec q x = V.trFr q • x := (b.lap_frob h hs).symm.trans (hx _)

variable {S : Submodule ℤ_[p] b.H}

lemma Post.spectral (hp : b.Post S) (B : Submodule (QL p) b.sea)
    (hit : ∀ W, ∀ y ∈ Wave.over (QL p) S, y ≠ 0 → b.Eigen W y → y ∈ B) :
    Wave.over (QL p) S ≤ B := b.flow.spectral hp B hit

lemma Post.induct (hp : b.Post S) (P : b.sea → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (hit : ∀ W, ∀ y ∈ Wave.over (QL p) S, y ≠ 0 → b.Eigen W y → P y)
    {y} (hy : y ∈ Wave.over (QL p) S) : P y := by
  let B : Submodule (QL p) b.sea := {
    carrier := {x | ∀ a : QL p, P (a • x)}
    zero_mem' := fun _ => by simpa
    add_mem' := fun h k a => by rw [smul_add]; exact add _ _ (h a) (k a)
    smul_mem' := fun _ _ h _ => by rw [smul_smul]; exact h _
  }
  have le := hp.spectral B (fun W z hz _ e a => by
    by_cases h : a • z = 0
    · rwa [h]
    exact hit _ _ ((Wave.over _ S).smul_mem a hz) h (e.smul a))
  simpa using le hy 1

lemma Post.detect (hp : b.Post S) (hs : Spills S) (P : b.H → Prop)
    (zero : P 0) (add : ∀ x y, P x → P y → P (x+y))
    (hit : ∀ W, ∀ y ∈ Wave.over (QL p) S, y ≠ 0 → b.Eigen W y → P (y 1))
    {x} (hx : x ∈ S) : P x := by
  obtain ⟨_, hy, rfl⟩ := hs.envelope hx
  exact hp.induct (fun y => P (y 1)) zero (fun _ _ => add _ _) hit hy

lemma Post.vanish (hp : b.Post S) (hs : Spills S)
    (hit : ∀ W, ¬ b.Occurs S W) {x} (hx : x ∈ S) : x = 0 :=
  hp.detect hs (· = 0) rfl (by rintro _ _ rfl rfl; exact add_zero _)
    (fun W y hy n e => (hit W ⟨y,hy,n,e⟩).elim) hx

lemma Post.occurs (hp : b.Post S) (hs : Spills S) (n : S ≠ ⊥) :
    ∃ W, b.Occurs S W := by
  by_contra! h
  exact n (eq_bot_iff.mpr fun _ hx => hp.vanish hs h hx)
