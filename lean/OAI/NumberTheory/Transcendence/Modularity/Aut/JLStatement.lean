module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.Packet
public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmMult
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLFunctions
public import OAI.NumberTheory.Transcendence.Modularity.Aut.JLQuatDefinite


@[expose] public section
noncomputable section

open Nat (Primes)

namespace OAI.NumberTheory.Transcendence.Modularity

variable {S : Finset Primes}

namespace DR

/-- Single-place embedding. -/
abbrev single (q : S) : Dq q →* DR S :=
  MonoidHom.mulSingle (fun i : S => Dq i) q

@[simp] lemma single_same (q : S) (x : Dq q) : single q x q = x :=
  Pi.mulSingle_eq_same _ _

@[fun_prop] lemma continuous_single (q : S) : Continuous (single q) :=
  continuous_mulSingle (A := fun i : S => Dq i) q

def atOne (q : Primes) : Dq q ≃ₜ* DR {q} where
  __ := single (S := {q}) ⟨q, by simp⟩
  invFun x := x ⟨q, by simp⟩
  left_inv x := single_same (S := {q}) ⟨q, by simp⟩ x
  right_inv x := funext fun i => by
    have : i = ⟨q, by simp⟩ := Subsingleton.elim ..
    subst i
    exact single_same (S := {q}) ⟨q, by simp⟩ _
  continuous_toFun := continuous_single (S := {q}) ⟨q, by simp⟩
  continuous_invFun := continuous_apply (A := fun i : ({q} : Finset Primes) => Dq i) ⟨q, by simp⟩

lemma atOne_apply (q : Primes) (x : Dq q) :
    atOne q x = single (S := {q}) ⟨q, by simp⟩ x := rfl

@[simp] lemma atOne_symm_apply (q : Primes) (x : DR {q}) :
    (atOne q).symm x = x ⟨q, by simp⟩ := rfl

end DR

namespace Definite

/-- Automorphic functions for D. -/
abbrev aut (D : Definite S) : Rep.{0} ℂ (DAd S) :=
  JL.B _ (JL.Z D.Γ) _

lemma adm (D : Definite S) [Theory] : D.aut.IsAdm := D.lattice.adm

/-- Multiplicity for an away type. -/
abbrev M (D : Definite S) (τ : Rep.{0} ℂ (R.away GLq.K S)) : Rep.{0} ℂ (DR S) :=
  D.aut.mult τ

/-- Transfer module for a weight two newform. -/
abbrev transfer (D : Definite S) (f : NF 0) := D.M (f.away S)

/-- Looking locally at q. -/
abbrev transferAt (D : Definite S) (f : NF 0) (q : S) :=
  (D.transfer f).pull (DR.single q)

/-- Transfer when S = {q}. -/
abbrev transferOne {q : Primes} (D : Definite {q}) (f : NF 0) : Rep.{0} ℂ (Dq q) :=
  D.transferAt f ⟨q, by simp⟩

end Definite

/-- Semisimplicity on definite forms. -/
class JLSS : Prop where
  ss {S : Finset Primes} (D : Definite S) : D.aut.IsSS

/-- First direction at a single ramified prime; includes the
comparison needed for LLC, purely on the automorphic side. -/
class JLSingle : Prop where
  adm {q : Primes} (D : Definite {q}) (f : NF 0) :
    (D.transferOne f).IsAdm
  independent {q : Primes} (D D' : Definite {q}) (f : NF 0) :
    (D.transferOne f).IsEquiv (D'.transferOne f)
  unit_equiv {q : Primes} (D D' : Definite {q}) {f g : NF 0} {χ : GLq.X q}
      (hu : GLq.iner q χ = 1)
      (he : (f.loc q).IsEquiv (GLq.twist (g.loc q) χ)) :
    ((D.transferOne f).res' (Dq.U q)).IsEquiv
      ((D'.transferOne g).res' (Dq.U q))
  ps {q : Primes} (D : Definite {q}) {f : NF 0} {α β : GLq.X q}
      (h : GLq.IsPS (f.loc q) α β) :
    Subsingleton (D.transferOne f)
  st_unit {q : Primes} (D : Definite {q}) {f : NF 0} {χ : GLq.X q}
      (h : GLq.IsSt (f.loc q) χ) (hu : GLq.iner q χ = 1) :
    (D.transferOne f).Fixed (Dq.U q) ≠ ⊥

/-- Return arrow from LLC. -/
class JLSurj : Prop where
  super {q : Primes} (D : Definite {q}) {f : NF 0}
      (h : GLq.Super (f.loc q)) :
    Nontrivial (D.transferOne f) ∧ (D.transferOne f).Fixed (Dq.U q) = ⊥

/-- Multi-place definite transfer (parts needed for modularity). -/
class JLResult : Prop where
  packet {S : Finset Primes} (D : Definite S) (hs : Odd S.card)
      (τ : Rep.{0} ℂ (R.away GLq.K S)) (ht : τ.IsAI)
      (nc : ∃ x y, ¬Commute (τ.ρ x) (τ.ρ y))
      (nt : Nontrivial (D.M τ)) :
    ∃ f : NF 0, τ.IsEquiv (f.away S)
  nontrivial {S : Finset Primes} (D : Definite S) (hs : Odd S.card)
      (f : NF 0) :
    Nontrivial (D.transfer f) ↔
      ∀ q ∈ S, (∃ χ, GLq.IsSt (f.loc q) χ) ∨ GLq.Super (f.loc q)
  unit {S : Finset Primes} (D : Definite S) (hs : Odd S.card)
      {f : NF 0} {q : S} (h : (D.transferAt f q).Fixed (Dq.U q) ≠ ⊥) :
    ∃ χ, GLq.IsSt (f.loc q) χ ∧ GLq.iner q χ = 1
  st {S : Finset Primes} (D : Definite S) (hs : Odd S.card)
      {f : NF 0} (q : S) {χ} (h : GLq.IsSt (f.loc q) χ) (x : Dq q) (v) :
    (D.transferAt f q).ρ x v = χ (Dq.nrd q x) • v

end OAI.NumberTheory.Transcendence.Modularity
