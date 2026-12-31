module

public import OAI.NumberTheory.Langlands.LatticeModifications.Salaire.Contract.Tender
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Dial

/-!
Dial-sample accounting.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

set_option backward.isDefEq.lazyProjDelta false
open _root_.CategoryTheory
open Emission Supply PIT Cuisine Hold
open scoped Ac Topology

namespace Salaire

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {m : S.Records} {Y : Face}
variable [Serre.Available.{0}]

namespace Contract

open ArithmeticShtukas.Bear
variable {g : Payee x U m Y} {Z : Type} [GeneralizedBooleanAlgebra Z]
variable (c : Contract g Z) (k : Gear x U m Y) (a : g.Seed) {X} (f : X ⟶ g.gen.obj (k.load g a)) (r : Wage.Rates Z)

namespace Tender
variable {c k a f r} (t : c.Tender k a f r)
include t

open Flight Payee
variable {D : TriCat.{0}} {E : Ac.{0}} [Abel E] [Measured E]
 {s : Sky Unit D E} {F : g.C.triCat ⥤ D} {ρ : Tick → g.Packet}
 {d : Dial g.studio g.head.cone g.mode ρ s F}
 {T : D} {h : F.obj X ⟶ T} {z : Z} {v : Tick}

lemma cited (sample : (c.pod k a r).Samples f d z h v)
    (live : g.live (k.load g a) (ρ v)) :
    ∃ (i : IsoA (s.val v (F.obj X)) (d.z (c.row k a (ρ v)).src))
      (j : IsoA (s.val v T) (d.z (c.row k a (ρ v)).tgt)),
      i.hom ≫ₐ d.z.map (c.insert k a (ρ v)) =
        s.map v (F.map f) ≫ₐ (d.iso _ _ live).hom ≫ₐ d.z.map (k.link g a (ρ v)) ∧
      i.hom ≫ₐ d.z.map ((c.row k a (ρ v)).cash z) = s.map v h ≫ₐ j.hom := by
  obtain ⟨ok, _, i, j, e, cash⟩ := sample
  refine ⟨i, j, ?_, cash⟩
  rw [← t.pin_seq ok]
  erw [d.z.map_seq, ← Mor.seq_assoc, e, Mor.seq_assoc]

lemma driven (sample : (c.pod k a r).Samples f d z h v) :
    (s.map v (F.map f)).Monic := by
  obtain ⟨i, j, e, _⟩ := t.cited sample (t.live sample.choose)
  exact .of_seq (e ▸ i.hom_monic.seq (d.scales.exact.map_monic (c.wage.cropped_mono ..)))

lemma budget (sample : (c.pod k a r).Samples f d z h v) :
    len E (s.val v (F.obj X)) =
      (c.pod k a r).μ (ρ v) z + k.mass g a (ρ v) * r.net (k.width g a (ρ v)) (c.due a (ρ v)) z := by
  obtain ⟨ok, _, i, _⟩ := sample
  have p : len g.G (c.row k a (ρ v)).src = _ :=
    (c.wage.cropped_length _ _ _).trans (t.amount ok).cut
  rw [(len E).iso i, d.scales.len_mul, one_mul]
  refine p.trans ?_
  rw [Wage.Rates.net, mul_sub, add_comm]
  exact (sub_add_cancel ..).symm

lemma covers [LengthComplete g.G] (sample : (c.pod k a r).Samples f d z h v)
    (live : g.live (k.load g a) (ρ v)) :
    d.z.sub (c.wage.slit (k.width g a (ρ v)) (c.due a (ρ v)) (k.joint g a (ρ v)) z) ≤
      (s.map v (F.map f) ≫ₐ (d.iso _ _ live).hom ≫ₐ d.z.map (k.link g a (ρ v))).push (s.map v h).ker := by
  obtain ⟨i, j, e, u⟩ := t.cited sample live
  erw [← e, Mor.seq_push, ← j.hom_monic.ker_seq, ← u, Mor.ker_seq, i.hom_epic.push_pull,
    ← d.scales.exact.sub_ker, ← d.scales.exact.sub_push]
  exact d.z.sub_mono ((t.amount sample.choose).slit_cash t.av c.mask z)

end Tender
end Contract
end Salaire

end OAI.NumberTheory.Langlands.LatticeModifications
