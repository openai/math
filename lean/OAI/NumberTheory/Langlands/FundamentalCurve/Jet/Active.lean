module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Test
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Panel
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.JetAperture
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Restriction

/-!
# Apertures of motion tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G}
variable {port : Port L}

structure Active (l : t.Label G) (p : Nat.Primes) : Prop where
  tape : t.Valid
  label : l.Valid
  mem : p ∈ t.uses

/-- A map of slot reductions respecting all tests. -/
structure Link (l : t.Label G) {p A B w x y}
    (f : Mor (P.reduce p x y (t.S A w).obj) (P.reduce p x y (t.S B w).obj)) : Prop where
  epic : f.Epic
  map {C Y J} : TestLaws l C Y J →
    (C.obj ◁ₐ f).push ((P.spec p).spTensor x y C (t.S A w) (J A w)) =
      (P.spec p).spTensor x y C (t.S B w) (J B w)

namespace Active

variable [Ambient R]
variable {p : Nat.Primes} (h : Active l p) (e : P.Eval p)
include h

variable {A B : Box L} {w x y : ℝ} {a b c d : Profile G}

local notation:max "s" => P.spec p
local notation:max "v" => P.place p
local notation:max "S" A:arg => t.S A w
local notation:max "K" A:arg => P.reduce p x y (Bundle.obj (t.S A w))
local notation:max "sp" A:arg => P.sp p x y (t.S A w)
local notation:max "F" A:arg => l.spSlotK p A w x y



omit [Ambient R] in
theorem good : Specialization.Good s := h.tape.places.spec h.mem

omit h [Ambient R] in
theorem identity : Link l (aid (K A)) where
  epic := (IsoA.refl _).hom_epic
  map {C _ _} _ := by
    rw [show C.obj ◁ₐ aid (K A) = aid _ from (tLeft C.obj).map_aid _,Mor.aid_push]

omit [Ambient R] in
theorem cross {j} (n : Cross p j A B x y) :
    Link l (t.cross p A B w x y) where
  epic := h.tape.cross_epi h.mem n w
  map test := test.cross w h.mem n

theorem anti : Antitone (F A) := by
  have := h.good
  intro a b le
  exact (s).sp_mono x y _ ((h.label.slot_laws h.tape A w).anti le)

theorem top : F A 0 = ⊤ := by
  have := h.good
  unfold Tape.Label.spSlotK
  rw [(h.label.slot_laws h.tape A w).zero]
  exact (s).sp_top ..

theorem bot : F A A.profile = ⊥ := by
  have := h.good
  unfold Tape.Label.spSlotK
  rw [(h.label.slot_laws h.tape A w).profile]
  exact (s).sp_bot ..

variable {C : R.Bundle} {Y : TimeGroup G → C.Cut} {J : Tests t C}

local notation:max "X" A:arg => Specialization.spTensor (P.spec p) x y C (t.S A w) (J A w)
local notation:max "D" => AF.sub (tLeft C.obj)
local notation:max "col" A:arg => Specialization.spCol (P.spec p) x y C (t.S A w)
local notation:max "ap" A:arg => aperture e (P.spec p) x y C (t.S A w) (X A)
local notation:max "r" A:arg => e.subrank (Place.isLocal_reduce (P.place p) x y
    (Bundle.obj (t.S A w)))
local notation:max "r'" A:arg => e.subrank (Place.IsLocal.tensor_left
    (Place.isLocal_reduce (P.place p) x y (Bundle.obj (t.S A w))) C.obj)


/-- Error control on a single grade. -/
theorem error [EvalRank] (test : TestLaws l C Y J)
    (ab : a ≤ b) (hb : b ≤ A.profile) (Z : C.Cut) :
    let g := grCut ((Port.slot A).D l w b C) ((Port.slot A).D l w a C)
    ap A Z (F A b) (F A a) ≤
      width x y * dist (g (J A w)) (g ((tRight (t.S A w).gen).sub Z)) := by
  have := h.good
  exact aperture.le e s x y C (S A)
    ((h.label.slot_laws h.tape A w).anti ab)
    (test.grade w ab hb p h.mem x y) Z

variable [EvalRank]

theorem sub (ab : a ≤ b) (hb : b ≤ A.profile) :
    r A (F A a) - r A (F A b) = width x y * (t.mult * (b-a).mass) := by
  have := h.good
  have k := h.label.slot_laws h.tape A w
  have sub (a : Profile G) :
      r A (F A a) = width x y * rk (l.slotK A w a) := e.len_sp s x y _ _
  rw [sub,sub, ← mul_sub, Profile.mass_sub_of_le ab,mul_sub t.mult,
    ← k.rank_fit hb, ← k.rank_fit (ab.trans hb),sub_sub_sub_cancel_left]

omit h [Ambient R] [EvalRank] in
abbrev cut (A : Box L) (a : Profile G) := a ≤ A.profile

variable [T2Space G]

omit h [Ambient R] [EvalRank] in
theorem splits (A : Box L) : Profile.Splits (cut (G := G) A) := by
  simpa using (Profile.splits_all (G := G)).restrict (cut A)
    (fun _ _ _ _ le _ hb => le.trans hb)

theorem panel (test : TestLaws l C Y J) :
    Panel (r A) (r' A) (tLeft C.obj).sub (X A)
      (fun z => col A (Y z)) (cut A) (F A) where
  splits := splits A
  zero := bot_le
  anti := h.anti
  top := h.top
  small z ε pos := by
    obtain ⟨_,hu,_,hc,bound⟩ := test.thin ε pos
    filter_upwards [Profile.edge_valid (cut A) z,Profile.edge_thin _ z hu hc] with i hi he
    refine (h.error e test hi.2.2 hi.2.1 (Y z)).trans ?_
    rw [h.sub e hi.2.2 hi.2.1, mul_assoc]
    exact mul_le_mul_of_nonneg_left (bound hi.2.2 hi.2.1 he) (le_max_right ..)

variable [SpCylAPI]

omit [Ambient R] [EvalRank] [T2Space G] in
theorem geometry (test : TestLaws l C Y J) :
    PanelGeometry (r A) (r' A) (tLeft C.obj).sub (fun z => col A (Y z)) (rk (Y 1))
      (fun z z' => e.tanDist s C (Y z) (Y z')) := by
  have := h.good
  have k := (SpCylAPI.family s x y C (S A)).col
  exact {
    mono := k.row_mono
    inf := (R.exact_left C.obj).sub_inf
    sup := (R.exact_left C.obj).sub_sup
    rank := fun z u => by rw [← test.rank z]; exact k.len_inf e (Y z) u
    lower := fun z z' u v' => by
      rw [Place.Eval.tanDist, add_mul]
      exact add_le_add (k.lower ..) (k.lower ..)
  }

variable {f : Mor (P.reduce p x y (t.S A w).obj) (P.reduce p x y (t.S B w).obj)}

theorem pull_panel (test : TestLaws l C Y J) (link : Link l f) :
    Panel (r A) (r' A) (tLeft C.obj).sub (X A)
      (fun z => col A (Y z)) (cut B) (fun a => f.pull (F B a)) where
  splits := splits B
  zero := bot_le
  anti := fun _ _ le => f.pull_mono (h.anti le)
  top := by rw [h.top, Mor.pull_top]
  small z ε pos := by
    have := h.good
    filter_upwards [(h.panel (A := B) (w := w) (x := x) (y := y) e test).small z ε pos] with i hi
    change ap A (Y z) (f.pull (F B i.2)) (f.pull (F B i.1)) ≤ _
    rw [aperture.epic _ _ _ _ _ _ _ link.epic,link.map test,
      e.sub_epic _ ((v).isLocal_reduce x y _) link.epic]
    exact hi

local notation "m" a:arg b:arg c:arg d:arg =>
  Subrank.common (r A) (F A b) (F A a) (Mor.pull f (F B d)) (Mor.pull f (F B c))

theorem unmatched (link : Link l f)
    (ab : a ≤ b) (hb : b ≤ A.profile) (cd : c ≤ d) (hd : d ≤ B.profile)
    (bad : ∀ z ∈ tsupport (b-a), ∀ z' ∈ tsupport (d-c), ¬Match l p e z z') :
    m a b c d = 0 := by
  have := h.good
  apply (splits (G := G) A).double (splits B) (ab.trans hb) hb ab
    (cd.trans hd) hd cd (fun a b c d => m a b c d = 0)
  · exact Subrank.common_diag ..
  · intro a b; rw [Subrank.common_symm, Subrank.common_diag]
  · intro a b g _ _ _ i j p q
    rw [← Subrank.common_sum _ (h.anti j) (h.anti i) (f.pull_mono (h.anti cd)),
      p,q,add_zero]
  · intro a b c d g _ _ _ _ _ ab i j p q
    rw [← Subrank.common_sum' _ (h.anti ab)
      (f.pull_mono (h.anti j)) (f.pull_mono (h.anti i)),p,q,add_zero]
  · intro z hz z' hz'
    have n := bad z hz z' hz'
    unfold Match at n
    push Not at n
    obtain ⟨C,Y,⟨J,test⟩,ne⟩ := n
    obtain ⟨k,pos,lt⟩ := exists_between (lt_of_le_of_ne (e.tanDist_nonneg ..) ne.symm)
    have t : {z'' : TimeGroup G × TimeGroup G |
        k ≤ e.tanDist s C (Y z''.1) (Y z''.2)} ∈ 𝓝 (z,z') :=
      (e.tendsto_tanDist_of_tendsto s C
        ((test.continuous.comp continuous_fst).tendsto (z,z'))
        ((test.continuous.comp continuous_snd).tendsto _)) (le_mem_nhds lt)
    rw [nhds_prod_eq] at t
    obtain ⟨_,u,_,w,sub⟩ := mem_prod_iff.mp t
    filter_upwards [Profile.edge_valid _ z', Profile.edge_tsupport _ w] with j ok jsub
    filter_upwards [Profile.edge_valid _ z, Profile.edge_tsupport _ u] with i ok' isub
    exact (h.geometry e test).unmatched (h.panel e test) (h.pull_panel e test link)
      ⟨A.profile,le_rfl,h.bot⟩ ok'.1 ok'.2.1 ok'.2.2 ok.1 ok.2.1 ok.2.2 pos
      (fun zz l tt r₁ => @sub (zz,tt) ⟨isub l, jsub r₁⟩)

end Active

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
