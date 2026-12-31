module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Active
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.ShortPair
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Box.Bars
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Valid.Generic

/-!
# Duration estimates from the local rule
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

variable {C : R.Bundle} {Y : TimeGroup G → C.Cut} {J : Tests t C}

local notation:max "X" A:arg => Specialization.spTensor (P.spec p) x y C (t.S A w) (J A w)
local notation:max "D" => AF.sub (tLeft C.obj)
local notation:max "col" A:arg => Specialization.spCol (P.spec p) x y C (t.S A w)
local notation:max "ap" A:arg => aperture e (P.spec p) x y C (t.S A w) (X A)
local notation:max "r" A:arg => e.subrank (Place.isLocal_reduce (P.place p) x y
    (Bundle.obj (t.S A w)))
local notation:max "r'" A:arg => e.subrank (Place.IsLocal.tensor_left
    (Place.isLocal_reduce (P.place p) x y (Bundle.obj (t.S A w))) C.obj)

variable [SpCylAPI] (test : TestLaws l C Y J)
include test

theorem bridge {f : Mor (K A) (K B)} (link : Link l f)
    (hb : b ≤ B.profile) (zero : e.gap (f.push (F A a)) (F B b) = 0)
    (M N : C.Cut) :
    t.mult * b.mass * e.dx ((s).sp x y C M) ((s).sp x y C N) ≤
      ap A M (F A a) ⊤ + ap B N (F B b) ⊤ := by
  have := h.good
  have map := aperture.epic e s x y C (S A) (S B) link.epic (X A) M (F B b) ⊤
  rw [Mor.pull_top,link.map test] at map
  have rkden : (S B).rank - rk (l.slotK B w b) = t.mult * b.mass :=
    (by rw [← (h.label.slot_laws h.tape B w).rank_fit hb,Sb.rk_top]; rfl)
  rw [← rkden]
  refine (aperture.compare e s x y C (S B) (X B) M N (l.slotK B w b)).trans
    (add_le_add ?_ le_rfl)
  change ap B M (F B b) ⊤ ≤ _
  rw [← map]
  refine (aperture.shift _ _ _ _ _ _ _ _ (F A a) _).trans_eq ?_
  rw [← e.gap_gc ((v).isLocal_reduce ..) ((v).isLocal_reduce ..), zero,
    mul_zero,mul_zero,add_zero]

omit test [SpCylAPI]

theorem aligned {φ} (loc : l.LocalAt p φ) {j} (c : Cross p j A B x y)
    {U V : Set G} (u : MeasurableSet U) (v' : MeasurableSet V)
    (eq : U = (· * φ e ^ j) ⁻¹' V) :
    e.gap ((t.cross p A B w x y).push (F A (A.bar u))) (F B (B.bar v')) = 0 := by
  unfold Tape.Label.spSlotK
  rw [h.label.slot_bar_self h.tape,h.label.slot_bar_self h.tape,
    e.gap_eq ((v).isLocal_reduce ..), eq, sub_eq_zero]
  exact loc.cross w e c v'.compl

end Active

open TimeGroup

variable [Ambient R]
variable {C : R.Bundle} {Y : TimeGroup G → C.Cut} {J : Tests t C}

namespace TestLaws
variable (test : TestLaws l C Y J)
include test

variable [EvalRank]

local notation:max "err" p:arg e:arg d:arg B:arg z:arg a:arg =>
  aperture e (P.spec p) (-d) 0 C (t.S B 0)
    (Specialization.spTensor (P.spec p) (-d) 0 C (t.S B 0) (J B 0))
    (Y z) (l.spSlotK p B 0 (-d) 0 a) ⊤

theorem small (ε : ℝ) (he : 0 < ε) :
    ∃ U ∈ 𝓝 (1 : TimeGroup G), ∃ k, 0 < k ∧
    ∀ {p}, Active l p → ∀ (e : P.Eval p) {d} (_ : 0 < d)
      {B : Box L} {z a}, a ≤ B.profile → Profile.Thin a U k z →
      err p e d B z a ≤ d * (t.mult * a.mass * ε) := by
  obtain ⟨U,u,k,pos,thin⟩ := test.thin ε he
  refine ⟨_,u,_,pos, fun {p} h e {d} hd {B z a} le ha => ?_⟩
  have zero : 0 ≤ a := bot_le
  rw [← h.top (A := B)]
  refine (h.error e test zero le (Y z)).trans ?_
  rw [show width (-d) 0 = d by simp [width,hd.le]]
  apply mul_le_mul_of_nonneg_left _ hd.le
  simpa only [tsub_zero] using thin (w := 0) zero le (z := z) (by rwa [tsub_zero])

theorem estimates [SpCylAPI] (ht : t.Valid) (hl : l.Valid) : TestEstimates l C Y := by
  intro ε he
  obtain ⟨U,u,k,pos,sm⟩ := test.small (ε/3) (by positivity)
  refine ⟨_,half_pos pos, ?_⟩
  intro p hp φ loc e z j z' d hd le
  obtain ⟨A,B,a,b,ha,hb,cross,eq,ta,tb,pb,m⟩ :=
    short_pair (z' := z') ht.pos p j (φ e) rfl u pos
  have c := cross d hd.le le
  have A₀ : Active l p := ⟨ht,hl,hp⟩
  have la : A.bar ha ≤ A.profile := Box.bar_le_profile ha
  have lb : B.bar hb ≤ B.profile := Box.bar_le_profile hb
  rw [e.winDist_eq, div_le_iff₀ hd]
  refine le_of_mul_le_mul_left ?_ (mul_pos ht.mult_pos pb)
  exact (A₀.bridge e test (A₀.cross (w := 0) c) lb (A₀.aligned e loc c ha hb eq)
    (Y z) (Y z')).trans ((add_le_add (sm A₀ e hd la ta) (sm A₀ e hd lb tb)).trans_eq (by
      rw [m]; ring))

end TestLaws

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
