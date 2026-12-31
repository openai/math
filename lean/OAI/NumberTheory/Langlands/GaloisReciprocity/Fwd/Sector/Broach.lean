module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Router
public import OAI.NumberTheory.Langlands.SatMonoReduce
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.NeutralCut
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.ShortDegree

/-!
# Broaching a neutral bundle

A span cutting out a layer: restrict to a clear high cut, quotient out
a clear low cut. Neutrality is retained. We get a router on generic
cuts and also on all finite-place reductions. They intertwine exactly
on a cut x if specialization respects its intersections with low and high.

Also: exact fee formula, and maps across layers from a respecting
map of bundles.
-/

@[expose] public section

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections
open scoped Ac

variable {R : Arith}

structure Broach (A : R.Bundle) where
  mid : R.Bundle
  tgt : R.Bundle
  i : Mor mid.obj A.obj
  q : Mor mid.obj tgt.obj
  sat : i.SatMono
  epi : q.Epic

namespace Broach
variable {A A' : R.Bundle} (b : Broach A)

def inc := b.mid.map A b.i
def proj := b.mid.map b.tgt b.q
def hi := b.inc.range
def lo := b.inc.push b.proj.ker

def route (x) := b.proj.push (b.inc.pull x)


theorem monic : b.inc.Monic := (b.mid.monic_map_iff _ _).mpr b.sat.1

private theorem rational {X} (h : A.Clear X) : A.Rational X :=
  A.d_ne_bot.mp ((show A.d X = 0 from h).trans_ne (by simp))

theorem available (n : A.Neutral) {x y} (le : x ≤ y)
    (l : A.Clear x) (h : A.Clear y) :
    ∃ b : Broach A, b.lo = x ∧ b.hi = y ∧ b.tgt.Neutral := by
  have hy := rational h
  let z : hy.subbundle.Cut := y.incl.pull x
  have eq : y.incl.push z = x := by rw [Mor.push_pull, Sb.range_incl,inf_eq_left.mpr le]
  have c : hy.subbundle.Clear z := by
    unfold Arith.Bundle.Clear
    rw [← hy.d_incl_push,eq]
    exact l
  have hz := rational c
  let b : Broach A := ⟨hy.subbundle,hz.quotBundle,(A.sat y).incl,
    (hy.subbundle.sat z).proj,hy.satMono_incl,(hy.subbundle.sat z).proj_epic⟩
  have i : b.inc = y.incl := hy.subbundle_map
  have q : b.proj = z.proj := hz.quotBundle_map
  refine ⟨b,?_,?_,Arith.Bundle.neutral_quotBundle_of_clear
    (Arith.Bundle.neutral_subbundle_of_clear n hy h) hz c⟩
  · rw [lo,i,q,Sb.ker_proj]; exact eq
  · rw [hi,i,Sb.range_incl]


theorem router : Router b.lo b.hi b.route := by
  refine router_of_span b.inc b.proj b.monic rfl rfl (Sb.rk_bot _) (fun x => ?_) (fun x => ?_)
  · exact (len _).sb_push_monic b.monic _
  · rw [inf_comm]
    exact eq_sub_of_add_eq ((len _).sb_push_add ..)

theorem top : b.route ⊤ = ⊤ := by
  have e : b.proj.Epic := b.mid.epic_map _ b.epi
  rw [route,Mor.pull_top,Mor.push_top,e.range]

theorem degree (c : A.Clear b.lo) (x) :
    b.tgt.d (b.route x) = A.d (b.hi ⊓ x ⊔ b.lo) := by
  have d₁ (u) : A.d (b.inc.push u) = b.mid.d u := b.mid.d_push _ b.sat u
  have d₂ (v) : b.mid.d (b.proj.pull v) = b.mid.d b.proj.ker + b.tgt.d v :=
    b.mid.d_pull _ b.epi v
  have zero : b.mid.d b.proj.ker = 0 := (d₁ _).symm.trans c
  rw [← zero_add (b.tgt.d _), ← zero, ← d₂, ← d₁, route, Mor.pull_push,
    b.inc.gc.l_sup, b.inc.push_pull, inf_comm]
  rfl

section
variable (v : R.Place) (a d : ℝ)

local notation "IR" => AF.map (v.reduce a d) b.i
local notation "QR" => AF.map (v.reduce a d) b.q

def wet (x) := (QR).push ((IR).pull x)

variable {v} (s : Arith.Specialization v) [s.Good]

local notation "w" => s.sp a d

private theorem rim (x) : (IR).push (w b.mid x) = w A (b.inc.push x) := by
  refine eq_of_le_of_rk_ge (s.push_sp_le a d b.mid A b.i le_rfl) ?_
  have h : rk ((IR).push (w b.mid x)) = rk (w b.mid x) :=
    R.deg_push_of_monic (b.sat.reduce_monic ..) _
  have k : rk (b.inc.push x) = rk x := (len _).sb_push_monic b.monic x
  rw [h,s.rk_sp,s.rk_sp,k]

private theorem ker : w b.mid b.proj.ker = (QR).ker := by
  have le : (QR).push (w b.mid b.proj.ker) ≤ w b.tgt ⊥ :=
    s.push_sp_le _ _ _ _ b.q b.proj.push_ker.le
  rw [s.sp_bot,Mor.push_le_iff,Mor.pull_bot] at le
  refine eq_of_le_of_rk_ge le ?_
  have epi : b.proj.Epic := b.mid.epic_map _ b.epi
  have e := (v.reduce_rightExact a d).map_epic b.epi
  have h : rk (b.proj.push ⊤) + rk (⊤ ⊓ b.proj.ker) = rk (⊤ : b.mid.Cut) :=
    (len _).sb_push_add ..
  rw [Mor.push_top,epi.range,top_inf_eq] at h

  have k : rk ((QR).push ⊤) = rk (⊤ : Sb ((v.reduce a d) b.mid.obj)) - rk (⊤ ⊓ (QR).ker) :=
    R.deg_push ..
  rw [Mor.push_top,e.range,top_inf_eq, ← s.sp_top a d b.tgt, ← s.sp_top a d b.mid,
    s.rk_sp,s.rk_sp, ← h,mul_add] at k
  rw [s.rk_sp]
  linarith only [k]

theorem wetRouter : Router (w A b.lo) (w A b.hi) (b.wet v a d) := by
  refine router_of_span IR QR (b.sat.reduce_monic ..) ?_ ?_
    Arith.rk_sb_bot (fun _ => R.deg_push_of_monic (b.sat.reduce_monic ..) _) (fun _ => ?_)
  · rw [← b.ker a d s,b.rim]
    rfl
  · have h := b.rim a d s ⊤
    rw [s.sp_top,Mor.push_top,Mor.push_top] at h
    exact h
  · rw [inf_comm]; exact R.deg_push ..


theorem specializes {x}
    (l : w A (b.lo ⊓ x) = w A b.lo ⊓ w A x)
    (h : w A (b.hi ⊓ x) = w A b.hi ⊓ w A x) :
    b.wet v a d (w A x) = w b.tgt (b.route x) := by
  have rg : (IR).range = w A b.hi := by
    have t := b.rim a d s ⊤
    rw [s.sp_top,Mor.push_top,Mor.push_top] at t
    exact t
  have mid : w b.mid (b.inc.pull x) = (IR).pull (w A x) := by
    have eq : (IR).push (w b.mid (b.inc.pull x)) =
        (IR).push ((IR).pull (w A x)) := by
      rw [b.rim,b.inc.push_pull, Mor.push_pull,rg,inf_comm x,
        show b.inc.range = b.hi from rfl,h,inf_comm]
    rw [← (b.sat.reduce_monic v a d).pull_push (w b.mid _),eq,
      (b.sat.reduce_monic ..).pull_push]
  refine eq_of_le_of_rk_ge ?_ ?_
  · rw [wet,← mid]
    exact s.push_sp_le _ _ _ _ _ le_rfl
  · rw [(b.wetRouter a d s).rank,← l,← h,s.rk_sp,s.rk_sp,s.rk_sp,
      b.router.rank,mul_sub]

end


private theorem le_ker (A B : R.Bundle) (f : Mor A.obj B.obj) {V}
    (le : A.fiber V ≤ (A.map B f).ker) : V ≤ f.ker := by
  rw [← f.pull_bot, ← Mor.push_le_iff, le_bot_iff, ← B.fiber_eq_bot, A.fiber_push B,
    ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot]
  exact le

private theorem lift {f : Mor A'.gen A.gen}
    (m : A'.Integral A f) (le : f.range ≤ b.hi) :
    ∃ g, A'.Integral b.mid g ∧ g ≫ₐ b.inc = f := by
  obtain ⟨F,rfl⟩ := m
  have lo : F.range ≤ b.i.range := by
    have := b.sat.bundle
    let D := Arith.Bundle.of b.i.range.quot
    rw [← Sb.ker_proj b.i.range]
    refine le_ker A D _ ?_
    rw [← A.fiber_ker D,Sb.ker_proj,A'.fiber_range A,b.mid.fiber_range A]
    exact le
  obtain ⟨g,hg⟩ := b.sat.monic.exists_lift F lo
  exact ⟨_,⟨g,rfl⟩, by rw [inc,Arith.Bundle.map_seq_map,hg]⟩

private theorem desc {f : Mor b.mid.gen A'.gen}
    (m : b.mid.Integral A' f) (le : b.proj.ker ≤ f.ker) :
    ∃ g, b.tgt.Integral A' g ∧ b.proj ≫ₐ g = f := by
  obtain ⟨F,rfl⟩ := m
  obtain ⟨g,hg⟩ := b.epi.exists_desc F (le_ker b.mid A' F (by rw [b.mid.fiber_ker b.tgt]; exact le))
  exact ⟨_,⟨g,rfl⟩,by rw [proj,Arith.Bundle.map_seq_map,hg]⟩

/-- Map across layers. -/
theorem across (e : Broach A') {f : Mor A.gen A'.gen} (m : A.Integral A' f)
    (l : f.push b.lo ≤ e.lo) (h : f.push b.hi ≤ e.hi) :
    ∃ g, b.tgt.Integral e.tgt g ∧ ∀ x y, f.push (b.hi ⊓ x) = e.hi ⊓ y →
      g.push (b.route x) = e.route y := by
  have ib : b.mid.Integral A b.inc := ⟨_,rfl⟩
  have qe : e.mid.Integral e.tgt e.proj := ⟨_,rfl⟩
  obtain ⟨k,ik,hk⟩ := e.lift (ib.seq m) (by
    rw [← Mor.push_top, Mor.seq_push,Mor.push_top]
    exact h)
  have lo : k.push b.proj.ker ≤ e.proj.ker := by
    rw [← e.monic.pull_push e.proj.ker, ← Mor.push_le_iff, ← Mor.seq_push,hk,Mor.seq_push]
    exact l
  obtain ⟨g,ig,hg⟩ := b.desc (ik.seq qe) (by
    rw [← (k ≫ₐ e.proj).pull_bot, ← Mor.push_le_iff, Mor.seq_push, Mor.push_le_iff, Mor.pull_bot]
    exact lo)
  refine ⟨g,ig,fun x y hxy => ?_⟩
  have eq : k.push (b.inc.pull x) = e.inc.pull y := by
    have z : e.inc.push (k.push (b.inc.pull x)) = e.inc.push (e.inc.pull y) := by
      rw [← Mor.seq_push,hk,Mor.seq_push,Mor.push_pull,Mor.push_pull,inf_comm x,inf_comm y]
      exact hxy
    rw [← e.monic.pull_push (k.push _),z,e.monic.pull_push]
  rw [route,← Mor.seq_push,hg,Mor.seq_push,eq,route]

end Broach

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
