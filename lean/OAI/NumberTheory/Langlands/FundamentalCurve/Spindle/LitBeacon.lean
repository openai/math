module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Beacon
public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.LitClaim
import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.Sift

/-!
# Opposite prefix comparison after sifting
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spindle


open scoped Ac
open Var Mirror
variable {M : ModeAlg} {N C : Ac.{0}} [Tensor N] [Abel C] [Tensor C]
variable {S : Stage M N C}

variable {ι : Type} [Fintype ι] [LinearOrder ι] {X Y : C} {d : Drum S ι X Y}

namespace Scroll
variable (a : Scroll d)

lemma cart_read (i) (Z : Sb Y) :
    cart a.wrap (a.read Z i) = tapCut d.s d.g (a.k i) Z := by
  simp only [cart,read,a.stamp,tapCut,Drum.atCut,beltAt]
  rw [← d.g.range]
  congr 1
  ext x
  simp only [RelA.mem_pull, Sb.mem_inf, RelA.mem_range]
  exact ⟨fun ⟨y,⟨z,_⟩,h⟩ => ⟨y,z,h⟩,fun ⟨y,z,h⟩ => ⟨y,⟨z,_,h⟩,h⟩⟩

end Scroll

variable [Measured C] [LengthComplete C]

structure Peak {L : Type} [CompleteLattice L] [Ranked L] (u v : L) (d : Degree L)
    (t : ℝ) (r : L) : Prop where
  box : r ∈ Set.Icc u v
  max : ∀ z ∈ Set.Icc u v, d.net t z ≤ d.net t r

namespace Lit

variable {a : Scroll d} {H : S.Horizons} {x : M.Probe d.s.slot} {b : Grid d.s d.g}
variable (l : Lit a H x b)
include l
variable {U V W Z : Sb Y}


private lemma ticket (hw : d.g.split.Stable W) (f : l.batch.Accepts (a.read W)) (t) :
    b.d.net t W = ↑(∑ i, l.batch.lot t (a.read W i)) := by
  rw [Degree.net,l.paid hw f]
  simp [Batch.lot,Finset.sum_sub_distrib, ← Finset.mul_sum,a.rk_read hw,Batch.tab]

lemma peak (hu : d.g.split.Stable U) (hv : d.g.split.Stable V) {t}
    (r : a.Tray) (h : ∀ i, l.batch.High (a.read U i) (a.read V i) t (r i)) :
    Peak U V b.d t (a.write r) := by
  refine ⟨⟨(a.read_le hu).mp ?_,(a.read_le (a.stable _)).mp ?_⟩,?_⟩
  · rw [a.back]; exact fun i => (h i).mem.1
  · rw [a.back]; exact fun i => (h i).mem.2
  intro z hz
  obtain ⟨s,rule,stable⟩ := Sift.sort d.g.split
  have p : b.d.net t z ≤ b.d.net t (s z) := by
    rw [Degree.net,Degree.net,rule.size]
    exact add_le_add (rule.price b.d l.part_zero _) le_rfl
  refine p.trans ?_
  by_cases g : b.d (s z) = ⊥
  · simp [Degree.net,g]
  have lo := rule.mono hz.1
  have hi := rule.mono hz.2
  rw [rule.fixed hu] at lo
  rw [rule.fixed hv] at hi
  have val := l.accept (stable _) g
  rw [l.ticket (stable _) val,l.ticket (a.stable _),a.back]
  · exact EReal.coe_le_coe_iff.mpr (Finset.sum_le_sum fun i _ => (h i).high _
      ⟨(a.read_le hu).mpr lo i,(a.read_le (stable _)).mpr hi i⟩ (val i))
  · rw [a.back]
    exact fun i => (h i).accepts

lemma beacon {b' : Grid d.s d.g} (k : Lit a H x b')
    {P} (op : b.Opposite P b')
    (hu : d.reg U) (hv : d.reg V) (uv : U ≤ V) (t) :
    ∃ r s, Peak U V b.d t r ∧ Peak U V b'.d t s ∧ d.g.split.Stable r ∧
      ∀ z, d.g.split.Stable z → (∀ i, P (tapCut d.s d.g i z)) → ∀ ε > 0,
        ∃ w, d.reg w ∧ rdist r w ≤ rdist r z + rdist s z + ε := by
  choose r s R S e using fun i => l.batch.beacon k.batch l.lined
    (a.clear hu i) (a.clear hv i) ((a.read_le hu.1).mpr uv i) (op _) t
  refine ⟨_,_,l.peak hu.1 hv.1 r R,k.peak hu.1 hv.1 s S,a.stable r,fun z hz g ε he => ?_⟩
  obtain ⟨δ,hd,hδ⟩ := exists_pos_mul_lt he (a.n : ℝ)
  choose w W c using fun i => e i (a.read z i) (by rw [a.cart_read]; exact g _) δ hd
  refine ⟨a.write w,a.writes W,?_⟩
  rw [← a.read_pair (a.stable r) (a.stable w), ← a.read_pair (a.stable r) hz,
    ← a.read_pair (a.stable s) hz,a.back,a.back,a.back]
  refine (Finset.sum_le_sum fun i _ => c i).trans ?_
  rw [Finset.sum_add_distrib,Finset.sum_add_distrib]
  exact add_le_add le_rfl (by simpa using hδ.le)

end Lit

end OAI.NumberTheory.Langlands.FundamentalCurve.Spindle
