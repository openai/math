module

public import OAI.NumberTheory.Langlands.Law.Low
public import OAI.NumberTheory.Langlands.Law.Row
public import OAI.NumberTheory.Langlands.Law.Refit
public import OAI.NumberTheory.Langlands.Law.Push

/-!
# Thick on the output side

Two applications of row projection certificates turn a pivot into
one passing PP implications.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands
open scoped Ac
open Row

variable {C A : Ac.{0}} [Tensor A] [Abel A] [Measured A] [TensorMeasured A]
variable {F G : AF C A} {a : A}

namespace Binder
variable {x : C} (V : Binder (packet x a))

def grow (T : A) : Binder (packet x (a ⊗ₒ T)) :=
  V.map ((BoxAc.action C A).right T)

theorem grow_on (T : A) (F : AF C A) :
    (V.grow T).on F = inflate (V.on F) T :=
  (V.carry (tRight_exact T) ((spin.roll F).right T)).symm

end Binder
namespace Pivot
variable (v : Pivot F G) (V : Binder (packet v.x a))

theorem growD (T : A) :
    v.portD (V.grow T) = inflate (v.portD V) T := by
  rw [portD,portD,inflate,(inflate_carry ..).subVia_pull (tRight_exact T),V.grow_on]

theorem growE (T : A) :
    v.portE (V.grow T) = inflate (v.portE V) T := by
  rw [portE,portE,inflate,(inflate_carry ..).subVia_push (tRight_exact T),V.grow_on]

/-- An input detected implies a density witness for the output. -/
def Heavy (d : ℝ) :=
  ∀ {a} (V : Binder (packet v.x a)), 0 < (len A).sb (v.portD V) →
    ∃ T I, d * (len A).sb I < ap (v.portE (V.grow T)) I

theorem bill {r : ℝ} (low : v.Low r) (I : Sb a) :
    ap (v.portD V) I ≤ (len A v.l - r) * (len A).sb I + ap (v.portE V) I := by
  have h := low (V.pullWire I.incl)
  rw [expense_eq,backD] at h
  have k := (len A).sb_add_quot ((v.l ◁ₐ I.incl).pull (v.portD V))
  rw [len_tObj] at k
  rw [ap_pull,ap_pull,sub_mul]
  change _ ≤ len A v.l * len A I.obj - r * len A I.obj + _
  linarith only [h,k,(len A).sb_mono (Mor.push_le_iff.mp (v.backE V I.incl))]

variable {Y W : A}

theorem miss_ker (f : Mor v.l Y) :
    miss f (v.portD V) = (len A).sb ((v.shrink f.ker).portD V) := by
  let i := f.ker.incl ▷ₐ a
  have m : i.Monic := (tRight_exact a).map_monic f.ker.incl_monic
  have e : i.range = (f ▷ₐ a).ker := (tRight_exact a).sub_ker f
  rw [miss,← e,← Mor.push_pull,Length.sb_push_monic _ m,portD,← Mor.seq_pull]
  unfold i
  rw [← wr_seq]
  rfl

variable {v} {r d : ℝ}

theorem Low.heavy (low : v.Low r) (w : len A W = 1)
    {f : Mor (v.l ⊗ₒ W) Y} (hf : Certified f) (m : len A v.l - r + d ≤ len A Y) :
    ((v.map (tRight W)).shrink f.ker).Heavy d := by
  let u := v.map (tRight W)
  intro a Z pos
  let V : Binder (packet v.x a) := Z
  obtain ⟨T,I,_,p⟩ := hf (v.portD V)
  have e : u.portD V = boost (v.portD V) W := map.ampD ..
  rw [← e,u.miss_ker,← v.growD] at p
  refine ⟨T,I,?_⟩
  change _ < ap ((v.map (tRight W)).portE (V.grow T)) I
  have z : (v.map (tRight W)).portE (V.grow T) = boost (v.portE (V.grow T)) W :=
    map.ampE ..
  rw [z,ap_boost,w,one_mul]
  have c := mul_le_mul_of_nonneg_right m (show 0 ≤ (len A).sb I from (len A).nonneg _)
  rw [add_mul] at c
  linarith only [pos.trans_le p,c,v.bill (V.grow T) low I]

theorem Heavy.amp (h : v.Heavy d) (w : len A W = 1) :
    (v.map (tRight W)).Heavy d := by
  intro a V pos
  rw [map.ampD,(tRight_scales W).len_subVia,w,one_mul] at pos
  obtain ⟨T,I,p⟩ := h V pos
  refine ⟨T,I,?_⟩
  rw [map.ampE]
  change _ < ap (boost _ W) _
  rw [ap_boost,w,one_mul]
  exact p

theorem Heavy.down (h : v.Heavy (len A Y)) (f : Mor v.r Y)
    (z : miss f (v.portE V) = 0) :
    v.portD V = ⊥ := by
  apply (len_faithful A).sb_eq_zero.mp
  refine le_antisymm (le_of_not_gt fun pos => ?_) ((len A).nonneg _)
  obtain ⟨T,I,k⟩ := h V pos
  rw [v.growE] at k
  exact k.not_ge (ap_of_miss_zero _ _ f (by rw [miss_inflate,z,mul_zero]))

theorem Heavy.tilt (h : v.Heavy (len A v.l)) (f : Mor v.r v.l)
    (I : Sb a)
    (e : miss f (v.portE V) ≤ ap (v.portE V) I - len A v.l * (len A).sb I) :
    v.portD V ≤ (f ▷ₐ a).push (v.portE V) := by
  obtain ⟨c,g⟩ := exact_tail _ _ f e
  apply le_trans _ c
  have p := h.down (V.send I.proj) f (by rw [sendE]; exact g)
  have z : (tLeft v.l).sub I = (v.l ◁ₐ I.proj).pull ⊥ :=
    ((tLeft_exact v.l).sub_eq_ker_proj I).trans (Mor.pull_bot _).symm
  rw [z,← Mor.push_le_iff]
  exact (v.sendD V I.proj).trans p.le

theorem Heavy.pass (h : v.Heavy (len A v.l)) (w : len A W = 1)
    {f : Mor (v.r ⊗ₒ W) (v.l ⊗ₒ W)} (hf : Certified f) :
    Pass (Law.amp F W) (Law.amp G W) (v.src ▷ₐ W) ((v.dst ▷ₐ W) ≫ₐ f) := by
  let u := v.map (tRight W)
  have k : u.Heavy (len A u.l) := by
    change u.Heavy (len A (v.l ⊗ₒ W))
    rw [len_tObj,w,mul_one]
    exact h.amp w
  intro a V
  rw [wr_seq,Mor.seq_push]
  change u.portD V ≤ (f ▷ₐ a).push (u.portE V)
  obtain ⟨T,I,t,p⟩ := hf (v.portE V)
  have e {b} (Z : Binder (packet v.x b)) :
      u.portE Z = boost (v.portE Z) W := map.ampE ..
  have m : miss f (u.portE (V.grow T)) ≤ ap (u.portE (V.grow T)) I - len A u.l * (len A).sb I :=
    calc
      _ = miss f (boost (v.portE V) W) := by
        rw [u.growE,miss_inflate,t,one_mul,e]
      _ ≤ _ := by rw [e,ap_boost,w,one_mul,v.growE]; exact p
  have z := k.tilt (v := u) (V.grow T) f I m
  rw [u.growD,u.growE,inflate,inflate,
    ← (inflate_carry ..).subVia_push (tRight_exact T)] at z
  exact (((tRight_scales T).faithful (by rw [t]; norm_num)).subVia_le_iff _).mp z

end Pivot
end OAI.NumberTheory.Langlands.Law

