module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Slit

import OAI.CategoryTheory.Langlands.ReductionTail
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Slit loss and delivery

A short pitch width suffices to detect loss through the composite:
bound loss there by covering through off-slit projections,
then enlarge before transporting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands
open scoped Ac
open EN Real

variable {K : LabelKit} {A : Lab K} {G : Geo K}
variable {m : Micro} {B R : ℝ} {a : Arcade m B}

/-- Two probe prices through a slit. -/
structure Slit.Crosses (s : Slit G A) (a : Arcade m B) (R : ℝ) (x : Echo G A)
    (y : State G A) : Prop where
  plus : ∃ z t, s.Step y z t ∧ 0 ≤ t ∧
    t*s.lo + 2*a.tick ≤ x.due m y z ∧
    √(workerClock m) * dist y z ≤ a.u * R
  minus : ∃ z t, s.Step y z t ∧ t ≤ 0 ∧
    t*s.hi + 2*a.tick ≤ x.due m y z ∧
    √(workerClock m) * dist y z ≤ a.u * R

/-- The beam crosses all the slits at y. -/
def Rotor.Crosses (r : Rotor G A) (a : Arcade m B) (R : ℝ) (x : Echo G A)
    (y : State G A) :=
  ∀ s ∈ r, s.Crosses a R x y

private theorem self_loss {C : Ac} [Abel C] [Measured C]
    {X : C} {f g : Mor X X} (h : f + g = aid _) (s : Sb X) :
    gap s (f.push s) ≤ rk (g.push s) := by
  have q : s ≤ g.push s ⊔ f.push s := by
    intro x hx
    refine Sb.mem_sup_iff.mpr ⟨g x,⟨x,hx,rfl⟩,x,hx,?_⟩
    rw [eq_sub_iff_add_eq, ← Mor.add_apply,h,Mor.aid_apply]
  refine (gap_mono_left q _).trans ?_
  rw [gap_eq,sup_right_idem, ← gap_eq,gap]
  exact sub_le_self _ ((len C).sb_nonneg _)

variable [GenericKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  {D : FB C}

section
variable {P : FG C} {L : LForm P} {y : L.Cell} (d : Portrait y D)
  {f g : Mor P P} (hf : CForm.Integral y.val y.val f)
  (hg : CForm.Integral y.val y.val g)

private theorem twin (h : f + g = aid _) (H : ℝ) (v : Sb P) :
    gap (d.patch H v) (d.freight d hf H v) ≤ rk (d.freight d hg H v) := by
  apply self_loss
  rw [← AF.map_add, ← (win H).map_aid]
  congr 1
  apply gen_faithful
  apply d.iso.hom_isIso.cancel_right.mp
  rw [AF.map_add,Mor.add_seq,Portrait.gen_lift,Portrait.gen_lift,
    ← Mor.seq_add,h,Mor.seq_aid,AF.map_aid,Mor.aid_seq]

private theorem both {k : Mor P P} (hk : CForm.Integral y.val y.val k)
    (e : k = f ≫ₐ g) (H : ℝ) (v : Sb P) :
    gap (d.patch H v) (d.freight d hk H v) ≤
      gap (d.patch H v) (d.freight d hf H v) + gap (d.patch H v) (d.freight d hg H v) := by
  subst k
  rw [add_comm,Portrait.freight, ← d.lift_seq d d hf hg,AF.map_seq,Mor.seq_push]
  exact (gap_triangle ..).trans (add_le_add le_rfl (Mor.gap_push ..))

private theorem patch_rk {H : ℝ} (hH : 0 ≤ H) (v : Sb P) :
    rk (d.patch H v) = rk v * H := by
  rw [Portrait.patch,rk_genRed,max_eq_left hH,mul_comm,Sb.rk_eq,
    (len _).sb_push_monic d.iso.inv_monic, ← Sb.rk_eq]

private theorem earn [LocalCore C] (v : Sb P) {t H ε E : ℝ}
    (ht : 0 < t) (ht' : t ≤ H)
    (h : gap (d.patch t v) (d.freight d hf t v) ≤ ε) (cost : ε * H ≤ E * t) :
    Exhibit H (d.freight d hf H v) (rk v) 0 E := by
  refine Exhibit.enlarge (le := ht') ?_ ht (thick_freight ..) (ε := ε) (by simpa)
  rw [Portrait.freight, ← Mor.seq_push, ← down_nat,Mor.seq_push,
    Portrait.patch,genRed_down]
  change Exhibit _ (d.freight d hf t v) _ _ _
  refine ⟨le_rfl,thick_freight ..,?_⟩
  rw [sub_zero,max_eq_left ht.le, ← patch_rk d ht.le,through,spend_killed (killed_win ..)]
  rw [gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero]
  rw [gap_eq] at h
  exact (sub_le_sub_right (rk_mono le_sup_left) _).trans h

end

variable [VelocityKit.{0}] [LocalCore C] [SemTensor C] [TailTensor C]
  {F : RateAtlas K} {p : Nat.Primes} [BT.AptAPI.{0}] {q : Vocalist F p C}
  [ResidueKit.{0}] [TangentAPI.{0,0}]
  (hq : q.Valid)
  {x : Echo q.geo A} {y : State q.geo A}
  (d : Portrait (q.vocal.draw y) D)
  {v : q.vox.cuts A} {L : ℝ}
  (bv : Bond q m x L v) (hR : a.Range R)

include bv hR

namespace Slit

variable {s : Slit q.geo A}

private lemma passes (h : s.Lit y) {z : State q.geo A} {t c : ℝ} (g : s.Step y z t)
    {I : Set ℝ} (hI : MeasurableSet I)
    (price : c + 2*a.tick ≤ x.due m y z)
    (short : √(workerClock m) * dist y z ≤ a.u * R)
    (bound : ∀ r ∈ Iᶜ, t*r ≤ c) :
    gap (d.patch a.tick v) (d.freight d (h.arbitrary hq hI) a.tick v) ≤
      a.u * a.tip R * quota m L := by
  have k := bv.cover hq d d (h.arbitrary hq hI.compl)
    (g.arbitrary hq hI.compl bound) hR short (l:=a.tick) (by linarith) a.tick_pos.le
  rw [Sealed,spend_killed (killed_win ..),gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero] at k
  refine (twin d _ (h.arbitrary hq hI.compl) ?_ _ _).trans k
  rw [Meter.proj_compl _ hI,add_sub_cancel]

private lemma loss (h : s.Lit y) (k : s.Crosses a R x y) :
    gap (d.patch a.tick v) (d.freight d (h.safe hq) a.tick v) ≤
      2 * (a.u * a.tip R * quota m L) := by
  obtain ⟨_,_,g,ht,p,e⟩ := k.plus
  obtain ⟨_,_,f,hu,r,l⟩ := k.minus
  have q₁ := passes hq d bv hR h g (I := Set.Ici s.lo) measurableSet_Ici p e
    (fun _ h => mul_le_mul_of_nonneg_left (le_of_not_ge h) ht)
  have q₂ := passes hq d bv hR h f (I := Set.Iic s.hi) measurableSet_Iic r l
    (fun _ h => mul_le_mul_of_nonpos_left (le_of_not_ge h) hu)
  rw [two_mul]
  refine (both d (h.arbitrary hq (I := Set.Ici s.lo) measurableSet_Ici)
    (h.arbitrary hq (I := Set.Iic s.hi) measurableSet_Iic) _ ?_ _ _).trans (add_le_add q₁ q₂)
  rw [← Meter.proj_inter _ measurableSet_Ici measurableSet_Iic, Set.Ici_inter_Iic]
  rfl

end Slit

namespace Rotor

variable {r : Rotor q.geo A}

private lemma loss (h : r.Lit y) (k : r.Crosses a R x y) :
    gap (d.patch a.tick v) (d.freight d (safe hq h) a.tick v) ≤
      r.length * (2 * (a.u * a.tip R * quota m L)) := by
  induction r with
  | nil =>
      rw [Portrait.freight]
      have e : d.lift d (safe hq h) = aid D := d.inc_refl
      rw [e,AF.map_aid,Mor.aid_push,gap_self]
      positivity
  | cons s r ih =>
      have hs := h _ List.mem_cons_self
      have hr : Lit r y := fun _ n => h _ (List.mem_cons_of_mem _ n)
      have ks := k _ List.mem_cons_self
      have kr : Crosses r a R x y := fun _ n => k _ (List.mem_cons_of_mem _ n)
      refine (both d (hs.safe hq) (safe hq hr) _ rfl _ _).trans ((add_le_add
        (Slit.loss hq d bv hR hs ks) (ih hr kr)).trans ?_)
      simp only [length,List.length_cons,Nat.cast_add,Nat.cast_one]
      exact le_of_eq (by ring)

private lemma safe_twice (h : r.Lit y) (k : r.Crosses a R x y)
    (len : (r.length : ℝ) ≤ B^2) :
    Exhibit a.H (d.freight d ((safe hq h).seq (safe hq h)) a.H v) (rk v) 0
      (a.u * B^40 * a.tip R * quota m L) := by
  have cost := loss hq d bv hR h k
  refine earn _ _ _ a.tick_pos (by growth unfold [Arcade.tick] [a.scope])
    ((both d (safe hq h) (safe hq h) _ rfl _ _).trans (add_le_add cost cost)) ?_
  growth unfold [Arcade.tick] [a.scope,len,a.tip_pos R,quota_pos m L]

end Rotor

omit bv hR

namespace Rotor

variable {r : Rotor q.geo A}

omit [ResidueKit] [TangentAPI] in
lemma exists_lens (hq : q.Valid) (h : r.Lit 0) :
    ∃ f : Mor (q.rep.wire A) (q.rep.wire A), (gen C).map f = r.clerk := by
  refine ⟨(hq.till A).lift (hq.till A) (safe hq h), ?_⟩
  have := (hq.till A).gen_lift (hq.till A) (safe hq h)
  change _ ≫ₐ aid _ = aid _ ≫ₐ _ at this
  rwa [Mor.seq_aid,Mor.aid_seq] at this

variable {f : Mor (q.rep.wire A) (q.rep.wire A)}

omit [ResidueKit] [TangentAPI] in
lemma admits_move (hq : q.Valid) (ho : r.Lit 0)
    (hf : (gen C).map f = r.clerk)
    (hy : r.Lit y) {s : Slit q.geo A} (hs : s ∈ r)
    {t : ℝ} (step : s.Step 0 y t) (ht : 0 ≤ t) :
    Admits q f y (t*s.hi) := by
  rw [Admits,hf]
  have g := fees hq ho hy hs step (c := t*s.hi)
    (fun _ e => mul_le_mul_of_nonneg_left e.2 ht)
  unfold Fees at g
  rw [hq.vocal.cold] at g
  exact g

include hq bv hR

theorem deliver (ho : r.Lit 0) (hy : r.Lit y)
    (len : (r.length : ℝ) ≤ B^2)
    (hf : (gen C).map f = r.clerk)
    {s : Slit q.geo A} (hs : s ∈ r) (step : s.Step 0 y 1)
    (short : √(workerClock m) * dist 0 y ≤ a.u * R)
    (k : r.Crosses a R x y)
    {u : ℝ} (hu : 0 ≤ u) (price : x.due m 0 y - s.lo + a.tick ≤ u) :
    Exhibit a.H (((win a.H).map f).push (genRed a.H v)) (rk v) u
      (a.u * B^50 * a.tip R * quota m L) := by
  obtain ⟨_,⟨d⟩⟩ := hq.studio.portray y
  have fee := fees hq hy ho hs step.rev (c := -s.lo)
    (fun z g => by simpa using g.1)
  rw [Fees,neg_neg] at fee
  have g := bv.exhibit hq (hq.till A) d (safe hq ho) (safe hq hy)
    (safe_twice hq d bv hR hy k len) fee hR short hu price
  have e : (hq.till A).lift (hq.till A) (safe hq ho) = f := by
    rw [Portrait.lift_eq,hf]
    exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  rw [Portrait.freight,e,hq.till_patch] at g
  refine g.weaken le_rfl ?_
  growth [a.scope,a.tip_pos R,quota_pos m L]

end Rotor
end OAI.NumberTheory.Langlands.LatticeModifications.Rates
