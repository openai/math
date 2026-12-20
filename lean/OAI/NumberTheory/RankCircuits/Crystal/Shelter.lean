/- Changed for OAI.NumberTheory.EllipticRank. -/
module
public import OAI.NumberTheory.RankCircuits.VF.Ratio
public import OAI.NumberTheory.RankCircuits.Crystal.Guarded
public import OAI.NumberTheory.RankCircuits.Harp.Recital

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Archive
open NSA

open Growth ScaleSeq Square Igneous HX
set_option synthInstance.maxSize 4096

variable (z : Archive)

open Arena Tunnel
variable [PlaceAPI] [Rails] [z.Ukulele]
variable {s : Slot} {l : Low s}

open Harp Dynamo Crystal.Port
variable {X : z.Z.Pt} {C : NSA.Obj.{0}} {c : ToneSpace z.E ⟶ᵢ C} {m n : Rod z.E}

section
omit [PlaceAPI] [Rails]
variable {z} {I : NSA.Obj.{0}} {P : Harp.Pool z.E I} {g : Scale} {q : ℝˢ}

lemma Resonates.taps (h : z.Resonates g P X)
    (v : Slant I) (f : Fine z.E g q)
    (m : ∀ b i, g.Mod (P.factor q i * v b i)) (i) :
    g.Mod (z.tap (P.rod v) q (std i) X).val :=
  (h.costs_peep v (priced_basic _ (std i)) f m).mod

variable [z.RichHarp]

lemma Bass.guarded (h : z.Bass P X)
    {v : Slant I} (bass : BassMod v) (f : Fine z.E gS q)
    (m : ∀ b i, gS.Mod (P.factor q i * v b i)) :
    z.Guarded X (P.rod v) q :=
  ⟨f, by trop [h.leash bass], h.toResonates.taps v f m⟩

end

/-- Tight control of a rod/query at zone g. -/
structure Shelter (g : Scale) (X : z.Z.Pt) (m : Rod z.E) (q : ℝˢ) : Prop where
  zone : Harp.Zone g
  gentle : z.Gentle X
  box : X.box rail
  fits : X.Fits g
  guarded : z.Guarded X m q
  price : g.Mod (z.toot X m q)

variable {z} {g : Scale} {q r : ℝˢ}

omit [PlaceAPI] [Rails] in
theorem StageRow.shelter [z.RichHarp] {a t} (h : z.StageRow a t X) (zone : Harp.Zone g)
    {v} (bass : BassMod v) (f : Fine z.E gS q)
    (m : ∀ b i, g.Mod (profile z.E a t v q b i)) :
    z.Shelter g X (oneRow z.E a v) q := by
  have recit := h.plays zone
  rw [← register_rod (t:=t)]
  simp only [profile_entry] at m
  exact ⟨zone, recit.gentle, h.railed, recit.fits,
    h.bassRow.guarded bass f (fun b i => by trop [m b i]),
    (recit.toResonates.costs_toot v (by trop) m).mod⟩

variable {f : z.k.Iris → ActorMat z.E} {u : (z.Pool s).Aut} {j : ℕˢ}

omit [z.Ukulele] in
private lemma near_small_owe (hX : z.Exposed l X) (fits : X.Fits g) (le : g ≤ gS)
    {x : gS.R} (tiny : g.Tiny x.val)
    (h : ((u (z.onto l X)).owe (z.onto l X) (-x)).val ≤ₐ[g.v] 0) :
    (u (z.onto l X)).Near g (z.onto l X) := by
  obtain ⟨a,m,box⟩ := fits
  let b := gS.res a
  have mb : g.Mod b.val := by unfold b; rtrop
  have bb := hX.box (b:=b) (by unfold b; rtrop) box
  generalize z.onto l X = y at h bb ⊢
  have d := ((u.box y b).mpr bb).d_sq_le bb
  have t := (u y).owe_triangle y y (-x) x
  rw [Pt.owe_self,z.pool_mass l,mul_one,neg_add_cancel] at t
  have s := (u y).owe_neg y 0
  rw [Obj.Iso.tr,sub_self,neg_zero,zero_mul,add_zero] at s
  have z1 : g.Tiny ((u y).d₁ y).val := by unfold Pt.d₁; rtrop
  rtrop

/-- Tiny regime of coupon lemma; for freeze. -/
theorem coupon_sheltered [z.RichHarp] (hX : z.Exposed l X)
    (hm : z.Shelter g X m q) (hn : z.Shelter g X n r)
    (hu : z.Badge u f) (hj : g.Tiny (j / tiltBudget))
    (each : ∀ p, z.Stop s p → ∃ d e, 0 ≤ d ∧ d ≤ roof z.E ∧ 0 ≤ e ∧ e ≤ roof z.E ∧
      (∀ i : z.k.Iris, i.p = p → Raw (tileColor z.E) m n i j d e (f i)) ∧
      g.Tiny (d*q) ∧ g.Tiny (e*r)) :
    (u (z.onto l X)).Near g (z.onto l X) := by
  have le := hm.zone.2
  refine near_small_owe hX hm.fits le (x:=gS.res (j / tiltBudget)) (by rtrop) ?_
  refine coupon_guarded hX hm.gentle hm.guarded hn.guarded hu (by trop) le fun p hp => ?_
  obtain ⟨d,e,pd,bd,pe,be,w,td,te⟩ := each p hp
  exact ⟨d,e,pd,bd,pe,be,by trop,by trop,w,by trop [hm.price,hn.price]⟩

end OAI.NumberTheory.RankCircuits.Archive
