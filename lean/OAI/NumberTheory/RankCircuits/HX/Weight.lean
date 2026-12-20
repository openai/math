/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.HX.ZoneDim
public import OAI.NumberTheory.RankCircuits.HX.WirePi
public import OAI.NumberTheory.RankCircuits.NSA.IPredSum

/-!
# Weights on zones
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX
open NSA
set_option synthInstance.maxSize 4096

/-- A nonnegative weight which grades and is subadditive on products. -/
structure IsWeight {G : Scale} {kx : Sig G} {C : HX G kx} (w : ∀ {A}, C.Zone A → G.R) : Prop where
  isLegal : Legal (@w)
  nonneg {A} (U : C.Zone A) : 0 ≤ w U
  grade {A B} (U : C.Zone A) (f : kx.Arr A B) : w (U.ker f) + w (U.image f) ≤ w U
  prod_le {A B} (U : C.Zone A) (V : C.Zone B) : w (U.prod V) ≤ w U + w V

variable {G : Scale} {kx : Sig G} {C : HX G kx} {s : Obs G} {A B D : kx.Wire}

namespace IsWeight
variable {w : ∀ {A}, C.Zone A → G.R}
variable (hw : IsWeight (@w))
include hw

theorem bot : w (⊥ : C.Zone A) = 0 := by
  have g := hw.grade ⊥ (Knobs.id A)
  rw [Zone.image_bot, Zone.ker_bot] at g
  linarith [hw.nonneg (⊥ : C.Zone A)]

theorem image_le (U : C.Zone A) (f : kx.Arr A B) : w (U.image f) ≤ w U := by
  linarith [hw.grade U f, hw.nonneg (U.ker f)]

theorem prod (U : C.Zone A) (V : C.Zone B) :
    w (U.prod V) = w U + w V := by
  apply le_antisymm (hw.prod_le U V)
  let K := (U.prod V).ker (Knobs.snd A B)
  have g : K.image (Knobs.fst A B) = U := by
    ext x
    simp [K,Zone.mem_image,Pin.exists_pair,and_assoc]
  apply le_trans _ (hw.grade (U.prod V) (Knobs.snd A B))
  rw [Zone.prod_image_snd]
  exact add_le_add_left (by simpa only [g] using hw.image_le K (Knobs.fst A B)) _


/-- Equality on a split surjection. -/
theorem split (U : C.Zone A) (V : C.Zone B) (f : kx.Arr A B) (g : kx.Arr B A)
    (hf : U.image f ≤ V)
    (hg : ∀ y : C.Pin ⊤ B, y ∈ₕ V → C.act g y ∈ₕ U ∧ C.act f (C.act g y) = y) :
    w U = w (U.ker f) + w V := by
  apply le_antisymm
  · let p := Knobs.fst A B + g.comp (Knobs.snd A B)
    have e : ((U.ker f).prod V).image p = U := by
      ext x
      simp [p,Zone.mem_image,Pin.exists_pair]
      constructor
      · rintro ⟨a,b,⟨⟨ha,-⟩,hb⟩,rfl⟩
        exact U.add_mem ha (hg b hb).1
      · intro hx
        have hb := hf (Zone.act_mem_image f hx)
        obtain ⟨ha,eq⟩ := hg _ hb
        exact ⟨_,_,⟨⟨U.sub_mem hx ha,by simp [eq]⟩,hb⟩, by simp⟩
    simpa [e, hw.prod] using hw.image_le ((U.ker f).prod V) p
  · have e : U.image f = V := by
      refine le_antisymm hf (Zone.le_iff.mpr fun y hy => Zone.mem_image.mpr ⟨_, hg _ hy⟩)
    simpa [e] using hw.grade U f

variable {I : NSA.Obj.{0}} [G.Small I] {W : I → kx.Wire}

open IPred

theorem pi (U : ∀ i, C.Zone (W i))
    (hW : Legal W := by legal) (hU : Legal U := by legal) :
    w (Zone.pi U) = Scale.sum (fun i => w (U i)) := by
  classical
  have hwL := hw.isLegal
  let P (s : IPred I) := Zone.pi fun i => if i ∈ s then U i else ⊥
  have step (s) (i : I) (hi : i ∉ s) :
      w (P (plus i s)) = w (P s) + w (U i) := by
    let S := plus i s
    have hiS : i ∈ S := by simp [S]
    have k : (P S).ker (Knobs.eval W i) = P s := by
      ext x
      simp (disch := licit) only [P,S,Zone.mem_ker,Zone.mem_pi,mem_plus,Pin.act_eval]
      constructor
      · rintro ⟨hx,he⟩ j
        by_cases h : j = i
        · subst j; simp [he]
        simpa [h] using hx j
      · intro hx
        have e : x.eval i = 0 := by simpa [hi] using hx i
        refine ⟨fun j => ?_,e⟩
        by_cases h : j = i
        · subst j; simp [e]
        simpa [h] using hx j
    rw [← k]
    refine hw.split (P S) (U i) (Knobs.eval W i) (Knobs.single W i) ?_ ?_
    · simpa [hiS] using Zone.image_eval_pi_le (fun j => if j ∈ S then U j else ⊥) i
    · intro y hy
      simp (disch := licit) [P]
      intro j
      by_cases h : j = i
      · subst j; simpa [hW,hiS]
      rw [Pin.eval_act_single_of_ne h]
      exact Zone.zero_mem _
  simpa [P, hw.bot] using ipred_eq_sum (fun s => w (P s)) (fun i => w (U i)) step

end IsWeight

theorem dim_isWeight : IsWeight (@Zone.dim G kx C) where
  isLegal := by legal
  nonneg U := U.dim_nonneg
  grade U f := (U.dim_ker_add_image f).le
  prod_le U V := (U.dim_prod V).le

theorem Zone.dim_pi {I : NSA.Obj.{0}} [G.Small I] {W : I → kx.Wire}
    (U : ∀ i, C.Zone (W i))
    (hW : Legal W := by legal) (hU : Legal U := by legal) :
    (Zone.pi U).dim = Scale.sum (fun i => (U i).dim) :=
  dim_isWeight.pi U

end OAI.NumberTheory.RankCircuits.HX
