/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
/- Changed for OAI.NumberTheory.EllipticRank: sparse legality. -/
module
public import OAI.NumberTheory.RankCircuits.HX.Bar
public import OAI.NumberTheory.RankCircuits.NSA.MaxRange

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX
open NSA Obj
set_option synthInstance.maxSize 4096

variable {G : Scale} {kx : Sig G} {C : HX G kx} [C.Rolls]
variable {X Y : C.Obj} {U V : X.Sub} {B m n k : G.R}

private theorem exists_min {a b : G.R} (ab : a ≤ b)
    {f : G.R → G.R} (h : Legal f) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ ∀ y, a ≤ y → y ≤ b → f x ≤ f y := by
  simpa using Legal.max_interval (f := fun x => -f x) (by legal) ab

namespace Obj.Sub

variable {s t : G.R}

theorem depth_mono (e : U ≤ V) (t : G.R) : U.depth t ≤ V.depth t := by
  rw [depth_ker,depth_ker]
  exact dim_mono (inf_le_inf_right _ e)

theorem depth_mono_time (U : X.Sub) (e : s ≤ t) : U.depth s ≤ U.depth t :=
  sub_le_sub le_rfl (dim_mono (U.roll_anti e))

theorem depth_nonneg (U : X.Sub) (t : G.R) : 0 ≤ U.depth t := by rw [depth_ker]; exact dim_nonneg _

theorem depth_le (U : X.Sub) (t : G.R) : U.depth t ≤ U.dim :=
  sub_le_self _ (dim_nonneg _)

theorem depth_zero (U : X.Sub) : U.depth 0 = 0 := by simp [depth]

theorem depth_roll (U : X.Sub) (s0 : 0 ≤ s) (t0 : 0 ≤ t) :
    (U.roll s).depth t = U.depth (s+t) - U.depth s := by
  simp [depth,roll_roll _ s0 t0]

private theorem half (U : X.Sub) {a x b : G.R}
    (a0 : 0 ≤ a) (ax : a ≤ x) (e : a+b = 2*x) :
    U.depth a + U.depth b ≤ 2 * U.depth x := by
  have h := depth_mono (U.roll_anti ax) (x-a)
  rw [depth_roll _ (a0.trans ax) (sub_nonneg.mpr ax),
    depth_roll _ a0 (sub_nonneg.mpr ax),
    show x+(x-a) = b by cash, add_sub_cancel] at h
  cash

theorem depth_concave (U : X.Sub) {a b x : G.R}
    (a0 : 0 ≤ a) (ax : a ≤ x) (xb : x ≤ b) :
    (b-x)*U.depth a + (x-a)*U.depth b ≤ (b-a)*U.depth x := by
  obtain ⟨y,ay,yb,f⟩ := exists_min (ax.trans xb)
    (show Legal (fun y => (b-a)*U.depth y - ((b-y)*U.depth a + (y-a)*U.depth b)) by legal)
  rcases le_total (2*y) (a+b) with h|h
  · cash [U.half (b:=2*y-a) a0 ay (by cash), f (2*y-a) (by cash) (by cash), f x ax xb]
  · cash [U.half (a:=2*y-b) (x:=y) (b:=b) (by cash) (by cash) (by cash),
      f (2*y-b) (by cash) (by cash), f x ax xb]

theorem depth_ratio (U : X.Sub) (s0 : 0 ≤ s) (st : s ≤ t) :
    s * U.depth t ≤ t * U.depth s := by
  simpa only [depth_zero,mul_zero,zero_add,sub_zero] using U.depth_concave le_rfl s0 st

theorem depth_image_le (f : X ⟶ₕ Y) (U : X.Sub) (t : G.R) :
    (f.image U).depth t ≤ U.depth t := by
  have := f.leak_image_le U (U.roll t)
  rw [f.image_roll,leak,inf_eq_right.mpr (roll_le_self ..), leak,
    inf_eq_right.mpr (roll_le_self ..)] at this
  exact this

/-- Nakayama, basic form. -/
theorem eq_bot_of_full_roll (nilp : U.roll B = ⊥) (pos : 0 < s)
    (full : U ≤ U.roll s) : U = ⊥ := by
  rcases le_total B s with e|e
  · exact bot_unique (full.trans ((roll_anti U e).trans (le_of_eq nilp)))
  rw [← dim_eq_zero]
  have h := U.depth_ratio pos.le e
  rw [depth, nilp, dim_bot, depth, (roll_le_self ..).antisymm full] at h
  cash [U.dim_nonneg]

/-- Nakayama modulo another subspace. -/
theorem le_of_full_roll (nilp : U.roll B ≤ V) (pos : 0 < s)
    (full : U ≤ U.roll s ⊔ V) : U ≤ V := by
  rw [← V.proj_ker, ← Hom.preimage_bot, ← Hom.image_le]
  apply le_of_eq (eq_bot_of_full_roll (B:=B) ?_ pos ?_)
  · rw [← Hom.image_roll]
    apply bot_unique
    simpa only [Hom.image_le,Hom.preimage_bot,proj_ker] using nilp
  · rw [← Hom.image_roll, Hom.image_le, Hom.preimage_image, proj_ker, sup_comm]
    exact full

/-- Fill in a bar law from its meaningful interval. -/
theorem free_of_interval (b : 0 ≤ B) (h : ∀ t, 0 ≤ t → t ≤ B →
    (U.roll t).dim = (B - t) * m) : U.Free B m := by
  have e : U.roll B = ⊥ := dim_eq_zero.mp (by rw [h B b le_rfl]; ring)
  refine ⟨b, ?_⟩
  intro t
  rcases le_total t 0 with ht|ht
  · rw [max_eq_right ht, sub_zero, max_eq_left b, roll_nonpos _ ht]
    simpa using h 0 le_rfl b
  rw [max_eq_left ht]
  rcases le_total t B with g|g
  · rw [max_eq_left (sub_nonneg.mpr g)]; exact h t ht g
  rw [max_eq_right (sub_nonpos.mpr g), bot_unique ((roll_anti U g).trans (le_of_eq e))]
  simp

/-- The chord bound if killed at B. -/
theorem roll_chord (e : U.roll B = ⊥) (dim : U.dim = B * m)
    (t0 : 0 ≤ t) (tb : t ≤ B) :
    (U.roll t).dim ≤ (B - t) * m := by
  rcases (t0.trans tb).eq_or_lt with h|h
  · have : t = B := by cash
    rw [this,e]; simp
  have g := U.depth_ratio t0 tb
  rw [depth,depth,e,dim_bot] at g
  cash

/-- It suffices to bound suffix dimensions below. -/
theorem free_of_lower (b : 0 ≤ B) (dim : U.dim = B * m) (e : U.roll B = ⊥)
    (h : ∀ t, 0 ≤ t → t ≤ B → (B - t) * m ≤ (U.roll t).dim) :
    U.Free B m := free_of_interval b fun t ht tb => (roll_chord e dim ht tb).antisymm (h t ht tb)

/-- It even suffices at one interior time. -/
theorem free_of_one (dim : U.dim = B * m) (e : U.roll B = ⊥)
    (s0 : 0 < s) (sb : s < B)
    (h : (B-s)*m ≤ (U.roll s).dim) :
    U.Free B m := by
  have b := s0.trans sb
  have lo (t) (st : s ≤ t) : U.depth t ≤ t*m := by
    cash [U.depth_ratio s0.le st, t*(s*m)] unfold [depth]
  apply free_of_lower b.le dim e
  intro t ht tb
  rcases le_total s t with st|ts
  · cash [lo t st] unfold [depth]
  have g := U.depth_concave ht ts sb.le
  have dB : U.depth B = B*m := by simp [depth,dim,e]
  cash [lo s le_rfl,(B-t)*(s*m),(B-s)*(t*m)] unfold [depth]

/-- Criterion via finding one suffix containing the corresponding kernel piece. -/
theorem free_of_ker (dim : U.dim = B * m) (e : U.roll B = ⊥)
    (s0 : 0 < s) (sb : s < B)
    (h : U ⊓ X.rollKer s ≤ U.roll (B-s)) :
    U.Free B m := by
  have n : B-s < B := by cash
  have p : 0 < B-s := by cash
  apply free_of_one dim e s0 sb
  rw [dim_roll]
  cash [dim_mono h,roll_chord e dim p.le n.le]

end Obj.Sub

namespace Obj

variable {s t : G.R}

theorem depth_mono (X : C.Obj) (e : s ≤ t) : X.depth s ≤ X.depth t :=
  Sub.depth_mono_time ⊤ e

theorem depth_nonneg (X : C.Obj) (t : G.R) : 0 ≤ X.depth t := Sub.depth_nonneg ⊤ _

theorem depth_le (X : C.Obj) (t : G.R) : X.depth t ≤ X.dim := Sub.depth_le ⊤ _

theorem depth_zero (X : C.Obj) : X.depth 0 = 0 := Sub.depth_zero ⊤

theorem depth_concave (X : C.Obj) {a b x : G.R}
    (a0 : 0 ≤ a) (ax : a ≤ x) (xb : x ≤ b) :
    (b-x)*X.depth a + (x-a)*X.depth b ≤ (b-a)*X.depth x :=
  Sub.depth_concave ⊤ a0 ax xb

theorem depth_ratio (X : C.Obj) (s0 : 0 ≤ s) (st : s ≤ t) :
    s * X.depth t ≤ t * X.depth s := Sub.depth_ratio ⊤ s0 st

end Obj
end OAI.NumberTheory.RankCircuits.HX
