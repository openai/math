/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Move
public import OAI.NumberTheory.RankCircuits.Flags.Score

/-!
# Filtered maps and leakage
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

variable {W U : C.Obj}

/-- f sends cuts of X into corresponding cuts of Y. -/
def Via (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) : Prop :=
  ∀ t, f.image (X.cut t) ≤ Y.cut t

/-- Connect X → Y by growing Y. -/
def feed (X : V.Flag) (f : V ⟶ₕ W) (Y : W.Flag) :=
  X.zip Y (fun a b => f.image a ⊔ b)
    ⟨fun l r => sup_le_sup (f.image_mono l) r,by simp,by simp⟩

@[legal] theorem legal_feed : Legal (@feed G κ C) := by unfold feed; legal

variable {X Z : V.Flag} {f : V ⟶ₕ W} {Y T : W.Flag}

@[simp] theorem cut_feed (t) : (X.feed f Y).cut t = f.image (X.cut t) ⊔ Y.cut t := rfl

theorem feed_le : X.feed f Y ≤ T ↔ X.Via f T ∧ Y ≤ T :=
  ⟨fun h => ⟨fun t => le_sup_left.trans (h t),fun t => le_sup_right.trans (h t)⟩,
    fun h t => sup_le (h.1 t) (h.2 t)⟩

theorem via_iff : X.Via f Y ↔ ∀ t, X.cut t ≤ f.preimage (Y.cut t) :=
  forall_congr' fun _ => Hom.image_le

theorem Via.leak (h : X.Via f Y) : X.leak f Y = 0 := leak_eq_zero _ _ _ h

theorem Via.comp (h : X.Via f Y) {S : U.Flag} {g : W ⟶ₕ U}
    (k : Y.Via g S) : X.Via (g.comp f) S :=
  fun t => by rw [Hom.image_comp]; exact (g.image_mono (h t)).trans (k t)

theorem Via.combine (h : X.Via f Y) (k : Z.Via f T) (p m) :
    (X.combine Z p m).Via f (Y.combine T p m) := by
  rw [via_iff]; intro t
  rw [cut_combine_le]
  intro a b e
  rw [← Hom.image_le]
  exact (le_inf ((f.image_mono inf_le_left).trans (h a))
    ((f.image_mono inf_le_right).trans (k b))).trans (le_cut_combine e)

theorem Via.plus (h : X.Via f Y) (k : Z.Via f T) : (X+Z).Via f (Y+T) := h.combine k _ _

variable (X f Y)

theorem via_feed : X.Via f (X.feed f Y) := (feed_le.mp le_rfl).1
theorem le_feed : Y ≤ X.feed f Y := (feed_le.mp le_rfl).2

theorem leak_tr : X.leak f Y = (X.feed f Y).tr - Y.tr := by
  layer t; rw [cut_feed,Sub.leak_eq]; ring

theorem leak_d₁ : X.leak f Y = Y.d₁ (X.feed f Y) := by
  rw [leak_tr,d₁_of_le (le_feed _ _ _)]

theorem leak_add_add (Z T) :
    (X+Z).leak f (Y+T) ≤ X.leak f Y + Z.leak f T := by
  have h := tr_mono (feed_le.mpr
    ⟨(X.via_feed f Y).plus (Z.via_feed f T),add_mono (le_feed _ _ _) (le_feed _ _ _)⟩)
  rw [tr_add] at h; simp only [leak_tr,tr_add]; linarith

theorem feed_shift (a ma) :
    (X.shift a ma).feed f (Y.shift a ma) = (X.feed f Y).shift a ma := by ext1; simp

theorem feed_scale (a ma) :
    (X.scale a ma).feed f (Y.scale a ma) = (X.feed f Y).scale a ma := by
  rcases lt_or_ge 0 a with h|h
  · ext1; simp [cut_scale h]
  · simp only [scale_of_nonpos h]; ext1; simp; split <;> simp

@[simp] theorem leak_shift (a ma) :
    (X.shift a ma).leak f (Y.shift a ma) = X.leak f Y := by simp [leak_tr,feed_shift]

@[simp] theorem leak_scale (a ma) :
    (X.scale a ma).leak f (Y.scale a ma) = max (G.res a) 0 * X.leak f Y := by
  simp [leak_tr,feed_scale,mul_sub]

theorem leak_seg (Z T) {a} (l : 0 ≤ a) (r : a ≤ 1) :
    (X.seg Z a).leak f (Y.seg T a) ≤
      (1 - G.res a) * X.leak f Y + G.res a * Z.leak f T := by
  unfold seg; refine (leak_add_add ..).trans ?_
  rw [leak_scale,leak_scale,max_eq_left l,min_eq_left r,
    show max (G.res (1-a)) 0 = 1 - G.res a by rtrop,
    max_eq_left (show 0 ≤ G.res a by rtrop)]

theorem leak_clamp (a b ma mb) :
    (X.clamp a b ma mb).leak f (Y.clamp a b ma mb) ≤ X.leak f Y := by
  layer t; simp only [cut_clamp]; split_ifs <;> simp [Sub.leak_nonneg]

theorem leak_clip (b mb) :
    (X.clip b mb).leak f (Y.clip b mb) ≤ X.leak f Y := leak_clamp ..

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Iso
open NSA
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V W : C.Obj} (u : V ≃ₕ W) (X Y : V.Flag)

@[simp] theorem moment_move (a : V.Sub) :
    (u.move X).moment (u.image a) = X.moment a := by
  unfold Flag.moment; rw [lift_move ..]; simp only [← image_inf,dim_image]

@[simp] theorem pair_move : (u.move X).pair (u.move Y) = X.pair Y := by
  unfold Flag.pair; rw [lift_move ..]; simp

end OAI.NumberTheory.RankCircuits.HX.Obj.Iso
