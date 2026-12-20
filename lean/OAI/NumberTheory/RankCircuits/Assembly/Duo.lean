/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Flags.Via

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag

open NSA Growth
set_option synthInstance.maxSize 4096


variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {V W : C.Obj}

namespace Duo

variable {u u' : V.Sub} {v v' : W.Sub}

theorem mono (hu : u ≤ u') (hv : v ≤ v') : u.prod v ≤ u'.prod v' :=
  fun _ _ h => Sub.mem_prod.mpr ⟨hu (Sub.mem_prod.mp h).1, hv (Sub.mem_prod.mp h).2⟩

theorem top : (⊤ : V.Sub).prod (⊤ : W.Sub) = ⊤ := by ext; simp

theorem bot : (⊥ : V.Sub).prod (⊥ : W.Sub) = ⊥ := by
  refine le_bot_iff.mp ?_
  intro s x
  simp
  intro h k
  ext <;> simp [h,k]

theorem inl (u : V.Sub) (v : W.Sub) : (Hom.inl V W).preimage (u.prod v) = u := by
  ext; simp

theorem snd (u : V.Sub) (v : W.Sub) : (Hom.snd V W).image (u.prod v) = v := by
  ext x; simp [Hom.mem_image]
  constructor
  · rintro ⟨p,⟨_,b⟩,rfl⟩; exact b
  · intro b; exact ⟨El.pair 0 x,by simp [b]⟩


theorem left_zero (z : (V ×ₕ W).Sub) :
    ((Hom.inl V W).preimage z).prod (⊥ : W.Sub) = z ⊓ (Hom.snd V W).ker := by
  ext p
  simp
  intro h; simp [← h]

theorem dim (z : (V ×ₕ W).Sub) :
    ((Hom.inl V W).preimage z).dim + ((Hom.snd V W).image z).dim = z.dim := by
  have := (Hom.snd V W).dim_inf_ker_add_image z
  rwa [← left_zero,Sub.dim_prod,Sub.dim_bot,add_zero] at this

theorem inf (u u' : V.Sub) (v v' : W.Sub) :
    (u ⊓ u').prod (v ⊓ v') = u.prod v ⊓ u'.prod v' := by
  ext; simp; tauto

end Duo

variable (X X' : V.Flag) (Y Y' : W.Flag) (Z Z' : (V ×ₕ W).Flag)

/-- Binary direct sum. -/
def prod : (V ×ₕ W).Flag := X.zip Y Sub.prod ⟨fun h k => Duo.mono h k,Duo.bot,Duo.top⟩

def leftMap (V W : C.Obj) : CutMap (V ×ₕ W) V :=
  ⟨(Hom.inl V W).preimage, fun _ _ => Hom.preimage_mono _, by rw [← Duo.bot,Duo.inl],
    by rw [← Duo.top,Duo.inl], by legal⟩

def rightMap (V W : C.Obj) : CutMap (V ×ₕ W) W :=
  ⟨(Hom.snd V W).image, fun _ _ => Hom.image_mono _, by rw [← Duo.bot,Duo.snd],
    by rw [← Duo.top,Duo.snd], by legal⟩


/-- Grade by the left summand; first piece, the kernel part. -/
def left := (leftMap V W).map Z

/-- Grade by the left summand; second piece, the quotient part. -/
def right := (rightMap V W).map Z

@[legal] theorem legal_prod : Legal (@prod G _ C) := by unfold prod; legal
@[legal] theorem legal_leftMap : Legal (@leftMap G _ C) := by unfold leftMap; legal
@[legal] theorem legal_rightMap : Legal (@rightMap G _ C) := by unfold rightMap; legal
@[legal] theorem legal_left : Legal (@left G _ C) := by unfold left; legal
@[legal] theorem legal_right : Legal (@right G _ C) := by unfold right; legal

@[simp] theorem cut_prod (t) : (X.prod Y).cut t = (X.cut t).prod (Y.cut t) := rfl

@[simp] theorem cut_left (t) : Z.left.cut t = (Hom.inl V W).preimage (Z.cut t) := rfl

@[simp] theorem cut_right (t) : Z.right.cut t = (Hom.snd V W).image (Z.cut t) := rfl

@[simp] theorem left_prod : (X.prod Y).left = X := by ext1; exact Duo.inl ..

@[simp] theorem right_prod : (X.prod Y).right = Y := by ext1; exact Duo.snd ..

@[simp] theorem shift_prod (a ma) :
    (X.prod Y).shift a ma = (X.shift a ma).prod (Y.shift a ma) := by ext1; simp

theorem prod_const (a ma) :
    (V.const a ma).prod (W.const a ma) = (V ×ₕ W).const a ma := by
  ext1
  simp; split <;> simp [Duo.bot,Duo.top]

@[simp] theorem prod_zero : (0 : V.Flag).prod (0 : W.Flag) = 0 := prod_const ..


@[simp] theorem left_shift (a ma) :
    (Z.shift a ma).left = Z.left.shift a ma := (leftMap V W).map_shift ..

@[simp] theorem left_const (a ma) :
    ((V ×ₕ W).const a ma).left = V.const a ma := (leftMap V W).map_const ..

@[simp] theorem left_zero : (0 : (V ×ₕ W).Flag).left = 0 := (leftMap V W).map_zero

@[simp] theorem left_scale (a ma) :
    (Z.scale a ma).left = Z.left.scale a ma := (leftMap V W).map_scale ..


@[simp] theorem right_shift (a ma) :
    (Z.shift a ma).right = Z.right.shift a ma := (rightMap V W).map_shift ..

@[simp] theorem right_const (a ma) :
    ((V ×ₕ W).const a ma).right = W.const a ma := (rightMap V W).map_const ..

@[simp] theorem right_zero : (0 : (V ×ₕ W).Flag).right = 0 := (rightMap V W).map_zero

@[simp] theorem right_scale (a ma) :
    (Z.scale a ma).right = Z.right.scale a ma := (rightMap V W).map_scale ..

section
variable {X X' Y Y' Z Z'} {s : Grain G} {a b : ℝˢ}

theorem prod_mono (hx : X ≤ X') (hy : Y ≤ Y') : X.prod Y ≤ X'.prod Y' :=
  fun t => Duo.mono (hx t) (hy t)

theorem On.prod (hx : X.On s) (hy : Y.On s) : (X.prod Y).On s := hx.zip hy

theorem Within.prod (hx : X.Within a b) (hy : Y.Within a b) : (X.prod Y).Within a b := hx.zip hy

theorem box.prod (hx : X.box b) (hy : Y.box b) : (X.prod Y).box b := Within.prod hx hy

theorem left_mono (h : Z ≤ Z') : Z.left ≤ Z'.left := (leftMap V W).map_mono h

theorem On.left (h : Z.On s) : Z.left.On s := h.map (leftMap ..)

theorem Within.left (h : Z.Within a b) : Z.left.Within a b := h.map (leftMap ..)

theorem box.left (h : Z.box b) : Z.left.box b := Within.left h


theorem right_mono (h : Z ≤ Z') : Z.right ≤ Z'.right := (rightMap V W).map_mono h

theorem On.right (h : Z.On s) : Z.right.On s := h.map (rightMap ..)

theorem Within.right (h : Z.Within a b) : Z.right.Within a b := h.map (rightMap ..)

theorem box.right (h : Z.box b) : Z.right.box b := Within.right h

end


@[simp] theorem tr_prod : (X.prod Y).tr = X.tr + Y.tr := by
  layer t
  rw [← prod_zero,cut_prod,cut_prod,Sub.dim_prod,Sub.dim_prod]
  ring

theorem tr_left_right : Z.left.tr + Z.right.tr = Z.tr := by
  layer t
  rw [← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
  simp only [cut_left,cut_right]
  rw [sub_add_sub_comm,Duo.dim,Duo.dim]

@[simp] theorem over_prod : (X.prod Y).over (X'.prod Y') = X.over X' + Y.over Y' := by
  layer t
  exact Sub.leak_prod ..

@[simp] theorem d₁_prod : (X.prod Y).d₁ (X'.prod Y') = X.d₁ X' + Y.d₁ Y' := by
  simp [d₁]; ring


theorem over_left_right :
    Z.left.over Z'.left + Z.right.over Z'.right ≤ Z.over Z' := by
  rw [over_eq,over_eq,over_eq,sub_add_sub_comm,tr_left_right]
  apply sub_le_sub_right
  rw [← tr_left_right (Z ⊔ Z')]
  exact add_le_add
    (tr_mono (sup_le (left_mono le_sup_left) (left_mono le_sup_right)))
    (tr_mono (sup_le (right_mono le_sup_left) (right_mono le_sup_right)))

theorem d₁_left_right :
    Z.left.d₁ Z'.left + Z.right.d₁ Z'.right ≤ Z.d₁ Z' := by
  unfold d₁
  rw [add_add_add_comm]
  exact add_le_add (over_left_right ..) (over_left_right ..)

private theorem duo_iff {u : V.Sub} {v : W.Sub} {w : (V ×ₕ W).Sub} :
    u.prod v ≤ w ↔ u ≤ (Hom.inl V W).preimage w ∧ v ≤ (Hom.inr V W).preimage w := by
  constructor
  · intro h
    constructor <;> intro _ _ hx <;> apply Hom.mem_preimage.mpr <;> apply h <;> simp [hx]
  · rintro ⟨h,k⟩ s p hp
    obtain ⟨a,b⟩ := Sub.mem_prod.mp hp
    have e : Hom.inl V W p.fst + Hom.inr V W p.snd = p := by ext <;> simp
    rw [← e]
    exact w.add_mem (Hom.mem_preimage.mp (h a)) (Hom.mem_preimage.mp (k b))


theorem add_prod : X.prod Y + X'.prod Y' = (X + X').prod (Y + Y') := by
  ext1
  apply eq_of_forall_ge_iff
  intro
  simp only [cut_add_le,cut_prod,← Duo.inf,duo_iff,forall_and]

theorem inf_prod : X.prod Y ⊓ X'.prod Y' = (X ⊓ X').prod (Y ⊓ Y') := by
  ext1; simp [Duo.inf]

theorem sup_prod : X.prod Y ⊔ X'.prod Y' = (X ⊔ X').prod (Y ⊔ Y') := by
  ext1
  apply eq_of_forall_ge_iff
  intro
  simp only [cut_sup,cut_prod,sup_le_iff,duo_iff]
  tauto

theorem scale_prod (a ma) :
    (X.prod Y).scale a ma = (X.scale a ma).prod (Y.scale a ma) := by
  rcases le_or_gt a 0 with h | h
  · simp [scale_of_nonpos h]
  · ext1; simp only [cut_prod]; rw [cut_scale h,cut_scale h,cut_scale h]; rfl

theorem seg_prod (t) :
    (X.prod Y).seg (X'.prod Y') t = (X.seg X' t).prod (Y.seg Y' t) := by
  rw [seg,seg,seg,scale_prod,scale_prod,add_prod]


@[simp] theorem moment_prod (u v) :
    (X.prod Y).moment (u.prod v) = X.moment u + Y.moment v := by
  unfold moment; layer t
  rw [← prod_zero (V:=V) (W:=W)]
  simp only [cut_prod,← Duo.inf,Sub.dim_prod]
  ring

@[simp] theorem pair_prod :
    (X.prod Y).pair (X'.prod Y') = X.pair X' + Y.pair Y' := by
  unfold pair; layer t
  rw [← prod_zero (V:=V) (W:=W)]
  simp only [cut_prod,moment_prod]
  ring

private theorem nest {f : CutMap V W} {a b : V.Sub} (h : a ≤ b ∨ b ≤ a) :
    f a ⊓ f b = f (a ⊓ b) := by
  rcases h with h|h
  · rw [inf_of_le_left h,inf_of_le_left (f.mono h)]
  · rw [inf_of_le_right h,inf_of_le_right (f.mono h)]

private theorem color (a b : (V ×ₕ W).Sub) (h : a ≤ b ∨ b ≤ a) :
    ((leftMap V W) a ⊓ (leftMap V W) b).dim +
      ((rightMap V W) a ⊓ (rightMap V W) b).dim = (a ⊓ b).dim := by
  rw [nest h,nest h]; exact Duo.dim _

private theorem nest_zero (a : V.Sub) (t) :
    a ≤ (0:V.Flag).cut t ∨ (0:V.Flag).cut t ≤ a := by rw [cut_zero]; split <;> simp


private theorem moment_nest (a) (h : ∀ t, a ≤ Z.cut t ∨ Z.cut t ≤ a) :
    Z.left.moment (leftMap V W a) + Z.right.moment (rightMap V W a) = Z.moment a := by
  unfold moment; layer t
  rw [sub_add_sub_comm,← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
  exact congrArg₂ (·-·) (color _ _ (h t)) (color _ _ (nest_zero a t))

theorem pair_self_left_right :
    Z.left.pair Z.left + Z.right.pair Z.right = Z.pair Z := by
  unfold pair; layer t
  rw [sub_add_sub_comm,← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
  exact congrArg₂ (·-·) (moment_nest Z (Z.cut t) fun r => (le_total r t).imp
    (fun h => Z.antitone h) (fun h => Z.antitone h))
    (moment_nest Z (cut 0 t) fun _ => (nest_zero ..).symm)

theorem moment_left_right (a) :
    Z.moment a ≤ Z.left.moment (leftMap V W a) + Z.right.moment (rightMap V W a) := by
  unfold moment; layer t
  rw [sub_add_sub_comm,← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
  apply sub_le_sub _ (color _ _ (nest_zero a t)).le
  rw [← Duo.dim (a ⊓ _)]
  exact add_le_add (Sub.dim_mono ((leftMap V W).mono.map_inf_le ..))
    (Sub.dim_mono ((rightMap V W).mono.map_inf_le ..))


theorem pair_left_right :
    Z.pair Z' ≤ Z.left.pair Z'.left + Z.right.pair Z'.right := by
  unfold pair; layer t
  rw [sub_add_sub_comm,← left_zero (W:=W) (V:=V),← right_zero (W:=W) (V:=V)]
  exact sub_le_sub (moment_left_right Z' (Z.cut t))
    (moment_nest Z' (cut 0 t) fun _ => (nest_zero ..).symm).le
