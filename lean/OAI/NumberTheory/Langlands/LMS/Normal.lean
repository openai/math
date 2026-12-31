module

public import OAI.NumberTheory.Langlands.LMS.Family
public import OAI.NumberTheory.Langlands.LMS.GradingRules

/-!
# Normal form for compatible families

Close a basic-operations family (`Family`) under all grading to obtain a full family.
One projection followed by one restriction suffices.
-/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LMS.Family

variable {C : Ac} [Tensor C] [Rows C] {ι : Type*} {S : ι → LMS C}
  (F : Family S) {A B D : Row C}

/-- A projection of an F-point. -/
def HasProj (x : ∀ i, S i A) : Prop :=
  ∃ B, ∃ h : A.Same B, ∃ z, F.has z ∧ x = fun i => (S i).proj h (z i)

/-- A restriction of an F-point. -/
def HasRest (y : ∀ i, S i B) : Prop :=
  ∃ A : Row C, ∃ h : A.Same B, ∃ z, F.has z ∧ y = fun i => (S i).rest h (z i)

variable {F} {x : ∀ i, S i A} {y : ∀ i, S i B}

namespace HasProj

theorem of (hx : F.has x) : F.HasProj x :=
  ⟨A, .rfl, _, F.sum hx hx .rfl, by simp⟩

theorem act (hx : F.HasProj x) (e : A.Iso B) :
    F.HasProj (fun i => (S i).act e (x i)) := by
  obtain ⟨D, h, z, hz, rfl⟩ := hx
  exact ⟨D, h.via e (.refl D), _, F.act hz (e.sum (.refl D) h),
    funext fun _ => (proj_act_sum ..).symm⟩

theorem shift (hx : F.HasProj x) (t : ℝ) : F.HasProj (fun i => BT.shift (x i) t) := by
  obtain ⟨D, h, z, hz, rfl⟩ := hx
  exact ⟨D, h, _, F.shift hz t, funext fun _ => (proj_shift ..).symm⟩

theorem proj (h : A.Same B) {z} (hz : F.HasProj z) :
    F.HasProj (fun i => (S i).proj h (z i)) := by
  obtain ⟨D, l, w, hw, rfl⟩ := hz
  have k := h.right.trans l
  exact ⟨_, h.sumRight k, _, F.act hw (.sumAssoc h k),
    funext fun i => (S i).proj_proj h k _⟩

theorem prepend (hy : F.HasProj y) (hx : F.has x) (h : A.Same B) :
    F.HasProj (fun i => (S i).sum h (x i) (y i)) := by
  obtain ⟨D, k, z, hz, rfl⟩ := hy
  exact ⟨_, h.sumLeft k, _,
    F.act (F.sum hx hz (h.sumRight k)) (Row.Iso.sumAssoc h k).symm,
    funext fun i => ((S i).proj_prepend h k ..).symm⟩

theorem append (hx : F.HasProj x) (hy : F.has y) (h : A.Same B) :
    F.HasProj (fun i => (S i).sum h (x i) (y i)) := by
  simpa only [act_sumComm] using (hx.prepend hy h.symm).act (.sumComm h.symm)

theorem sum (hx : F.HasProj x) (hy : F.HasProj y) (h : A.Same B) :
    F.HasProj (fun i => (S i).sum h (x i) (y i)) := by
  obtain ⟨D, k, z, hz, rfl⟩ := hy
  have hh := (hx.append hz (h.sumRight k)).act (Row.Iso.sumAssoc h k).symm
  simpa only [proj_prepend] using hh.proj (h.sumLeft k)

theorem mul_right (hx : F.HasProj x) (hy : F.has y) :
    F.HasProj (fun i => (S i).mul (x i) (y i)) := by
  obtain ⟨D, h, z, hz, rfl⟩ := hx
  exact ⟨_, h.mul (.refl B), _, F.act (F.mul hz hy) (.sumMul h B),
    funext fun i => ((S i).proj_act_sumMul h ..).symm⟩

theorem mul (hx : F.HasProj x) (hy : F.HasProj y) :
    F.HasProj (fun i => (S i).mul (x i) (y i)) := by
  obtain ⟨D, k, z, hz, rfl⟩ := hy
  have hh := (hx.mul_right hz).act (.mulSum A k)
  simpa only [proj_act_mulSum] using hh.proj ((Row.Same.refl A).mul k)

theorem sup (hx : F.HasProj x) {x'} (hx' : F.HasProj x') : F.HasProj (x ⊔ x') := by
  have h := (((hx.sum hx' .rfl).act (.shear .rfl (aid _))).act (.sumComm .rfl)).proj .rfl
  simp only [proj_swap_shear_sum] at h
  exact h

end HasProj

namespace HasRest

theorem of (hx : F.has x) : F.HasRest x :=
  ⟨A, .rfl, _, F.sum hx hx .rfl, by simp⟩

theorem act (hx : F.HasRest x) (e : A.Iso B) :
    F.HasRest (fun i => (S i).act e (x i)) := by
  obtain ⟨D, h, z, hz, rfl⟩ := hx
  exact ⟨D, h.via (.refl D) e, _, F.act hz ((Row.Iso.refl D).sum e h),
    funext fun _ => (rest_act_sum ..).symm⟩

theorem shift (hx : F.HasRest x) (t : ℝ) : F.HasRest (fun i => BT.shift (x i) t) := by
  obtain ⟨D, h, z, hz, rfl⟩ := hx
  exact ⟨D, h, _, F.shift hz t, funext fun _ => (rest_shift ..).symm⟩

theorem rest (h : A.Same B) {z} (hz : F.HasRest z) :
    F.HasRest (fun i => (S i).rest h (z i)) := by
  obtain ⟨D, l, w, hw, rfl⟩ := hz
  have k := l.trans h.left.symm
  exact ⟨_, k.sumLeft h, _, F.act hw (Row.Iso.sumAssoc k h).symm,
    funext fun i => (S i).rest_rest k h _⟩

theorem append (hx : F.HasRest x) (hy : F.has y) (h : A.Same B) :
    F.HasRest (fun i => (S i).sum h (x i) (y i)) := by
  obtain ⟨D, k, z, hz, rfl⟩ := hx
  exact ⟨_, k.sumRight h, _, F.act (F.sum hz hy (k.sumLeft h)) (.sumAssoc k h),
    funext fun i => ((S i).rest_append k h ..).symm⟩

theorem prepend (hy : F.HasRest y) (hx : F.has x) (h : A.Same B) :
    F.HasRest (fun i => (S i).sum h (x i) (y i)) := by
  simpa only [act_sumComm] using (hy.append hx h.symm).act (.sumComm h.symm)

theorem sum (hx : F.HasRest x) (hy : F.HasRest y) (h : A.Same B) :
    F.HasRest (fun i => (S i).sum h (x i) (y i)) := by
  obtain ⟨D, k, z, hz, rfl⟩ := hx
  have hh := (hy.prepend hz (k.sumLeft h)).act (.sumAssoc k h)
  simpa only [rest_append] using hh.rest (k.sumRight h)

theorem mul_right (hx : F.HasRest x) (hy : F.has y) :
    F.HasRest (fun i => (S i).mul (x i) (y i)) := by
  obtain ⟨D, h, z, hz, rfl⟩ := hx
  exact ⟨_, h.mul (.refl B), _, F.act (F.mul hz hy) (.sumMul h B),
    funext fun i => ((S i).rest_act_sumMul h ..).symm⟩

theorem mul (hx : F.HasRest x) (hy : F.HasRest y) :
    F.HasRest (fun i => (S i).mul (x i) (y i)) := by
  obtain ⟨D, k, z, hz, rfl⟩ := hy
  have hh := (hx.mul_right hz).act (.mulSum A k)
  simpa only [rest_act_mulSum] using hh.rest ((Row.Same.refl A).mul k)

theorem inf (hx : F.HasRest x) {x'} (hx' : F.HasRest x') : F.HasRest (x ⊓ x') := by
  have h := (((hx.sum hx' .rfl).act (.shear .rfl (aid _))).act (.sumComm .rfl)).rest .rfl
  simp only [rest_swap_shear_sum] at h
  exact h

end HasRest

variable (F)

/-- Closure under projections. -/
def project : Family S where
  has := F.HasProj
  zero A := .of (F.zero A)
  act h := h.act
  shift h := h.shift
  sum h k := h.sum k
  mul h k := h.mul k

/-- Closure under restrictions. -/
def restrict : Family S where
  has := F.HasRest
  zero A := .of (F.zero A)
  act h := h.act
  shift h := h.shift
  sum h k := h.sum k
  mul h k := h.mul k

theorem le_project : F ≤ F.project := fun _ _ => HasProj.of
theorem le_restrict : F ≤ F.restrict := fun _ _ => HasRest.of

/-- Closure under grading. -/
def hull : Family S := F.project.restrict

theorem hull_normal_iff :
    F.hull.has x ↔ ∃ B D, ∃ h : Row.Same B A, ∃ k : h.sum.Same D, ∃ z,
      F.has z ∧ x = fun i => (S i).rest h ((S i).proj k (z i)) := by
  constructor
  · rintro ⟨B, h, _, ⟨D, k, z, hz, rfl⟩, rfl⟩
    exact ⟨_, _, h, k, z, hz, rfl⟩
  · rintro ⟨B, D, h, k, z, hz, rfl⟩
    exact ⟨_, h, _, ⟨_, k, z, hz, rfl⟩, rfl⟩

theorem hull_eq : F.hull = F.restrict.project := by
  ext A x
  constructor
  · rintro ⟨B, h, _, ⟨D, l, z, hz, rfl⟩, rfl⟩
    have k := h.right.trans l
    exact ⟨D, k, _, ⟨B, h.sumRight k, _, F.act hz (.sumAssoc h k), rfl⟩,
      funext fun i => (S i).rest_proj h k _⟩
  · rintro ⟨D, k, _, ⟨B, l, z, hz, rfl⟩, rfl⟩
    have h := l.trans k.left.symm
    exact ⟨B, h, _, ⟨D, h.sumLeft k, _, F.act hz (Row.Iso.sumAssoc h k).symm, rfl⟩,
      funext fun i => (S i).proj_rest h k _⟩

theorem le_hull : F ≤ F.hull :=
  fun _ _ hx => F.project.le_restrict (F.le_project hx)

theorem hull_full : F.hull.Full := by
  constructor
  · rw [hull_eq]; exact fun hx hy => HasProj.sup hx hy
  · exact fun hx hy => HasRest.inf hx hy
  · rw [hull_eq]; exact fun h _ hx => HasProj.proj h hx
  · exact fun h _ hx => HasRest.rest h hx

theorem hull_le {G} (hG : G.Full) (hle : F ≤ G) : F.hull ≤ G := by
  rintro _ _ ⟨_, h, _, ⟨_, k, _, hz, rfl⟩, rfl⟩
  exact hG.rest h (hG.proj k (hle hz))

end OAI.NumberTheory.Langlands.LMS.Family

namespace OAI.NumberTheory.Langlands.LMS

variable {C : Ac} [Tensor C] [Rows C] {S : LMS C}

/-- Closure of an algebraic subsystem. -/
def Subsys.ofClosure (P : ∀ {A}, S A → Prop)
    (hzero : ∀ A, P (0 : S A))
    (hact : ∀ {A B} {x : S A}, P x → ∀ e : A.Iso B, P (S.act e x))
    (hshift : ∀ {A} {x : S A}, P x → ∀ t, P (BT.shift x t))
    (hsum : ∀ {A B} {x : S A} {y : S B}, P x → P y → ∀ h : A.Same B, P (S.sum h x y))
    (hmul : ∀ {A B} {x : S A} {y : S B}, P x → P y → P (S.mul x y))
    (hsup : ∀ {A} {x y : S A}, P x → P y → P (x ⊔ y))
    (hinf : ∀ {A} {x y : S A}, P x → P y → P (x ⊓ y))
    (hp : ∀ {A B} (h : Row.Same A B) {x}, P x → P (S.proj h x))
    (hr : ∀ {A B} (h : Row.Same A B) {x}, P x → P (S.rest h x)) :
    Subsys S where
  has x := x ∈ closure {x | P x}
  zero A := subset_closure (hzero A)
  act hx e := map_mem_closure (S.continuous_act e) hx fun _ ha => hact ha _
  shift hx t := map_mem_closure (f := fun x => BT.shift x t)
    (BTMetric.isometry_shift t).continuous hx fun _ ha => hshift ha _
  sum hx hy h := map_mem_closure₂ (S.continuous_sum h) hx hy fun _ ha _ hb => hsum ha hb _
  mul hx hy := map_mem_closure₂ (S.continuous_mul ..) hx hy fun _ ha _ hb => hmul ha hb
  sup hx hy := map_mem_closure₂ BTMetric.lipschitz_sup.continuous hx hy fun _ ha _ hb => hsup ha hb
  inf hx hy := map_mem_closure₂ BTMetric.lipschitz_inf.continuous hx hy fun _ ha _ hb => hinf ha hb
  proj h _ hx := map_mem_closure (S.continuous_proj h) hx fun _ => hp h
  rest h _ hx := map_mem_closure (S.continuous_rest h) hx fun _ => hr h
  closed _ := isClosed_closure

/-- To show a closed condition it suffices on single gradings of generators,
provided the generators admit basic operations. -/
theorem Generates.of_grading {P : ∀ {A}, S A → Prop} (gen : S.Generates P)
    (hzero : ∀ A, P (0 : S A))
    (hact : ∀ {A B} {x : S A}, P x → ∀ e : A.Iso B, P (S.act e x))
    (hshift : ∀ {A} {x : S A}, P x → ∀ t, P (BT.shift x t))
    (hsum : ∀ {A B} {x : S A} {y : S B}, P x → P y → ∀ h : A.Same B, P (S.sum h x y))
    (hmul : ∀ {A B} {x : S A} {y : S B}, P x → P y → P (S.mul x y))
    (Q : ∀ {A}, S A → Prop)
    (hc : ∀ A, IsClosed {x : S A | Q x})
    (hQ : ∀ {A B D} (h : Row.Same B A) (k : h.sum.Same D) {z},
      P z → Q (S.rest h (S.proj k z))) {A} (x : S A) : Q x := by
  let F : Family (fun _ : Unit => S) :=
    ⟨fun x => P (x ()), hzero, fun hx => hact hx, fun hx => hshift hx,
      fun hx hy => hsum hx hy, fun hx hy => hmul hx hy⟩
  have f := F.hull_full
  let T := Subsys.ofClosure (S := S) (fun x => F.hull.has (fun _ => x))
    F.hull.zero (fun hx => F.hull.act hx) (fun hx => F.hull.shift hx)
    (fun hx hy => F.hull.sum hx hy) (fun hx hy => F.hull.mul hx hy)
    (fun hx hy => f.sup hx hy) (fun hx hy => f.inf hx hy)
    (fun h _ hx => f.proj h hx) (fun h _ hx => f.rest h hx)
  refine closure_minimal ?_ (hc A) (gen T (fun _ _ hx => by
    apply subset_closure
    exact F.le_hull hx) x)
  intro y hy
  obtain ⟨_, _, h, k, _, hz, he⟩ := F.hull_normal_iff.mp hy
  exact (congrFun he ()).symm ▸ hQ h k hz

end OAI.NumberTheory.Langlands.LMS
