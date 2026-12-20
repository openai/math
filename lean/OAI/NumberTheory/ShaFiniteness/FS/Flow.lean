module

public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.IsoLat
public import OAI.NumberTheory.ShaFiniteness.Bundle.Tower.Profile

/-!
# Power rates on towers

A `Flow` is a one-parameter group of tower automorphisms, preserving
some lattice for nonnegative times. On an invariant subobject,
the lattice index of this action is independent of lattice;
it is linear in time. Its slope is the response.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.ShaFiniteness.Tower

open Stage Filter OAI.NumberTheory.HeckeWeil.AR

variable {H : Stage} {M : H.Motion} {T : Tower M}

structure Flow (T : Tower M) where
  act : ℝ → T ⟶ₜ T
  zero : act 0 = 1
  add (x y) : act (x+y) = act x * act y
  pos : ∃ L, ∀ x, 0 ≤ x → (act x).Sends L L

namespace Flow

variable (F : T.Flow)

def iso (x : ℝ) : T ≅ₜ T where
  hom := F.act x
  inv := F.act (-x)
  left y := by rw [← Hom.mul_apply, ← F.add, neg_add_cancel, F.zero, Hom.one_apply]
  right y := by rw [← Hom.mul_apply, ← F.add, add_neg_cancel, F.zero, Hom.one_apply]

def shift (x : ℝ) : T.Lat → T.Lat := (F.iso x).lat

theorem sends_shift (x L) : (F.act x).Sends L (F.shift x L) := (F.iso x).sends L

theorem shift_le {x L K} : F.shift x L ≤ K ↔ (F.act x).Sends L K :=
  (F.iso x).lat_le

@[simp] theorem act_mem_shift (x L y) : F.act x y ∈ F.shift x L ↔ y ∈ L :=
  (F.iso x).apply_mem_lat ..


theorem act_surjective (x) : Function.Surjective (F.act x) := (F.iso x).bijective.2

theorem mem_shift (x L y) : y ∈ F.shift x L ↔ F.act (-x) y ∈ L := Iff.rfl

@[simp] theorem shift_zero (L) : F.shift 0 L = L := by ext; simp [mem_shift,F.zero]

theorem shift_add (x y L) : F.shift (x+y) L = F.shift x (F.shift y L) := by
  ext; rw [mem_shift, mem_shift, mem_shift, add_comm x, neg_add, F.add, Hom.mul_apply]

theorem shift_down (x) (L : T.Lat) (s) :
    F.shift x (L.down s) = (F.shift x L).down s :=
  (F.iso x).lat_down ..

def Stable (U : T.Sub) : Prop := ∀ x, (F.act x).Carries U U

/-- Unit-time response. For invariant subobjects the choice of lattice
is immaterial. -/
def response (U : T.Sub) := U.idx 0 (F.shift 1 0)

variable {U : T.Sub} (h : F.Stable U)
include h

theorem idx_shift_self (x L K) :
    U.idx (F.shift x L) (F.shift x K) = U.idx L K := by
  have hs : (F.iso x).sub U = U := (F.iso x).sub_eq (h x) (h (-x))
  simpa only [hs,shift] using (F.iso x).idx_sub U L K

theorem idx_lattice (x L K) :
    U.idx L (F.shift x L) = U.idx K (F.shift x K) := by
  rw [← U.idx_add L K, ← U.idx_add K (F.shift x K) (F.shift x L),
    F.idx_shift_self h, U.idx_comm K L]
  ring


theorem idx_shift (x L) :
    U.idx L (F.shift x L) = F.response U * x := by
  let f : ℝ →+ ℝ := {
    toFun := fun x => U.idx 0 (F.shift x 0)
    map_zero' := by simp
    map_add' := fun x y => by
      rw [← U.idx_add 0 (F.shift x 0), F.shift_add, F.idx_shift_self h]
  }
  have mono : Monotone f := by
    obtain ⟨K,hK⟩ := F.pos
    intro x y hxy
    rw [← sub_nonneg, ← map_sub]
    change 0 ≤ U.idx 0 _
    rw [F.idx_lattice h _ 0 K]
    exact U.idx_nonneg (F.shift_le.mpr (hK _ (sub_nonneg.mpr hxy)))
  rw [F.idx_lattice h _ L 0]
  exact linear_of_monotone f mono x

theorem idx_shift_one (L) : U.idx L (F.shift 1 L) = F.response U :=
  (F.idx_shift h ..).trans (mul_one _)

/-- Response measured in windows as kernel length. -/
theorem response_kernel {L K : T.Lat}
    (hL : (F.act 1).Sends L L) (hK : (F.act 1).Sends K K) (hle : K ≤ F.shift 1 L) :
    len (U.cut L K ⊓ ((F.act 1).win hL hK).ker) = M.unit * F.response U := by
  -- image cut identifies with U.cut (shift L) K
  let N := F.shift 1 L
  have hnl : N ≤ L := F.shift_le.mpr hL
  let p := (F.act 1).win hL hK
  let t := Lat.trim hnl (le_refl K)
  have e : p.map (U.cut L K) = t.map (U.cut N K) := by
    ext z
    simp only [p, t, Obj.Hom.mem_map, Sub.mem_cut]
    constructor
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      refine ⟨_, ⟨⟨F.act 1 x,F.sends_shift 1 L x.property⟩, h 1 hx,rfl⟩, ?_⟩
      rw [Lat.trim_cls, Hom.win_cls]
    · rintro ⟨_,⟨⟨x,hx⟩,hx',rfl⟩,rfl⟩
      obtain ⟨y,rfl⟩ := F.act_surjective 1 x
      have hy : y ∈ U := by
        have : F.act (-1) (F.act 1 y) ∈ U := h _ hx'
        rwa [← Hom.mul_apply, ← F.add, neg_add_cancel, F.zero, Hom.one_apply] at this
      refine ⟨_, ⟨⟨y,(F.act_mem_shift 1 L y).mp hx⟩,hy,rfl⟩, ?_⟩
      rw [Hom.win_cls, Lat.trim_cls]
  rw [← F.idx_shift_one h L]
  have ev : U.idx L N = U.idx L K - U.idx N K := by rw [← U.idx_add L N K, add_sub_cancel_right]
  rw [ev, U.idx_of_le (hle.trans hnl), U.idx_of_le hle, ← sub_div,
    mul_div_cancel₀ _ M.pos.ne', ← p.rank (U.cut L K), e,
    Obj.Hom.len_map_of_injective (Lat.trim_inj _ _ inf_le_right), add_sub_cancel_left]


omit h in
private theorem kernel_sum [H.Strict]
    {X Y Z : H.Obj} (A : X.Cut) (B : Y.Cut) (C : Z.Cut)
    (a : X ⟶ₒ X) (b : Y ⟶ₒ Y) (c : Z ⟶ₒ Z)
    (f : X ⟶ₒ Y) (g : X ⟶ₒ Z) (hf : f.map A ≤ B) (hg : g.map A ≤ C)
    (hf' : ∀ x, f (a x) = b (f x)) (hg' : ∀ x, g (a x) = c (g x))
    (hi : ∀ x, f x = 0 → g x = 0 → x = 0)
    (hl : len A = len B + len C) :
    len (A ⊓ a.ker) = len (B ⊓ b.ker) + len (C ⊓ c.ker) := by
  have hi' : Function.Injective (f.prod g) := by
    rw [← Obj.Hom.ker_eq_bot, ← le_bot_iff]
    intro x hx
    have e := Obj.Hom.mem_ker.mp hx
    exact Obj.Cut.mem_bot.mpr (hi x (congrArg Prod.fst e) (congrArg Prod.snd e))
  have hm : (f.prod g).map A = B.prod C :=
    eq_of_len_eq
      (Obj.Hom.map_le.mpr fun _ hx => ⟨Obj.Hom.map_le.mp hf hx, Obj.Hom.map_le.mp hg hx⟩)
      (by rw [Obj.Hom.len_map_of_injective hi', hl, Obj.Cut.len_prod])

  have he : (f.prod g).comap (b.ker.prod c.ker) = a.ker := by
    ext x
    simp only [Obj.Hom.mem_comap, Obj.Hom.prod_apply, Obj.Hom.mem_ker]
    rw [Obj.Cut.mem_prod]
    change f x ∈ _ ∧ g x ∈ _ ↔ _
    rw [Obj.Hom.mem_ker, Obj.Hom.mem_ker, ← hf', ← hg']
    exact ⟨fun hx => hi _ hx.1 hx.2, fun hx => by simp [hx]⟩
  rw [← he, ← Obj.Hom.len_map_of_injective hi', Obj.Hom.map_inf_comap, hm, ← Obj.Cut.len_prod]
  congr 1; ext; simp only [Obj.Cut.mem_prod, Obj.Cut.mem_inf]
  exact and_and_and_comm

variable {T₁ T₂ : Tower M}

omit h in
private theorem map_cut {f : T ⟶ₜ T₁} {L K L' K'} {V}
    (hf : f.Carries U V) (hl : f.Sends L L') (hk : f.Sends K K') :
    (f.win hl hk).map (U.cut L K) ≤ V.cut L' K' := by
  rw [Obj.Hom.map_le]
  intro z hz
  obtain ⟨x,hx,rfl⟩ := Sub.mem_cut.mp hz
  rw [Hom.win_cls]
  exact Sub.mem_cut.mpr ⟨_,hf hx,rfl⟩

omit h in
private theorem win_comm {a : T ⟶ₜ T} {b : T₁ ⟶ₜ T₁} {f : T ⟶ₜ T₁} {L K L' K'}
    (hc : f.comp a = b.comp f) (hl : f.Sends L L') (hk : f.Sends K K')
    (hal : a.Sends L L) (hak : a.Sends K K) (hbl : b.Sends L' L') (hbk : b.Sends K' K')

    (z) : f.win hl hk (a.win hal hak z) = b.win hbl hbk (f.win hl hk z) := by
  obtain ⟨x,rfl⟩ := L.cls_surj K z
  simp only [Hom.win_cls]
  exact congrArg _ (Subtype.ext (DFunLike.congr_fun hc x.val))

theorem response_pair [H.Strict]
    {F₁ : T₁.Flow} {F₂ : T₂.Flow} {V₁ V₂}
    (h₁ : F₁.Stable V₁) (h₂ : F₂.Stable V₂) {L L₁ L₂}
    (hL : (F.act 1).Sends L L)
    (hL₁ : (F₁.act 1).Sends L₁ L₁) (hL₂ : (F₂.act 1).Sends L₂ L₂)
    {f₁ : T ⟶ₜ T₁} {f₂ : T ⟶ₜ T₂}
    (hs₁ : f₁.Sends L L₁) (hs₂ : f₂.Sends L L₂)
    (hv₁ : f₁.Carries U V₁) (hv₂ : f₂.Carries U V₂)
    (hc₁ : f₁.comp (F.act 1) = (F₁.act 1).comp f₁)
    (hc₂ : f₂.comp (F.act 1) = (F₂.act 1).comp f₂)
    (hi : ∀ d, 0 ≤ d → ∀ x ∈ L,
      f₁ x ∈ L₁.down d → f₂ x ∈ L₂.down d → x ∈ L.down d)
    (hr : U.rank = V₁.rank + V₂.rank) :
    F.response U = F₁.response V₁ + F₂.response V₂ := by
  obtain ⟨d,hd,hle,hle₁,hle₂⟩ :=
    ((eventually_ge_atTop 0).and ((L.ev_down_le (F.shift 1 L)).and
      ((L₁.ev_down_le (F₁.shift 1 L₁)).and (L₂.ev_down_le (F₂.shift 1 L₂))))).exists
  apply mul_left_cancel₀ M.pos.ne'
  rw [mul_add, ← F.response_kernel h hL (hL.down d) hle,
    ← F₁.response_kernel h₁ hL₁ (hL₁.down d) hle₁,
    ← F₂.response_kernel h₂ hL₂ (hL₂.down d) hle₂]
  refine kernel_sum _ _ _ _ _ _ _ _
    (map_cut hv₁ hs₁ (hs₁.down d)) (map_cut hv₂ hs₂ (hs₂.down d))
    (win_comm hc₁ hs₁ (hs₁.down d) hL (hL.down d) hL₁ (hL₁.down d))
    (win_comm hc₂ hs₂ (hs₂.down d) hL (hL.down d) hL₂ (hL₂.down d)) ?_ ?_
  · intro z
    obtain ⟨x,rfl⟩ := L.cls_surj (L.down d) z
    simp only [Hom.win_cls, Lat.cls_eq_zero]
    exact hi d hd x x.property
  · rw [U.len_cut_down _ hd, V₁.len_cut_down _ hd, V₂.len_cut_down _ hd, hr, add_mul, mul_add]

end Flow
end OAI.NumberTheory.ShaFiniteness.Tower
