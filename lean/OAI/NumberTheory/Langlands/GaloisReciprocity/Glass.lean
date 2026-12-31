module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Plate

/-!
# The glass of a window visor

From the visor screen to physical arithmetic. Size and its rank rule.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

variable {S : Static}

namespace Visor

variable {X : Screen S}

instance : SemilatticeInf (Visor X) where
  inf U V := {
    shade A := U.shade A ⊓ V.shade A
    push_shade f := by rw [X.push_inf, U.push_shade, V.push_shade]
  }
  inf_le_left _ _ _ := inf_le_left
  inf_le_right _ _ _ := inf_le_right
  le_inf _ _ _ h k A := le_inf (h A) (k A)

@[simp] theorem shade_inf (U V : Visor X) (A) :
    (U ⊓ V).shade A = U.shade A ⊓ V.shade A := rfl

end Visor

theorem Rack.rank_via (Y : Rack) {α : Type*} [Lattice α] [Ranked α] [OrderBot α]
    {A} {f : Y.Cut A → α} (inj : Function.Injective f) (hb : f ⊥ = ⊥)
    (hr : rk (⊥ : α) = 0) :
    Y.rank = 1 ↔ 0 < rk (f ⊤) := by
  rcases Y.rank_spec with h | h
  · rw [h, ← Y.trivial_cut h (⊥ : Y.Cut A), hb, hr]
    simp
  refine iff_of_true h (lt_of_not_ge fun e => ?_)
  have h0 : (⊥ : Y.Cut A) = ⊤ :=
    inj (hb.trans (eq_of_le_of_rk_ge bot_le (by rw [hr]; exact e)))
  rw [← Y.rk_top A, ← h0, CutOK.rk_bot] at h
  exact zero_ne_one h

theorem Rack.bound_via {X Y : Rack} {α : Type*} [Lattice α] [Ranked α] [OrderBot α]
    {A B} {f : Y.Cut A → α} (inj : Function.Injective f) (hb : f ⊥ = ⊥)
    {c : ℝ} (hr : ∀ x, rk (f x) = c * rk x)
    (g : X.Cut B → Y.Cut A)
    (h : ∃ d, 0 ≤ d ∧ RankBound (f ∘ g) d) :
    ∃ d, 0 ≤ d ∧ RankBound g d := by
  rcases Y.rank_spec with H | H
  · refine ⟨0, le_rfl, fun x y _ => ?_⟩
    rw [Y.trivial_cut H (g x), Y.trivial_cut H (g y), sub_self, zero_mul]
  have hc : 0 < c := by
    have r : rk (⊥ : α) = 0 := by rw [← hb, hr, CutOK.rk_bot, mul_zero]
    simpa only [hr, Y.rk_top, H, mul_one] using (Y.rank_via inj hb r).mp H
  obtain ⟨d, hd, hj⟩ := h
  refine ⟨_, div_nonneg hd hc.le, fun x y e => ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀' hc, mul_sub, ← hr, ← hr]
  exact hj e

namespace Seat.SetUp

open ArithmeticIntersections OrderDual

variable {R : Arith} {K : Sky} {k : Seat R K} {M : MountOp S R}
variable {w a b : ℝ} {p : Nat.Primes} (T : k.SetUp M w p a b)
variable {A B : Alphabet}

/-- Shaded area. -/
def frame (V : Visor T.win) (A) : k.Acut (M.r.tile A) w p a b :=
  T.winRaw (V.shade A)

/-- Physical cut seen through a visor. -/
def glass (V : Visor T.win) (x : V.screen.Cut A) : k.Acut (M.r.tile A) w p a b :=
  T.winRaw (V.raw x)

theorem frame_mono {V U : Visor T.win} (h : V ≤ U) (A) :
    T.frame V A ≤ T.frame U A := T.winRaw.monotone (h A)

theorem via_frame {V U : Visor T.win} (h : ∀ A, T.frame V A ≤ T.frame U A) :
    V ≤ U := fun A => T.winRaw.le_iff_le.mp (h A)

@[simp] theorem frame_inf (U V : Visor T.win) (A) :
    T.frame (U ⊓ V) A = T.frame U A ⊓ T.frame V A :=
  T.winRaw.map_inf ..

@[simp] theorem frame_aper (F : Profile K.G) (A) :
    T.frame (T.aperVisor F) A = k.aper (M.r.tile A) w p a b F :=
  T.show_aper ..

variable (V : Visor T.win)

def unGlass (x : k.Acut (M.r.tile A) w p a b) (h : x ≤ T.frame V A) :
    V.screen.Cut A :=
  V.castCut (T.winRaw.symm x) ((T.winRaw.symm_apply_le ..).mpr h)

@[simp] theorem glass_unGlass (x : k.Acut (M.r.tile A) w p a b) (h) :
    T.glass V (T.unGlass V x h) = x := T.winRaw.apply_symm_apply x

theorem glass_injective : Function.Injective (T.glass V (A := A)) :=
  T.winRaw.injective.comp V.raw_injective

theorem in_frame (x : V.screen.Cut A) : T.glass V x ≤ T.frame V A :=
  T.winRaw.monotone (V.le_shade x)

@[simp] theorem glass_le {x y : V.screen.Cut A} : T.glass V x ≤ T.glass V y ↔ x ≤ y :=
  T.winRaw.le_iff_le.trans V.raw_le

@[simp] theorem glass_top : T.glass V (⊤ : V.screen.Cut A) = T.frame V A := rfl

@[simp] theorem glass_bot : T.glass V (⊥ : V.screen.Cut A) = ⊥ := T.winRaw.map_bot

@[simp] theorem glass_inf (x y : V.screen.Cut A) :
    T.glass V (x ⊓ y) = T.glass V x ⊓ T.glass V y := T.winRaw.map_inf ..

@[simp] theorem glass_sup (x y : V.screen.Cut A) :
    T.glass V (x ⊔ y) = T.glass V x ⊔ T.glass V y := T.winRaw.map_sup ..

theorem glass_push (f : Port A B) (x : V.screen.Cut A) :
    T.glass V (V.screen.push f x) =
      toDual (M.r.weaveWin (k.t.T w) _ _ _ f (T.glass V x).ofDual) :=
  T.winRaw_push f (V.raw x)

@[simp] theorem glass_res {V U : Visor T.win} (h : V ≤ U) (x : U.screen.Cut A) :
    T.glass V ((Visor.res h).cut x) = T.frame V A ⊓ T.glass U x :=
  T.winRaw.map_inf ..

/-- Physical size. -/
def size := rk (T.frame V finiteKit.unit)

@[simp] theorem rk_frame (A) : rk (T.frame V A) = T.size V := by
  rw [size, frame, frame, T.rk_winRaw, T.rk_winRaw, V.rk_shade, V.rk_shade]

@[simp] theorem rk_glass (x : V.screen.Cut A) :
    rk (T.glass V x) = T.size V * rk x := by
  rw [glass, size, frame, T.rk_winRaw, T.rk_winRaw, V.rk_shade, V.rk_raw, mul_assoc _ V.area]

private theorem base (A) : rk (⊥ : k.Acut (M.r.tile A) w p a b) = 0 := by
  exact (rk_ap (⊤ : Sb (k.win (M.r.tile A) w p a b))).trans (sub_self _)

theorem size_nonneg : 0 ≤ T.size V :=
  (base _).ge.trans (rk_mono (bot_le (a := T.frame V finiteKit.unit)))

theorem size_pos : V.screen.rank = 1 ↔ 0 < T.size V :=
  V.screen.rank_via (T.glass_injective V) (T.glass_bot V) (base finiteKit.unit)

theorem res_diff {U V : Visor T.win} (h : U ≤ V) {x y : V.screen.Cut A} (e : x ≤ y) :
    T.size U * (rk ((Visor.res h).cut y) - rk ((Visor.res h).cut x)) ≤
      T.size V * (rk y - rk x) := by
  rw [mul_sub, mul_sub, ← T.rk_glass, ← T.rk_glass, ← T.rk_glass, ← T.rk_glass,
    T.glass_res, T.glass_res]
  let z := T.frame U A
  have m := rk_mono (sup_le_sup_left ((T.glass_le V).mpr e) z)
  linarith [rk_sup_add_rk_inf z (T.glass V x), rk_sup_add_rk_inf z (T.glass V y)]

def lensVisor (F G : Profile K.G) := T.aperVisor F ⊓ T.aperVisor G

@[simp] theorem frame_lens (F G : Profile K.G) (A) :
    T.frame (T.lensVisor F G) A = k.lens (M.r.tile A) w p a b F G := by
  rw [lensVisor, frame_inf, frame_aper, frame_aper]
  rfl

end Seat.SetUp
end OAI.NumberTheory.Langlands.GaloisReciprocity
