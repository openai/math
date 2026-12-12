module

public import OAI.Yamabe.FillingGroup.Presentation
public import Mathlib.GroupTheory.GroupAction.Quotient

namespace OAI

@[expose] public section

/-!
# Generation of the filled group

We use a right action on an arbitrary set to follow a short chain of
forced coset equalities. The four cyclic translates collapse when the
corner slope is imposed. This bypasses the longer open-exterior subgroup
enumeration and is for the specified closed fillings.
-/

namespace Yamabe.FillingGroup

variable {G S : Type*} [Group G] [MulAction G S]

def step (u : S) (r : G) : S := r⁻¹ • u

local infixl:70 " ◃ " => step

theorem step_one (u : S) : u ◃ (1 : G) = u := by simp [step]

theorem step_mul (u : S) (r t : G) :
    u ◃ (r * t) = u ◃ r ◃ t := by simp [step, mul_smul]

theorem step_rev {u q : S} {r : G} (h : u ◃ r = q) :
    q ◃ r⁻¹ = u := by rw [← h, ← step_mul, mul_inv_cancel, step_one]

theorem step_back (u : S) (r : G) : u ◃ r ◃ r⁻¹ = u :=
  step_rev rfl

theorem step_forth (u : S) (r : G) : u ◃ r⁻¹ ◃ r = u := by
  rw [← step_mul, inv_mul_cancel, step_one]

theorem step_cancel {u q : S} {r : G} (h : u ◃ r = q ◃ r) : u = q := by
  simpa only [step_back] using congrArg (fun s => s ◃ r⁻¹) h

theorem step_pow {u : S} {r : G} (h : u ◃ r = u) (m : ℕ) : u ◃ r ^ m = u := by
  induction m with
  | zero => rw [pow_zero, step_one]
  | succ m ih => rw [pow_succ, step_mul, ih, h]

variable {n : ℕ} (P : Presentation G n)

theorem transport_relator (r : Relator) (t u : G) :
    t * word P.gen r n * u = t * u := by rw [P.kills, mul_one]

local notation "a" => P.gen Generator.a
local notation "b" => P.gen Generator.b
local notation "c" => P.gen Generator.c
local notation "d" => P.gen Generator.d
local notation "e" => P.gen Generator.e
local notation "f" => P.gen Generator.f
local notation "g" => P.gen Generator.g
local notation "h" => P.gen Generator.h
local notation "i" => P.gen Generator.i
local notation "j" => P.gen Generator.j
local notation "k" => P.gen Generator.k
local notation "l" => P.gen Generator.l
local notation "x" => P.gen Generator.x
local notation "y" => P.gen Generator.y
local notation "w" => P.gen Generator.w
local notation "z" => P.gen Generator.z
local notation "v" => P.gen Generator.v

theorem fixed (o : S) (hs : ∀ t, short t → o ◃ P.gen t = o) :
    o ◃ x = o ∧ o ◃ w = o ∧ o ◃ z = o ∧ o ◃ v = o := by
  have za : z = v⁻¹ := by simpa [word] using (transport_relator P .VZ 1 z).symm
  have xx : x * x = w := by
    simpa [word, mul_assoc] using transport_relator P .xWx (w * x⁻¹) x
  have wv : w * v = y * z := by
    simpa [word, mul_assoc, za] using (transport_relator P .yVVW 1 (w * v)).symm
  have vv : v * v = w⁻¹ * y := by
    simpa [word, mul_assoc] using (transport_relator P .yVVW w⁻¹ (w * v * v)).symm
  have zk : z * k = f * z := by
    simpa [word, mul_assoc] using (transport_relator P .fzKZ 1 (z * k)).symm
  have vf : v * f = k * v := by
    simpa [word, mul_assoc, za] using transport_relator P .fzKZ v (z * k * v)
  have vi : v * i = j⁻¹ * v := by
    simpa [word, mul_assoc] using transport_relator P .iVjv v (v⁻¹ * j⁻¹ * v)
  have vc : v * c = h⁻¹ * v := by
    simpa [word, mul_assoc, za] using transport_relator P .hZcz h⁻¹ v
  have vl : v * l = i * v := by
    simpa [word, mul_assoc] using (transport_relator P .ivLV 1 (v * l)).symm
  have xd : x * d = a * x := by
    simpa [word, mul_assoc] using (transport_relator P .axDX 1 (x * d)).symm
  have wj : w * j = e⁻¹ * w := by
    simpa [word, mul_assoc] using transport_relator P .ewjW e⁻¹ w
  have wi : w * i = c * w * j := by
    simpa [word, mul_assoc] using transport_relator P .iJWCw w (w⁻¹ * c * w * j)
  have zg : z * g = a⁻¹ * z * k⁻¹ := by
    simpa [word, mul_assoc] using transport_relator P .gkZaz z (z⁻¹ * a⁻¹ * z * k⁻¹)
  have vk : v⁻¹ * k = l * g⁻¹ * v⁻¹ := by
    simpa [word, mul_assoc] using transport_relator P .gLVkv (l * g⁻¹) v⁻¹
  have ll : l = j⁻¹ * k⁻¹ := by
    simpa [word, mul_assoc] using transport_relator P .jlk j⁻¹ k⁻¹
  have xy : x * y = z * l⁻¹ * w := by
    simpa [word, mul_assoc] using transport_relator P .xyWlZ 1 (z * l⁻¹ * w)
  have cc : c = i⁻¹ * y⁻¹ * x⁻¹ * f⁻¹ * x := by
    simpa [word, mul_assoc] using transport_relator P .arc 1 (i⁻¹ * y⁻¹ * x⁻¹ * f⁻¹ * x)
  have ff : f = y * k * y⁻¹ := by
    simpa [word, mul_assoc] using transport_relator P .fyKY 1 (y * k * y⁻¹)
  have cf : c * f = f * c := by
    simpa [word, mul_assoc] using transport_relator P .cfCF 1 (f * c)
  have bb : b = l⁻¹ * f := by
    simpa [word, mul_assoc] using (transport_relator P .fBL l⁻¹ (l * b)).symm
  have aa : a = c⁻¹ * b⁻¹ := by
    simpa [word, mul_assoc] using transport_relator P .abc 1 (c⁻¹ * b⁻¹)
  have xa : x * a = e⁻¹ * x := by
    simpa [word, mul_assoc] using transport_relator P .exaX e⁻¹ x
  -- Loops at the starting point and at its translates by v, w and z.
  have ha := hs .a rfl
  have hc := hs .c rfl
  have he := hs .e rfl
  have hf := hs .f rfl
  have hh := hs .h rfl
  have hj := hs .j rfl
  have hk := hs .k rfl
  have hl := hs .l rfl
  have hy := hs .y rfl
  have e_xx : o ◃ x ◃ x = o ◃ w := by rw [← step_mul, xx]
  have e_wv : o ◃ w ◃ v = o ◃ z := by rw [← step_mul, wv, step_mul, hy]
  have e_vf : o ◃ v ◃ f = o ◃ v := by rw [← step_mul, vf, step_mul, hk]
  have e_vi : o ◃ v ◃ i = o ◃ v := by rw [← step_mul, vi, step_mul, step_rev hj]
  have e_vc : o ◃ v ◃ c = o ◃ v := by rw [← step_mul, vc, step_mul, step_rev hh]
  have e_xd : o ◃ x ◃ d = o ◃ x := by rw [← step_mul, xd, step_mul, ha]
  have e_wj : o ◃ w ◃ j = o ◃ w := by rw [← step_mul, wj, step_mul, step_rev he]
  have e_wi : o ◃ w ◃ i = o ◃ w := by
    rw [← step_mul, wi, step_mul, step_mul, hc, e_wj]
  have e_zl : o ◃ z ◃ l = o ◃ z := by
    simpa only [step_mul, e_wi, e_wv] using congrArg (step (o ◃ w)) vl
  have e_zk : o ◃ z ◃ k = o ◃ z := by rw [← step_mul, zk, step_mul, hf]
  have e_zg : o ◃ z ◃ g = o ◃ z := by
    rw [← step_mul, zg, step_mul, step_mul, step_rev ha, step_rev e_zk]
  have e_wk : o ◃ w ◃ k = o ◃ w := by
    simpa only [step_mul, e_zl, step_rev e_zg, step_rev e_wv] using
      congrArg (step (o ◃ z)) vk
  have e_wl : o ◃ w ◃ l = o ◃ w := by
    rw [ll, step_mul, step_rev e_wj, step_rev e_wk]
  -- The arc relator allows us to identify the translates by v and x.
  have e_vxy : o ◃ v ◃ x ◃ y = o ◃ w := by
    simpa only [step_mul, za, step_back, step_rev hl] using
      congrArg (step (o ◃ v)) xy
  have e_wc : o ◃ w ◃ c = o ◃ v ◃ x := by
    simp only [cc, step_mul, step_rev e_wi, step_rev e_vxy, step_back, step_rev e_vf]
  have e_vxf : o ◃ v ◃ x ◃ f = o ◃ v ◃ x := by
    rw [ff, step_mul, step_mul, e_vxy, e_wk, step_rev e_vxy]
  have e_wf : o ◃ w ◃ f = o ◃ w := by
    apply step_cancel (r := c)
    rw [← step_mul, ← cf, step_mul, e_wc, e_vxf]
  have e_wb : o ◃ w ◃ b = o ◃ w := by rw [bb, step_mul, step_rev e_wl, e_wf]
  have e_vxa : o ◃ v ◃ x ◃ a = o ◃ w := by
    rw [aa, step_mul, step_rev e_wc, step_rev e_wb]
  have e_vE : o ◃ v ◃ e⁻¹ = o ◃ x := by
    apply step_cancel (r := x)
    rw [← step_mul, ← xa, step_mul, e_vxa, e_xx]
  have e_xe : o ◃ x ◃ e = o ◃ v := by rw [← e_vE, step_forth]
  have same : o ◃ v = o ◃ x := by
    simpa only [word, step_mul, step_one, e_xd, e_xe, e_vf] using
      congrArg (step (o ◃ x)) (P.kills .pantsDEF)
  -- Only the cyclic translates are needed from here.
  have e_vX : o ◃ v ◃ x⁻¹ = o := by rw [same, step_back]
  have e_vy : o ◃ v ◃ y = o ◃ v := by
    apply step_cancel (r := i)
    rw [e_vi]
    simpa only [word, step_mul, step_one, e_vc, e_vX, hf, ← same] using
      congrArg (step (o ◃ v)) (P.kills .arc)
  have e_wy : o ◃ w ◃ y = o ◃ w := by simpa only [same, e_xx] using e_vxy
  have e_zw : o ◃ z ◃ w = o ◃ x := by
    have hxy : o ◃ x ◃ y = o ◃ x := by rw [← same, e_vy]
    simpa only [step_mul, hxy, step_rev e_zl] using (congrArg (step o) xy).symm
  have e_zX : o ◃ z = o ◃ x⁻¹ := by
    apply step_cancel (r := w)
    rw [e_zw, ← xx, step_mul, step_forth]
  have e_vw : o ◃ v ◃ w = o ◃ z := by
    apply step_cancel (r := v)
    rw [← step_mul, wv, step_mul, e_vy, za, step_back, step_forth]
  have e_ww : o ◃ w ◃ w = o := by
    have heq := congrArg (fun u => u ◃ x) e_vw
    simpa only [same, ← xx, step_mul, e_zX, step_forth] using heq
  have e_vv : o ◃ v ◃ v = o ◃ w := by
    rw [← step_mul, vv, step_mul, step_rev e_ww, e_wy]
  have e_zy : o ◃ z ◃ y = o ◃ z := by
    have ey : y = w * (v * v) := by rw [vv, mul_inv_cancel_left]
    rw [ey, step_mul, e_zw, ← same, step_mul, e_vv, e_wv]
  have third : o ◃ (y * v) ^ 3 = o ◃ z := by
    simp only [pow_succ, pow_zero, step_mul, step_one, hy, e_vy, e_vv, e_wy, e_wv]
  have fourth : o ◃ (y * v) ^ 4 = o := by
    rw [pow_succ, step_mul, third, step_mul, e_zy, za, step_forth]
  -- The corner relation makes the third translate equal to the starting point.
  have pth : o ◃ (y * v) ^ (8 * n + 3) = o ◃ z := by
    rw [pow_add, step_mul, show 8 * n = 4 * (2 * n) by omega, pow_mul, step_pow fourth, third]
  have e_z : o ◃ z = o := by
    have heq : (y * v) ^ (8 * n + 3) * c ^ (11 * n + 4) = 1 := by
      simpa only [word, za, inv_inv] using P.kills .corner
    apply step_cancel (r := c ^ (11 * n + 4))
    rw [step_pow hc, ← pth, ← step_mul, heq, step_one]
  have e_v : o ◃ v = o := by simpa only [za, inv_inv] using step_rev e_z
  have e_x : o ◃ x = o := same.symm.trans e_v
  have e_w : o ◃ w = o := by rw [← e_xx, e_x, e_x]
  exact ⟨e_x, e_w, e_z, e_v⟩

/-- The extra corner relation makes the subgroup from the four-cosets argument
equal to the whole group. The calculation uses only the stated relators. -/
theorem top_of_short (K : Subgroup G) (hs : ∀ t, short t → P.gen t ∈ K) : K = ⊤ := by
  let o : G ⧸ K := QuotientGroup.mk 1
  have iff_mem (u : G) : o ◃ u = o ↔ u ∈ K := by
    simp only [o, step, MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, QuotientGroup.eq,
      inv_inv]
  obtain ⟨hx, hw, hz, hv⟩ := fixed P o (fun t ht => (iff_mem _).mpr (hs t ht))
  apply top_unique
  rw [← P.generates, Subgroup.closure_le]
  rintro _ ⟨t, rfl⟩
  cases t <;> first
    | exact hs _ rfl
    | exact (iff_mem _).mp hx
    | exact (iff_mem _).mp hw
    | exact (iff_mem _).mp hz
    | exact (iff_mem _).mp hv

end Yamabe.FillingGroup

end

end OAI
