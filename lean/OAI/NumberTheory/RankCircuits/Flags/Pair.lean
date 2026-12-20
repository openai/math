/- Changed for OAI.NumberTheory.EllipticRank: wire signature. -/
module
public import OAI.NumberTheory.RankCircuits.Flags.Supermodular

/-!
# Raw pairing
-/

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj
open NSA Growth Tally
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {V : C.Obj}

namespace Flag

/-- Trace restricted to a subspace. -/
def moment (X : V.Flag) (a : V.Sub) := X.lift fun b => (a ⊓ b).dim

/-- Joint product moment. -/
def pair (X Y : V.Flag) := X.lift Y.moment

@[legal] theorem legal_moment : Legal (@moment G κ C) := by unfold moment; legal
@[legal] theorem legal_pair : Legal (@pair G κ C) := by unfold pair; legal

variable (X Y Z T : V.Flag)

@[simp] theorem moment_bot : X.moment ⊥ = 0 := by unfold moment; layer t; simp

@[simp] theorem moment_top : X.moment ⊤ = X.tr := by simp [moment,tr]

theorem pair_comm : X.pair Y = Y.pair X := by
  have e := lift_comm X Y (fun a b => (a ⊓ b).dim)
  refine e.trans ?_
  rw [pair]
  congr 1; funext b; simp only [moment,inf_comm _ b]

theorem moment_sort (a b) :
    X.moment a + Y.moment b ≤
      (X ⊓ Y).moment (a ⊓ b) + (X ⊔ Y).moment (a ⊔ b) := by
  unfold moment; layer t
  have k := dim_sort a (X.cut t) b (Y.cut t)
  rw [cut_inf,cut_sup,cut_zero]
  split
  · simp only [inf_top_eq]; linarith [Sub.dim_inf_add_sup a b]
  · simpa using k

theorem supermodular_moment : Supermodular X.moment :=
  fun a b => by simpa using moment_sort X X a b

theorem pair_superadd : X.pair Z + Y.pair Z ≤ (X + Y).pair Z :=
  Z.supermodular_moment.lift_add X Y

theorem pair_sort :
    X.pair Y + Z.pair T ≤ (X ⊓ Z).pair (Y ⊓ T) + (X ⊔ Z).pair (Y ⊔ T) := by
  unfold pair; layer t
  have k := moment_sort Y T (X.cut t) (Z.cut t)
  rw [cut_inf,cut_sup,cut_zero]
  split
  · simp only [moment_top]; linarith [tr_sort Y T]
  · simpa using k

@[simp] theorem pair_zero : X.pair 0 = 0 := by rw [pair_comm,pair,lift_zero]
@[simp] theorem zero_pair : (0 : V.Flag).pair X = 0 := lift_zero _

@[simp] theorem const_pair (a ma) : (V.const a ma).pair X = G.res a * X.tr := by
  rw [pair,lift_const ..]; simp
@[simp] theorem pair_const (a ma) : X.pair (V.const a ma) = G.res a * X.tr :=
  (pair_comm ..).trans (const_pair ..)

@[simp] theorem scale_pair (a ma) :
    (X.scale a ma).pair Y = max (G.res a) 0 * X.pair Y :=
  X.lift_scale _ a ma
@[simp] theorem shift_pair (a ma) : (X.shift a ma).pair Y = X.pair Y + G.res a * Y.tr := by
  rw [pair,X.lift_shift _ a ma,pair]; simp

theorem moment_mono_slope {X Y : V.Flag} (k : X ≤ Y) {u v : V.Sub} (e : u ≤ v) :
    X.moment v - X.moment u ≤ Y.moment v - Y.moment u := by
  have h := moment_sort X Y v u
  rw [inf_of_le_left k,sup_of_le_right k,inf_of_le_right e,sup_of_le_left e] at h
  linarith

@[simp] theorem moment_const (a ma) (u : V.Sub) :
    (V.const a ma).moment u = G.res a * u.dim := by
  rw [moment,lift_const ..]; simp

variable {Z} {b : ℝˢ}

theorem box.moment_slope (hz : Z.box b) {u v : V.Sub} (e : u ≤ v)
    (mb : G.Mod b := by score_mod) :
    |Z.moment v - Z.moment u| ≤ G.res b * (v.dim - u.dim) := by
  obtain ⟨l,r⟩ := (within_iff _ _ _ mb.neg mb).mp hz
  have k := moment_mono_slope l e
  have j := moment_mono_slope r e
  simp only [moment_const,Scale.res_neg] at k j
  rw [abs_le]; constructor <;> linarith

theorem box.pair_sub_le (hz : Z.box b) (mb : G.Mod b := by score_mod) :
    X.pair Z - Y.pair Z ≤ G.res b * X.d₁ Y :=
  lift_sub_le X Y Z.moment _ (fun _ _ e => hz.moment_slope e mb)

theorem box.pair_lip (hz : Z.box b) (mb : G.Mod b := by score_mod) :
    |X.pair Z - Y.pair Z| ≤ G.res b * X.d₁ Y :=
  abs_sub_le_iff.mpr ⟨hz.pair_sub_le X Y mb, X.d₁_comm Y ▸ hz.pair_sub_le Y X mb⟩

end Flag

namespace Frame.Code

variable {F : V.Frame} {X Y : V.Flag} (x : F.Code X) (y : F.Code Y)

theorem moment {a p} [DecidablePred p] (m : F.Marks a p) :
    X.moment a = Scale.sum (fun i => if p i then x.res i * F.mass i else 0) := by
  have lp : Legal p := m.legal
  refine (x.lift_eq (fun b => (a ⊓ b).dim) (fun i => if p i then F.mass i else 0) ?_).trans ?_
  · intro b q _ n
    have lq : Legal q := n.legal
    rw [inf_bot_eq,Sub.dim_bot,sub_zero,(m.inf n).dim]
    focus_sum
    intro i; by_cases h : q i <;> simp [h]
  · focus_sum; intro; split <;> simp

theorem pair : X.pair Y = Scale.sum (fun i => x.res i * y.res i * F.mass i) := by
  simp only [mul_assoc]
  refine x.lift_eq Y.moment (fun i => y.res i * F.mass i) ?_
  intro a p _ m
  rw [Flag.moment_bot,sub_zero,y.moment m]

theorem over : X.over Y = Scale.sum (fun i => max (x.res i - y.res i) 0 * F.mass i) := by
  rw [Flag.over_eq,(x.sup y).tr,y.tr]
  focus_sum
  intro i
  rw [res_sup,← sub_mul,← max_sub_sub_right,sub_self]

theorem d₁ : X.d₁ Y = Scale.sum (fun i => |x.res i - y.res i| * F.mass i) := by
  rw [Flag.d₁,x.over y,y.over x]
  focus_sum
  intro i; rw [← add_mul]; congr 1; trop

end Frame.Code
end OAI.NumberTheory.RankCircuits.HX.Obj
