/- New/changed for OAI.NumberTheory.EllipticRank. -/
module

public import OAI.NumberTheory.RankCircuits.Harp.Pattern

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Harp.Pattern

open EC Igneous Square NSA Growth IPred
open scoped Classical
variable {E : Env} {I J : Obj.{0}}

abbrev Tab (I : Obj.{0}) (m : ℕˢ) :=
  Arr I (HFin m)

variable {m : ℕˢ}

@[internal] def set (p : Tab I m) (i : I) (j : HFin m) : Tab I m :=
  opack fun k => if k = i then j else p k

theorem set_apply (p : Tab I m) (i : I) (j : HFin m) (k) :
    set p i j k = if k = i then j else p k := by
  split <;> rename_i a <;> standardize with a <;> simp [a]

@[internal] def cast (E : Env) (k : ℕˢ) : Line E :=
  ★(fun _ => (k : _))

theorem soft_cast (E : Env) {k : ℕˢ} (hk : heightS.Mod k) :
    Soft (cast E k) := by
  intro p
  have h : NF.weil (cast E k p) ≤ k := by
    standardize; rw [ht_natCast]; exact Real.log_le_self (by positivity)
  trop

@[internal] def tick (E : Env) (j : HFin m) :=
  cast E (hval j)

theorem soft_tick (E : Env) (M : heightS.Mod m) (j : HFin m) :
    Soft (tick E j) :=
  soft_cast _ (by
    have : (hval j : ℝˢ) < m := by standardize; exact_mod_cast j.isLt
    trop)

theorem tick_ne (E : Env) {i j : HFin m} (ne : i ≠ j) :
    Ringing (tick E i - tick E j) := by
  standardize with ne
  intro p
  apply sub_ne_zero.mpr
  dsimp only
  exact_mod_cast (Fin.val_ne_of_ne ne)

@[internal] def mix (x : Book E I) (s : IPred I) (p : Tab I m) : Book E I :=
  opack fun i => if i ∈ s then x i else tick E (p i)

theorem mix_apply (x : Book E I) (s : IPred I) (p : Tab I m) (i) :
    mix x s p i = if i ∈ s then x i else tick E (p i) := by
  split <;> rename_i h <;> standardize with h <;> simp [h]

theorem mix_full (x : Book E I) (p : Tab I m) :
    mix x fullP p = x := by standardize; simp

theorem cheap_mix {x : Book E I} (cheap : CheapBook x) (M : heightS.Mod m)
    (s : IPred I) (p : Tab I m) :
    CheapBook (mix x s p) := by
  intro i
  rw [mix_apply]
  split
  · exact cheap i
  exact soft_tick _ M _

@[internal] def light (x : Book E I) (s : IPred I) (p : Tab I m) (i : I) :
    Book E I :=
  opack fun j => if j = i then 1 else mix x s p j

theorem light_apply (x : Book E I) (s : IPred I) (p : Tab I m) (i j) :
    light x s p i j = if j = i then 1 else mix x s p j := by
  split <;> rename_i h <;> standardize with h <;> simp [h]

theorem cheap_light {x : Book E I} (cheap : CheapBook x) (M : heightS.Mod m)
    (s : IPred I) (p : Tab I m) (i : I) :
    CheapBook (light x s p i) := by
  intro j; rw [light_apply]; split
  · exact soft_one
  exact cheap_mix cheap M _ _ _

theorem small_arr (si : alto.Small I) (sj : alto.Small J) :
    heightS.Small (Arr I J) := by
  have fi := si.finite
  have fj := sj.finite
  have le : (hcard (Arr I J) : ℝˢ) ≤ hcard (IPred (I ×ᵢ J)) := by
    standardize with fi fj
    have g : Function.Injective (fun (x : I → J) (v : I × J) => v.2 = x v.1) := by
      intro x y h; funext i
      exact (congrFun h (i,x i)).mp rfl
    exact_mod_cast Nat.card_le_card_of_injective _ g
  constructor
  · standardize with fi fj; infer_instance
  · trop only [le,(ipred_small (I:=I ×ᵢ J) inferInstance).mod]

theorem small_tab (small : alto.Small I) (h : alto.Mod m) :
    heightS.Small (Tab I m) :=
  small_arr small (Scale.small_hFin h)

end OAI.NumberTheory.RankCircuits.Harp.Pattern
