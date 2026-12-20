/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module
public import OAI.NumberTheory.RankCircuits.Square.WC.Red
public import OAI.NumberTheory.RankCircuits.Square.WC.Delta
public import OAI.NumberTheory.RankCircuits.HX.Compact

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square

open NSA Growth HX HX.Obj
open scoped HX.Sizes

set_option synthInstance.maxSize 4096

namespace Roof

variable {G : Scale}

/-- Speed at which we clip for degree. -/
structure Speed (t : Roof G) where
  rate : G.R
  nonneg : 0 ≤ rate
  le : rate ≤ G.res t.h.v

def fast (t : Roof G) : t.Speed := ⟨G.res t.h.v, by rtrop, le_rfl⟩

variable {t : Roof G}

attribute [trop_trigger Speed.rate] Speed.nonneg Speed.le
attribute [cash_rule rhs] Speed.nonneg

@[simp] theorem rate_fast : t.fast.rate = G.res t.h.v := rfl

attribute [trop_trigger Speed.rate] rate_fast

namespace Speed

instance : Law t.Speed (Space.witness (internalSpace Dyn.{0})) := Law.pull rate
instance : AllLegal t.Speed := ⟨fun k => legal_all k.rate⟩

@[legal] theorem legal_rate : Legal (@rate G t) := legal_fun (fun _ _ h => h)

@[legal] theorem legal_mk : Legal (@mk G t) := by
  legal_intro I r hr a ha b hb
  exact hr

end Speed
end Roof

namespace Curve.Bundle

variable {G : Scale} {κC : HX.Sig G} {C : HX G κC} {κH : HX.Sig G} {H : HX G κH} {t : Roof G} {W : Curve C H t}
  {X Y Z R : C.Obj} {X' Y' Z' R' : HPrime → H.Obj} {p : HPrime}
  {a : W.Bundle X X'} {b : W.Bundle Y Y'} {c : W.Bundle Z Z'} {e : W.Bundle R R'}
variable (a b)

/-- Penalised score. -/
def score (U V : X.Sub) (k : t.Speed) : G.R :=
  a.mark V - k.rate * U.delta V

@[legal] theorem legal_score : Legal (@score G _ C _ H t W) := by unfold score; legal

open Classical in
/-- Clipped score before normalisation. -/
def clip (U : X.Sub) (k : t.Speed) : G.R :=
  if h : ∃ V, ∀ V', a.score U V' k ≤ a.score U V k
  then a.score U h.choose k else 0

/-- Bundle degree. `a.d U` uses fastest clipping. -/
def d (U : X.Sub) (k : t.Speed := t.fast) : G.R :=
  a.clip U k - a.clip ⊥ k

/-- Bundle volume. -/
def vol (k : t.Speed := t.fast) : G.R := a.d ⊤ k

/-- Pole of a map: cost of its graph vs volume of source. -/
def pole (f : X ⟶ₕ Y) (k : t.Speed := t.fast) : G.R :=
  a.vol k - (a ×ᵥ b).d f.graph k

@[simp] theorem d_bot (k : t.Speed := t.fast) : a.d ⊥ k = 0 := sub_self _

@[simp] theorem d_top (k : t.Speed := t.fast) : a.d ⊤ k = a.vol k := rfl

/-- Optimizer for clipping. -/
def Best (U V : X.Sub) (k : t.Speed) : Prop :=
  ∀ V', a.score U V' k ≤ a.score U V k

theorem Best.clip {a : W.Bundle X X'} {k : t.Speed} {U V : X.Sub} (h : a.Best U V k) :
    a.clip U k = a.mark V - k.rate * U.delta V := by
  have e : ∃ V, ∀ V', a.score U V' k ≤ a.score U V k := ⟨V,h⟩
  rw [Bundle.clip, dite_eq_left e]
  exact le_antisymm (h _) (e.choose_spec V)

section
-- OAI.NumberTheory.EllipticRank rich API.
variable {I : NSA.Obj.{3}} {A : I → C.Obj} {B : I → HPrime → H.Obj}
  {x : ∀ i, W.Bundle (A i) (B i)} {U V : ∀ i, (A i).Sub}
  {k : I → t.Speed}

attribute [rich_side] Roof.Speed.nonneg
attribute [rich_unfold] Sub.delta

@[rich] theorem reward_score (h : Petit A) (b : Petit B) (l : Petit x)
    (u : Richly U) (v : Richly V) (s : Petit k) :
    Reward (fun i => (x i).score (U i) (V i) (k i)) := by
  have := W.fertile
  unfold score
  rich

end

variable [C.Compact]

theorem exists_best_family {I : NSA.Obj} [Testable I]
    {X : I → C.Obj} {X' : I → HPrime → H.Obj} (a : ∀ i, W.Bundle (X i) (X' i))
    (U : ∀ i, (X i).Sub) (k : I → t.Speed)
    (hx : Legal X := by legal) (hx' : Legal X' := by legal)
    (ha : Legal a := by legal) (hu : Legal U := by legal) (hk : Legal k := by legal) :
    ∃ V : ∀ i, (X i).Sub, Legal V ∧ ∀ i, (a i).Best (U i) (V i) (k i) :=
  (stocked_sub X).max (fun i V => (a i).score (U i) V (k i)) (by rich)

theorem best (U : X.Sub) (k : t.Speed) : ∃ V, a.Best U V k := by
  have := a.legal_hot
  obtain ⟨V,_,h⟩ := exists_best_family (fun _ : fixed Unit => a) (fun _ => U) (fun _ => k)
  exact ⟨_,h (std ())⟩

@[legal] theorem legal_clip : Legal (@clip G _ C _ H t W) := by
  legal_intro I X hx X' hx' a ha U hu k hk
  obtain ⟨V,hv,h⟩ := exists_best_family a U k
  rw [show (fun i => (a i).clip (U i) (k i)) =
    (fun i => (a i).score (U i) (V i) (k i)) from funext (fun i => (h i).clip)]
  legal

@[legal] theorem legal_d : Legal (@d G _ C _ H t W) := by unfold d; legal
@[legal] theorem legal_vol : Legal (@vol G _ C _ H t W) := by unfold vol; legal
@[legal] theorem legal_pole : Legal (@pole G _ C _ H t W) := by unfold pole; legal

theorem le_clip (U V : X.Sub) (k : t.Speed) :
    a.mark V - k.rate * U.delta V ≤ a.clip U k := by
  obtain ⟨U',h⟩ := a.best U k
  rw [h.clip]
  exact h V

section
variable {I : NSA.Obj.{3}} {A : I → C.Obj} {B : I → HPrime → H.Obj}
  {x : ∀ i, W.Bundle (A i) (B i)} {U : ∀ i, (A i).Sub} {k : I → t.Speed}

theorem minted_sub_petit (h : Petit A) :
    Minted (fun i => (A i).Sub) := by
  small_hoist A with P r f
  exact (minted_sub (fun p => A (r p)) (by rich)).pull f

@[rich] theorem reward_clip (h : Petit A) (b : Petit B) (l : Petit x)
    (u : Richly U) (s : Petit k) :
    Reward (fun i => (x i).clip (U i) (k i)) := by
  refine (minted_sub_petit h).stocked.reward
    (fun i V => (x i).score (U i) V (k i)) (fun i V => (x i).le_clip ..) ?_ (by rich)
  intro i
  obtain ⟨V,v⟩ := (x i).best (U i) (k i)
  exact ⟨_,v.clip.symm⟩

@[rich] theorem reward_d (h : Petit A) (b : Petit B) (l : Petit x)
    (u : Richly U) (s : Petit k) :
    Reward (fun i => (x i).d (U i) (k i)) := by unfold d; rich

end

theorem mark_le_clip (U : X.Sub) (k : t.Speed) : a.mark U ≤ a.clip U k := by
  simpa using a.le_clip U U k

theorem clip_lip (U V : X.Sub) (k : t.Speed) :
    |a.clip U k - a.clip V k| ≤ k.rate * U.delta V := by
  have aux (U V : X.Sub) : a.clip U k - a.clip V k ≤ k.rate * U.delta V := by
    obtain ⟨U',h⟩ := a.best U k
    have e := V.delta_triangle U U'
    rw [V.delta_comm U] at e
    cash [a.le_clip V U' k, h.clip]
  have := aux V U
  rw [V.delta_comm] at this
  cash [aux U V]

theorem d_lip (U V : X.Sub) (k : t.Speed := t.fast) :
    |a.d U k - a.d V k| ≤ k.rate * U.delta V := by
  simpa [d] using a.clip_lip U V k

theorem abs_d_le (U : X.Sub) (k : t.Speed := t.fast) :
    |a.d U k| ≤ k.rate * U.dim := by simpa using a.d_lip U ⊥ k

variable [W.Sound]

theorem clip_bot_nonneg (k : t.Speed) : 0 ≤ a.clip ⊥ k := by simpa using a.mark_le_clip ⊥ k

theorem clip_upper (U : X.Sub) (k : t.Speed) : t.r.Mod (max (a.clip U k) 0) := by
  obtain ⟨V,h⟩ := a.best U k
  rtrop [h.clip, a.mark_upper V]

theorem clip_bot_mod (k : t.Speed) : t.r.Mod (a.clip ⊥ k) := by
  rtrop [a.clip_bot_nonneg k, a.clip_upper ⊥ k]

theorem d_upper (U : X.Sub) (k : t.Speed := t.fast) : t.r.Mod (max (a.d U k) 0) := by
  unfold d
  rtrop [a.clip_bot_nonneg k, a.clip_upper U k]

theorem mod_d (U : X.Sub) (k : t.Speed := t.fast) : t.h.Mod (a.d U k) := by
  rtrop [a.abs_d_le U k, a.mod_dim]

theorem mod_vol (k : t.Speed := t.fast) : t.r.Mod (a.vol k) := by
  unfold vol d
  rtrop [a.clip_bot_mod k, a.clip_upper ⊤ k, a.mark_le_clip ⊤ k, a.mark_top]

theorem mod_clip (U : X.Sub) (k : t.Speed) : t.h.Mod (a.clip U k) := by
  have h := a.mod_d U k
  unfold d at h
  rtrop [a.clip_bot_mod k]

theorem mod_pole (f : X ⟶ₕ Y) (k : t.Speed := t.fast) : t.h.Mod (a.pole b f k) := by
  unfold pole
  rtrop [a.mod_vol k, (a ×ᵥ b).mod_d f.graph k]

omit [C.Compact] [W.Sound] in
/-- A common upper bound. -/
def cap : G.R := a.clip ⊥ ⟨0, le_rfl, by rtrop⟩

theorem mod_cap : t.r.Mod a.cap := a.clip_bot_mod _

omit [W.Sound] in
theorem mark_le_cap (U : X.Sub) : a.mark U ≤ a.cap := by
  unfold cap
  simpa using a.le_clip ⊥ U ⟨0, le_rfl, by rtrop⟩

omit [W.Sound] in
theorem clip_le_cap (U : X.Sub) (k : t.Speed) : a.clip U k ≤ a.cap := by
  obtain ⟨V,h⟩ := a.best U k
  cash [h.clip, a.mark_le_cap V]

theorem d_le_cap (U : X.Sub) (k : t.Speed := t.fast) : a.d U k ≤ a.cap :=
  (sub_le_self _ (a.clip_bot_nonneg k)).trans (a.clip_le_cap U k)

omit [W.Sound] in
@[legal] theorem legal_cap : Legal (@cap G _ C _ H t W) := by unfold cap; legal

namespace Best
variable {a} {U V : X.Sub} {k : t.Speed}

theorem affordable (h : a.Best U V k) : t.h.Mod (a.mark V) := by
  rtrop [a.mod_clip U k, h.clip, a.mark_upper V]

theorem close (h : a.Best U V t.fast) (hm : t.r.Mod (a.d U)) :
    t.r.Tiny (U.delta V) := by
  unfold d at hm
  rtrop [a.clip_bot_mod t.fast, h.clip, a.mark_upper V]

end Best
end Curve.Bundle
end OAI.NumberTheory.RankCircuits.Square

/-! Optional automation for degree size bounds. -/
namespace OAI.NumberTheory.RankCircuits.HX.Sizes
open Square.Curve.Bundle
attribute [scoped trop_trigger d] mod_d d_le_cap
attribute [scoped trop_trigger cap] mod_cap
attribute [scoped trop_trigger vol] mod_vol
attribute [scoped trop_trigger pole] mod_pole
end OAI.NumberTheory.RankCircuits.HX.Sizes
