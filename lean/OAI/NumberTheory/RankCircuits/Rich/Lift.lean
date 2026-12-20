module
public import OAI.NumberTheory.RankCircuits.Rich.Flag
public import OAI.NumberTheory.RankCircuits.Rich.Mask
public import OAI.NumberTheory.RankCircuits.Flags.Lift

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

variable {κ' : HX.Sig G} {D : HX G κ'} [D.Wealth] {w : I → D.Obj} {z : ∀ i, (w i).Flag}
    {f : ∀ i, (v i).Sub → (w i).Sub → G.R}

private theorem cross_repr (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r → ∀ u y,
      Richly u → Richly y → Legal (fun j => f (r j) (u j) (y j))) :
    ∃ b, ∃ m : G.Mod b, (fun i => (x i).cross (z i) (f i)) =
      fun i => G.res (-b) * f i ⊤ ⊤ - G.res b * f i ⊥ ⊥ +
        reval (G.line (-b) b m.neg m) (fun t => f i ((x i).cut t) ((z i).cut t)) := by
  obtain ⟨a,m,_,h⟩ := rich_boxes hx
  obtain ⟨b,n,_,k⟩ := rich_boxes hz
  refine ⟨max a b,m.max n,funext fun i =>
    Within.cross ((h i).mono (le_max_left ..)) ((k i).mono (le_max_right ..))
      (by trop) _ _ _ ?_⟩
  legal_intro P u hu y hy
  exact plot_iff_legal.mpr (hf _ (fun _ => i) (by rich) u y (by rich) (by rich))

@[rich] theorem reward_cross (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r → ∀ u y,
      Richly u → Richly y → Reward (fun j => f (r j) (u j) (y j)))
    (hi : TwoWay (fun i => f i ⊤ ⊤)) (lo : TwoWay (fun i => f i ⊥ ⊥)) :
    Reward (fun i => (x i).cross (z i) (f i)) := by
  obtain ⟨_,_,e⟩ := cross_repr (f := f) hx hz
    (fun _ _ h _ _ k l => (hf _ _ h _ _ k l).legal)
  rw [e]
  rich

@[rich] theorem penalty_cross (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r → ∀ u y,
      Richly u → Richly y → Penalty (fun j => f (r j) (u j) (y j)))
    (hi : TwoWay (fun i => f i ⊤ ⊤)) (lo : TwoWay (fun i => f i ⊥ ⊥)) :
    Penalty (fun i => (x i).cross (z i) (f i)) := by
  obtain ⟨_,_,e⟩ := cross_repr (f := f) hx hz
    (fun _ _ h _ _ k l => (hf _ _ h _ _ k l).legal)
  rw [e]
  rich

@[rich] theorem twoway_cross (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r → ∀ u y,
      Richly u → Richly y → TwoWay (fun j => f (r j) (u j) (y j))) :
    TwoWay (fun i => (x i).cross (z i) (f i)) := by
  have hv := petit_ambient hx
  have hw := petit_ambient hz
  have hi : TwoWay (fun i => f i ⊤ ⊤) := hf _ (fun i => i) (by rich) _ _ (by rich) (by rich)
  have lo : TwoWay (fun i => f i ⊥ ⊥) := hf _ (fun i => i) (by rich) _ _ (by rich) (by rich)
  constructor <;> rich

variable {g : ∀ i, (v i).Sub → G.R}

@[rich] theorem reward_lift (hx : Richly x)
    (hg : RewardOn g) (hi : TwoWay (fun i => g i ⊤)) (lo : TwoWay (fun i => g i ⊥)) :
    Reward (fun i => (x i).lift (g i)) := by unfold lift; rich

@[rich] theorem penalty_lift (hx : Richly x)
    (hg : PenaltyOn g) (hi : TwoWay (fun i => g i ⊤)) (lo : TwoWay (fun i => g i ⊥)) :
    Penalty (fun i => (x i).lift (g i)) := by unfold lift; rich

@[rich] theorem twoway_lift (hx : Richly x)
    (hg : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r →
      ∀ u, Richly u → TwoWay (fun j => g (r j) (u j))) :
    TwoWay (fun i => (x i).lift (g i)) := by unfold lift; rich

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
