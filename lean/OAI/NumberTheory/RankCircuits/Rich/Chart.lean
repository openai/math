module
public import OAI.NumberTheory.RankCircuits.Rich.Pair
public import OAI.NumberTheory.RankCircuits.Flags.ShowPair

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA
universe u v w

open Growth
variable {H G : Scale} {I : Obj} {f : I → H.R} {g : I → G.R}

theorem Penalty.coarsen (hf : Penalty f) (le : G ≤ H)
    (h : ∀ i, (f i).val =ₐ[G.v] (g i).val) : Penalty g :=
  Reward.coarsen hf le (fun i => by rtrop only [le,h i])

theorem TwoWay.coarsen (hf : TwoWay f) (le : G ≤ H)
    (h : ∀ i, (f i).val =ₐ[G.v] (g i).val) : TwoWay g :=
  ⟨hf.1.coarsen le h,hf.2.coarsen le h⟩

theorem Petit.represent (hg : Petit g) :
    ∃ x : I → ℝˢ, Petit x ∧ (∀ i, G.Mod (x i)) ∧ ∀ i, G.res (x i) = g i := by
  obtain ⟨_,r,_,l,rfl⟩ := hg.factor
  obtain ⟨x,h⟩ := l.approxRes
  exact ⟨_, show Petit (fun i => x (r i)) from (by rich),
    fun i => by rtrop only [h (r i)], fun i => by rtrop only [h (r i)]⟩

end OAI.NumberTheory.RankCircuits.NSA

namespace OAI.NumberTheory.RankCircuits.HX.Chart

open NSA Growth Obj
set_option synthInstance.maxSize 4096

variable {G g : Scale} {κ : HX.Sig G} {C : HX G κ} {I : NSA.Obj.{3}}
    {v : I → C.Chart g} {p q : ∀ i, (v i).Point}

def Lively {v : I → C.Chart g} (p : ∀ i, (v i).Point) :=
  Petit v ∧
  (C.Wealth → ∃ x : ∀ i, (v i).carrier.Flag, Richly x ∧
    ∀ i, ∃ m, p i = (v i).showFlag (x i) m) ∧
  (¬ C.Wealth → Petit p)

theorem Lively.split (t : IPred I)
    (l : Lively (fun i : ISub t => p (ival i)))
    (r : Lively (fun i : ISub (otherSide t) => p (ival i))) : Lively p := by
  refine ⟨.split t l.1 r.1, fun w => ?_,fun w => .split t (l.2.2 w) (r.2.2 w)⟩
  obtain ⟨x,a,b⟩ := l.2.1 w
  obtain ⟨y,c,d⟩ := r.2.1 w
  obtain ⟨_,rfl,rfl⟩ := reunite (fun i => (v i).carrier.Flag) t x y
  exact ⟨_,.split t a c,ival_cover t b d⟩

def rspace (C : HX G κ) (g : Scale) : RSpace.{1} where
  carrier := Σ v : C.Chart g, v.Point
  live z := Lively (fun i => (z i).2)
  pull f h hf :=
    ⟨h.1.pull f hf,
      fun w => let ⟨_,a,b⟩ := h.2.1 w; ⟨_,a.pull f hf,fun _ => b _⟩,
      fun w => (h.2.2 w).pull f hf⟩
  split t z := Lively.split (p := fun i => (z i).2) t

instance {v : C.Chart g} : RLaw v.Point (rspace C g) := ⟨fun x => ⟨_,x⟩⟩

theorem rich_showFlag [w : C.Wealth] {x : ∀ i, (v i).carrier.Flag}
    {m : ∀ i, (x i).Fits g} (hv : Petit v) (hx : Richly x) :
    Richly (fun i => (v i).showFlag (x i) (m i)) :=
  ⟨by rich, hv, fun _ => ⟨x,hx,fun _ => ⟨_,rfl⟩⟩, fun h => (h w).elim⟩

theorem rich_reps [w : C.Wealth] (hp : Richly p) :
    ∃ x : ∀ i, (v i).carrier.Flag, Richly x ∧ ∃ m : ∀ i, (x i).Fits g,
      p = fun i => (v i).showFlag (x i) (m i) := by
  obtain ⟨x,hx,e⟩ := hp.live.2.1 w
  choose m e using e
  exact ⟨x,hx,m,funext e⟩

theorem petit_ambient (hp : Richly p) : Petit v := hp.live.1

theorem petit_of_not (hp : Richly p) : ¬ C.Wealth → Petit p := hp.live.2.2

theorem rich_petit (hv : Petit v) (hp : Petit p) : Richly p := by
  by_cases w : C.Wealth
  swap
  · exact ⟨hp.legal,hv,fun h => (w h).elim,fun _ => hp⟩
  small_hoist v p with P r f
  have h : Richly (fun j => p (r j)) := by
    obtain ⟨x,_,m,e⟩ := exists_showFlag (p := fun j => p (r j)) (by rich)
    rw [e]; exact rich_showFlag (by rich) (by rich)
  exact h.pull f

attribute [local legal] legalPoint_inf legalPoint_sup legalPoint_add legalPoint_smul legalPoint_pairing

theorem rich_add (hp : Richly p) (hq : Richly q) :
    Richly (fun i => p i + q i) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨_,_,_,rfl⟩ := rich_reps hp
    obtain ⟨_,_,_,rfl⟩ := rich_reps hq
    simp only [← show_add]
    exact rich_showFlag hv (by rich)
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    exact rich_petit hv (by rich)

theorem rich_sup (hp : Richly p) (hq : Richly q) :
    Richly (fun i => p i ⊔ q i) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨_,_,_,rfl⟩ := rich_reps hp
    obtain ⟨_,_,_,rfl⟩ := rich_reps hq
    simp only [← show_sup]
    exact rich_showFlag hv (by rich)
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    exact rich_petit hv (by rich)

theorem rich_inf (hp : Richly p) (hq : Richly q) :
    Richly (fun i => p i ⊓ q i) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨_,_,_,rfl⟩ := rich_reps hp
    obtain ⟨_,_,_,rfl⟩ := rich_reps hq
    simp only [← show_inf]
    exact rich_showFlag hv (by rich)
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    exact rich_petit hv (by rich)

theorem rich_smul {a : I → g.R} (ha : Petit a) (hp : Richly p) :
    Richly (fun i => a i • p i) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨b,_,m,e⟩ := ha.represent
    obtain ⟨x,hx,n,rfl⟩ := rich_reps hp
    rw [←funext e]
    rw [← funext fun i => (v i).show_scale (n i) (m i) (ma := (v i).up (m i))]
    exact rich_showFlag hv (by rich)
  · have := petit_of_not hp w
    exact rich_petit hv (by rich)

section
variable {I : NSA.Obj} {v : I → C.Chart g} {x : I → G.R}

@[rich] theorem reward_rel (hv : Petit v) (hx : Reward x) :
    Reward (fun i => (v i).rel (x i)) := by
  simp only [rel, div_eq_mul_inv]
  have hg : Petit (fun i => (v i).unit⁻¹) := by
    change Petit (fun i => Scale.invNZ (v i).unit (v i).pos.ne')
    rich
  exact hx.mul_right (by rich) (fun i => inv_nonneg.mpr (v i).pos.le)

@[rich] theorem penalty_rel (hv : Petit v) (hx : Penalty x) :
    Penalty (fun i => (v i).rel (x i)) := by
  simpa only [Penalty,rel,neg_div] using reward_rel hv hx.reward_neg

@[rich] theorem twoway_rel (hv : Petit v) (hx : TwoWay x) :
    TwoWay (fun i => (v i).rel (x i)) :=
  ⟨reward_rel hv hx.1,penalty_rel hv hx.2⟩

@[rich] theorem reward_read (hv : Petit v) (hx : Reward x)
    (m : ∀ i, (v i).Small (x i)) :
    Reward (fun i => (v i).read (x i)) := by
  by_cases h : Nonempty I
  · exact (reward_rel hv hx).coarsen (v h.some).le (fun i => by rtrop only [m i])
  · rw [show (fun i => (v i).read (x i)) = fun _ => 0 from funext fun i => (h ⟨i⟩).elim]
    rich

@[rich] theorem penalty_read (hv : Petit v) (hx : Penalty x)
    (m : ∀ i, (v i).Small (x i)) :
    Penalty (fun i => (v i).read (x i)) := by
  by_cases h : Nonempty I
  · exact (penalty_rel hv hx).coarsen (v h.some).le (fun i => by rtrop only [m i])
  · rw [show (fun i => (v i).read (x i)) = fun _ => 0 from funext fun i => (h ⟨i⟩).elim]
    rich

@[rich] theorem twoway_read (hv : Petit v) (hx : TwoWay x)
    (m : ∀ i, (v i).Small (x i)) :
    TwoWay (fun i => (v i).read (x i)) :=
  ⟨reward_read hv hx.1 m,penalty_read hv hx.2 m⟩

@[rich] theorem reward_read' (hv : Petit v) (hx : Reward x)
    (m : ∀ i, (v i).Small (x i)) :
    Reward (fun i => (v i).read' _ (m i)) :=
  reward_read hv hx m

@[rich] theorem penalty_read' (hv : Petit v) (hx : Penalty x)
    (m : ∀ i, (v i).Small (x i)) :
    Penalty (fun i => (v i).read' _ (m i)) :=
  penalty_read hv hx m

@[rich] theorem twoway_read' (hv : Petit v) (hx : TwoWay x)
    (m : ∀ i, (v i).Small (x i)) :
    TwoWay (fun i => (v i).read' _ (m i)) :=
  twoway_read hv hx m

end

theorem twoway_pairing (hp : Richly p) (hq : Richly q) :
    TwoWay (fun i => (v i).pairing (p i) (q i)) := by
  have hv := petit_ambient hp
  by_cases w : C.Wealth
  · obtain ⟨_,_,m,rfl⟩ := rich_reps hp
    obtain ⟨_,_,n,rfl⟩ := rich_reps hq
    simp only [pairing_show]
    exact twoway_read hv (by rich) (fun i => (v i).small_pair (m i) (n i))
  · have a := petit_of_not hp w
    have b := petit_of_not hq w
    rich

end OAI.NumberTheory.RankCircuits.HX.Chart
