module
public import OAI.NumberTheory.RankCircuits.Rich.Glue
public import OAI.NumberTheory.RankCircuits.Rich.Zone
public import OAI.NumberTheory.RankCircuits.Flags.Flag

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

def rspace (C : HX G κ) : RSpace where
  carrier := Σ V : C.Obj, V.Flag
  live z := Petit (fun i => (z i).1) ∧ Richly (fun i => (z i).2.cut) ∧
    ∃ s, Petit s ∧ ∀ i, (z i).2.On (s i)
  pull f h hf :=
    let ⟨ha,hx,s,hs,e⟩ := h
    ⟨ha.pull f hf,hx.pull f hf,_,hs.pull f hf,fun i => e _⟩
  split p z l r := by
    obtain ⟨a,c,s,hs,es⟩ := l; obtain ⟨b,d,t,ht,et⟩ := r
    obtain ⟨_,rfl,rfl⟩ := reunite (fun _ => Grain G) p s t
    exact ⟨.split p a b, .split p c d,_,.split p hs ht,ival_cover p es et⟩

instance {V : C.Obj} : RLaw V.Flag (rspace C) := ⟨fun x => ⟨_,x⟩⟩

theorem petit_ambient (h : Richly x) : Petit v := h.live.1

@[rich] theorem rich_cut (h : Richly x) : Richly (fun i => (x i).cut) :=
  h.live.2.1

@[rich] theorem rich_cut_apply {t} (h : Richly x) (ht : Petit t) :
    Richly (fun i => (x i).cut (t i)) := (rich_cut h).eval ht

theorem petit_grain (h : Richly x) :
    ∃ s, Petit s ∧ ∀ i, (x i).On (s i) := h.live.2.2

theorem rich_of (s : I → Grain G) (on : ∀ i, (x i).On (s i))
    (hx : Richly (fun i t => (x i).cut t))
    (hv : Petit v := by rich) (hs : Petit s := by rich) :
    Richly x := by
  change Richly (fun i => (x i).cut) at hx
  refine ⟨legal_fun fun P r hr => ?_,hv,hx,s,hs,on⟩
  exact plot_of _ (fun i => on (r i)) (hx.legal.map hr) (hs.pull _ hr.internal).legal

@[rich] theorem rich_make {s : I → Grain G} {f : ∀ i, ℝˢ → (v i).Sub}
    {h : ∀ i, Grained (f i) (s i)} {l : ∀ i, Legal (f i)}
    (hv : Petit v) (hs : Petit s) (hf : Richly (fun i t => f i t)) :
    Richly (fun i => make (s i) (f i) (h i) (l i)) :=
  rich_of s (fun i => h i) hf

@[rich 100] theorem rich_petit [C.Wealth] (hv : Petit v) (hx : Petit x) :
    Richly x := by
  small_hoist v x with P r f
  obtain ⟨s,ls,h⟩ := grains (x := fun j => x (r j)) (by rich)
  exact rich_of _ (fun i => h (f i)) (by rich)

theorem petit_common (hx : Richly x) (hy : Richly y) :
    ∃ s, Petit s ∧ (∀ i, (x i).On (s i)) ∧ (∀ i, (y i).On (s i)) := by
  obtain ⟨s,_,a⟩ := petit_grain hx
  obtain ⟨t,_,b⟩ := petit_grain hy
  exact ⟨fun i => s i ∪ t i, by rich, fun i => (a i).mono Grain.subset_union_left,
    fun i => (b i).mono Grain.subset_union_right⟩

theorem rich_boxes (hx : Richly x) : ∃ b, G.Mod b ∧ 0 ≤ b ∧ ∀ i, (x i).box b := by
  obtain ⟨s,hs,h⟩ := petit_grain hx
  obtain ⟨P,r,s,l,rfl⟩ := hs.factor
  obtain ⟨b,m,p,k⟩ := Legal.exists_mod_bound (f := fun i => max (-(s i).lo) (s i).hi)
    (by legal) (fun i => (s i).lo_mod.neg.max (s i).hi_mod)
  exact ⟨b,m,by trop,fun i => (h i).box.mono (le_of_abs_le (k _))⟩

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
