module
public import OAI.NumberTheory.RankCircuits.Rich.Zip
public import OAI.NumberTheory.RankCircuits.Rich.Join
public import OAI.NumberTheory.RankCircuits.Flags.Cone

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} [C.Wealth] {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

@[rich] theorem rich_span {D : I → NSA.Obj.{0}} [∀ i, G.Small (D i)]
    [∀ i, Nonempty (D i)] {w : ∀ i, D i → ℝˢ} {u : ∀ i, D i → (v i).Sub}
    {m : ∀ i k, G.Mod (w i k)} {g : ∀ i, Sub.join (u i) = ⊤}
    {lw : ∀ i, Legal (w i)} {lu : ∀ i, Legal (u i)}
    (hv : Petit v) (hw : Petit w) (hu : Richly (fun i k => u i k)) :
    Richly (fun i => span (w i) (u i) (m i) (g i) (lw i) (lu i)) := by
  change Richly u at hu
  have hd := hu.petit_index
  unfold span spanCuts
  rich

@[rich] theorem rich_combine {f : I → ℝˢ → ℝˢ → ℝˢ} {h : ∀ i, CanCombine G (f i)}
    (hx : Richly x) (hy : Richly y) (hf : Petit f) :
    Richly (fun i => (x i).combine (y i) (f i) (h i)) := by
  obtain ⟨s,_,a,b⟩ := petit_common hx hy
  rw [funext fun i => combine_eq (h i) (a i) (b i)]
  have := petit_ambient hx
  unfold combineVia Rect.lo
  rich

@[rich] theorem rich_add (hx : Richly x) (hy : Richly y) :
    Richly (fun i => x i + y i) :=
  rich_combine hx hy (by rich)

@[rich] theorem rich_rescore {f : I → ℝˢ → ℝˢ} {m : ∀ i, Monotone (f i)}
    {b : ∀ i ⦃x⦄, G.Mod x → G.Mod (f i x)} {l : ∀ i, Legal (f i)}
    (hx : Richly x) (hf : Petit f) :
    Richly (fun i => (x i).rescore (f i) (m i) (b i) (l i)) := by unfold rescore; rich

variable {a b : I → ℝˢ} {ma : ∀ i, G.Mod (a i)} {mb : ∀ i, G.Mod (b i)}

@[rich] theorem rich_shift (hx : Richly x) (ha : Petit a) :
    Richly (fun i => (x i).shift (a i) (ma i)) := by unfold shift; rich

@[rich] theorem rich_scale (hx : Richly x) (ha : Petit a) :
    Richly (fun i => (x i).scale (a i) (ma i)) := by unfold scale; rich

@[rich] theorem rich_seg (hx : Richly x) (hy : Richly y) (ha : Petit a) :
    Richly (fun i => (x i).seg (y i) (a i)) := by unfold seg; rich

@[rich] theorem rich_clamp (hx : Richly x) (ha : Petit a) (hb : Petit b) :
    Richly (fun i => (x i).clamp (a i) (b i) (ma i) (mb i)) := by
  have := petit_ambient hx
  unfold clamp; rich

@[rich] theorem rich_clip (hx : Richly x) (ha : Petit a) :
    Richly (fun i => (x i).clip (a i) (ma i)) := by unfold clip; rich

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
