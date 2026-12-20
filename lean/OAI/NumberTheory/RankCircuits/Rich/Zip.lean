module
public import OAI.NumberTheory.RankCircuits.Rich.Flag
public import OAI.NumberTheory.RankCircuits.Flags.Zip

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.HX.Obj.Flag
open NSA Growth
set_option synthInstance.maxSize 4096
variable {G : Scale} {κ : HX.Sig G} {C : HX G κ} {I : NSA.Obj.{3}}
variable {v : I → C.Obj} {x y : ∀ i, (v i).Flag}

variable {κ' : HX.Sig G} {D : HX G κ'} {w : I → D.Obj}
    {κ'' : HX.Sig G} {E : HX G κ''} {u : I → E.Obj}

@[rich] theorem rich_zip {z : ∀ i, (w i).Flag}
    {f : ∀ i, (v i).Sub → (w i).Sub → (u i).Sub}
    {h : ∀ i, ZipOK (f i)} {l : ∀ i, Legal (f i)}
    (hu : Petit u) (hx : Richly x) (hz : Richly z)
    (hf : ∀ (J : NSA.Obj.{3}) (r : J → I), IsInternal r →
      ∀ a b, Richly a → Richly b → Richly (fun j => f (r j) (a j) (b j))) :
    Richly (fun i => zip (x i) (z i) (f i) (h i) (l i)) := by
  obtain ⟨s,_,a⟩ := petit_grain hx
  obtain ⟨t,_,b⟩ := petit_grain hz
  refine rich_of (fun i => s i ∪ t i) (fun i => .zip
    ((a i).mono Grain.subset_union_left) ((b i).mono Grain.subset_union_right)) ?_
  simp only [cut_zip]
  rich

@[rich] theorem rich_map {f : ∀ i, CutMap (v i) (w i)}
    (hw : Petit w) (hf : SendsRich (fun i => (f i).toFun)) (hx : Richly x) :
    Richly (fun i => (f i).map (x i)) := by unfold CutMap.map; rich

@[rich] theorem rich_boxMap [D.Wealth] {a b} {f : ∀ i, (v i).Sub → (w i).Sub}
    {m : ∀ i, Monotone (f i)} {l : ∀ i, Legal (f i)}
    {ma : ∀ i, G.Mod (a i)} {mb : ∀ i, G.Mod (b i)}
    (hw : Petit w) (hx : Richly x) (ha : Petit a) (hb : Petit b) (hf : SendsRich f) :
    Richly (fun i => (x i).boxMap (f i) (a i) (b i) (m i) (l i) (ma i) (mb i)) := by
  obtain ⟨s,_,h⟩ := petit_grain hx
  refine rich_of (fun i => s i ∪ (.single _ (ma i) ∪ .single _ (mb i))) (fun i =>
    ((h i).mono Grain.subset_union_left).boxMap (by simp) (by simp)) ?_
  simp only [cut_boxMap]
  rich

variable [C.Wealth]

@[rich] theorem rich_inf (hx : Richly x) (hy : Richly y) :
    Richly (fun i => x i ⊓ y i) := by
  obtain ⟨s,_,a,b⟩ := petit_common hx hy
  have := petit_ambient hx
  refine rich_of s (fun i => (a i).inf (b i)) ?_
  simp only [cut_inf]; rich

@[rich] theorem rich_sup (hx : Richly x) (hy : Richly y) :
    Richly (fun i => x i ⊔ y i) := by
  obtain ⟨s,_,a,b⟩ := petit_common hx hy
  have := petit_ambient hx
  refine rich_of s (fun i => (a i).sup (b i)) ?_
  simp only [cut_sup]; rich

@[rich] theorem rich_flag {p : ∀ i, (v i).Sub} (hv : Petit v) (hp : Richly p) :
    Richly (fun i => (p i).flag) := by unfold Sub.flag; rich

end OAI.NumberTheory.RankCircuits.HX.Obj.Flag
