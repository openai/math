module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Taste
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Crust
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Flavor

/-! # Bake a pastry -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City

open _root_.CategoryTheory AG Space Node Rive Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}
lemma Backed.ovens [C.Flourishes] {e} (h : C.Backed e) : Ovens C where
  pan i :=
    let a := h.surface i.2
    ⟨a.cart,a.closed,i.dry,a.chart,a.airy,a.flat⟩
  lift f := h.total f

variable [Finite σ]

lemma Sugar.smul {x : i.view.K} (h : Sugar i x) (q : ℚ) : Sugar i (q • x) := fun n =>
  let ⟨_,v,m⟩ := h n; ⟨_,Submodule.smul_of_tower_mem _ _ v,m.smul _⟩

variable [C.Flourishes] [Ovens C] [ChartedAPI R.k]
  [CartierAPI] [WK.CAPI R.k]

/-- Pull a stamp d and its ink l to site i (on total models). Crunch
there, possibly moving further. The resulting WK class was lifted from
the model where we started. -/
lemma sweet (doIt : Crust C) {X} (x : Yard X)
    {l : Ink X} {d : EStamp X.gd}
    (h : d.supp ⊆ l.lining.supp) (z : Dense d.suppᶜ)
    (u : Node.Map i.total X) (vert : ptMap u.f ⁻¹' d.supp ⊆ i.shore) :
    ∃ j, ∃ f : C.Road i j, ∃ t q, ∃ b : l.Reaches t,
      Dilates d t q ∧ t.Sharp ∧
        Sugar j (f.eye.kPull (i.spec.kPull (u.kPull (q • l.push b)))) := by
  have wis : (d.pull u.map).supp ⊆ (l.lining.pull u.map).supp := by
    rw [EStamp.pull_supp,EStamp.pull_supp]
    exact Set.preimage_mono h
  obtain ⟨j,f,m,pos,r⟩ := doIt (l.pull u) _ wis ((d.pull_supp _).subset.trans vert)
  obtain ⟨s,g,b⟩ := (r.and (x.swallow R.p _ ((pow_range d m pos).subset.trans h))).exists
  let t := x.drop R.p (d.pow m) s
  have dil := dilates_drop x R.p d m pos s
  have sharp : t.Sharp := EStamp.sharpChart x.chart (by rw [← dil.range]; exact z)
  let v := f.oven.trans u
  have shp : (t.pull v.map).Sharp := by
    apply j.pan.sharp
    rw [EStamp.pull_supp, ← dil.range]
    intro p k
    rw [Set.mem_preimage,show v.f = _ ≫ _ from rfl,ptMap_comp] at k
    exact f.wards (vert k)
  have pay : Candy (l.pull v) (t.pull v.map) := by
    unfold t
    rw [x.pull j.pan.yard,EStamp.pull_pow]
    exact g
  refine ⟨_,f,_,_,b,dil,sharp,?_⟩
  rw [← f.heats,← Node.Map.kPull_trans f.oven,map_smul,map_smul,
    l.pull_push x.net j.pan.yard.net v sharp shp]
  exact (pay _).smul _

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
  [EAPI R.k] [ChargeAPI R.k] [WK.StackAPI R.k] [BMLaws (Space R.k)] [CycleAPI R.k]
  [ChowModelAPI R.k] [GradeLaw (Space R.k)] [HomogeneousSeeds (Space R.k)]
  [Orientation R.k] [StampChargeAPI R.k] [EO.CutChargeAPI R.k] [WK.TowerAPI R.k]
  [C.Detects] [GD.FloorAPI R.k]
  {e : ∀ a, EStamp (T.obj a).gd}

/-- Put it all together.

Moorage at j provides the diagram of total models
`j.total → X`, lifting the window `j.view → j.X` on the special
fibres. Take flavor there, so it prices the discrepancy upon restriction to
`j.X`. After a frost we can exploit even a WK version of this pricing.
By `sweet` we can use all this even when the final price comes from
crust at some later site. -/
lemma serve (rim : T.Rim e)
    (back : C.Backed e)
    (fr : Sifting R.k R.p) (doIt : Crust C)
    {x y v w n} (left : i.w.Matches x n v) (right : i.w.Matches y n w)
    (h : Faces (e i.age) n (EO.charge v) (EO.charge w)) :
    ∃ k, ∃ g : C.Road i k, ∃ p,
      C.Bake k.2 n (g.script x) (g.script y) (g.step.kPull v) (g.step.kPull w) p := by
  -- Pick calibrated stage and moorage.
  obtain ⟨Q,W,E⟩ := rim.2.2.2
  obtain ⟨j,⟨f⟩,_,cal⟩ := i.high (W i.age)
  obtain ⟨X,G,_,_,J,F,d,chart,airy,flat,cart,closed,dense,vert,same,sq,rg⟩ :=
    back.moorage f.le j.2
  have m : Mold (X := j.X) J := ⟨cart,closed,dense,chart,airy,flat⟩
  let u : Node.Map j.total m.total :=
    ⟨_,F,m.sub j.pan (u := j.w.gaze) sq rg.subset⟩
  have square : (j.spec.trans u).Agrees (j.w.gaze.trans m.spec) := sq

  -- Flavor at that total model.
  obtain ⟨l,wider,read⟩ := flavor_twin R.p (e _) f.le Q cal (E _)
    ((E _).trans (rim.2.1 f.le).symm) h m.strict closed m.ff m.yard vert same

  -- Frost and price.
  obtain ⟨k,g,kill⟩ := frost rim fr j
  have still : ptMap (g.oven.trans u).f ⁻¹' d.supp ⊆ k.shore := by
    intro p t
    rw [Set.mem_preimage,Node.Map.trans,ptMap_comp] at t
    exact g.wards (rg.subset (vert t))
  obtain ⟨a,b,t,q,reach,dil,sharp,sug⟩ := sweet doIt m.yard wider
    (dense.mono (Set.compl_subset_compl.mpr vert)) _ still
  obtain ⟨p,vp,rp⟩ := sug n

  let z := q • l.push reach
  let δ := f.step.kPull (v - w) - m.spec.kPull z
  have eq : EO.part n (EO.charge δ) = 0 := read dil sharp reach

  -- Filling.
  let P := b.eye.kPull (k.spec.kPull ((g.oven.trans u).kPull z))
  let A : C.Road i a := b.comp (g.comp f)
  have diff : A.eye.kPull (i.w.gaze.kPull (v - w)) - P =
      b.eye.kPull (g.eye.kPull (j.w.gaze.kPull δ)) := by
    dsimp only [P,δ]
    rw [show A.eye = b.eye.trans (g.eye.trans f.eye) from rfl]
    rw [Node.Map.kPull_trans, Node.Map.kPull_trans g.eye f.eye, f.through,
      Node.Map.kPull_trans g.oven, g.heats, ← Node.Map.kPull_trans j.spec,
      square.kPull_eq, Node.Map.kPull_trans,
      ← map_sub, ← map_sub, ← map_sub]
  refine taste A left right ⟨vp,P,(Site.fromTotal _).mpr ⟨_,b.heats _⟩,?_,?_,rp⟩
  · rw [diff]
    rw [← Node.Map.kPull_trans, ← Node.Map.kPull_trans, ← Node.Map.pull_charge,
      ← Node.Map.pull_part,eq,map_zero]
  · rw [diff]
    exact (kill eq).pull _

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City
