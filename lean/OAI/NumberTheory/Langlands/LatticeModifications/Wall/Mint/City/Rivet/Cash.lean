module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Crust
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Expanded
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Overpaint
public import OAI.NumberTheory.Langlands.AG.EStamp.Vertical.Share
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.InvoiceAsk

/-!
# Cashing a splitting tree

Clear denominators to return to vertical stamps on the actual total
model. Thinning allows overpainting at every leaf: its contribution
to **specialization in WK itself** is given by a green Koszul class
times a chip expansion. Combine using the splitting formula for Cartier
pushes on the total model.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet
open _root_.CategoryTheory AG Space Node.Rive Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

variable [Ovens C]
variable {s t : EStamp i.total.gd}

abbrev Wet (i : C.Site) (s : EStamp i.total.gd) := s.Vertical i.Q.M.param
abbrev coastStamp (i : C.Site) (s : EStamp i.total.gd) := s.pull i.spec.map

variable [C.Flourishes]

lemma shoreline (i : C.Site) : ∃ d : EStamp i.total.gd, i.shore = d.supp := by
  obtain ⟨_,v,e⟩ := (VDiv.effective_scalar _).stamp i.healthy.good
  refine ⟨_, Eq.trans ?_ (v.supp i.healthy.good.toRegular)⟩
  rw [e, VDiv.supp_scalar i.healthy.good.toRegular]
  exact i.coast

lemma depth (v : Wet i t) :
    ∃ d, i.Q.costs.eCost d = v.share ∧ i.Q.extent d = (coastStamp i t).supp := by
  obtain ⟨d,h⟩ := i.healthy.full.range_eCost (VDivR.eff_of v.effective)
  refine ⟨d,h,?_⟩
  have g := i.healthy.good.toRegular
  change ptMap _ ⁻¹' VDivR.supp (i.Q.costs.eCost d) = _
  rw [h, VDivR.supp_of g v.effective, v.supp g,coastStamp,EStamp.pull_supp]
  rfl

lemma wide (v : Wet i t) {l : Ink i.total}
    (h : (coastStamp i t).supp ⊆ (l.pull i.spec).lining.supp) :
    t.supp ⊆ l.lining.supp := by
  change (t.pull _).supp ⊆ (l.lining.pull _).supp at h
  rw [EStamp.pull_supp,EStamp.pull_supp] at h
  intro p a
  obtain ⟨_,rfl⟩ := i.beach v a
  exact h a

lemma booked (v : Wet i t) (f : C.Road i j) :
    ∃ u : Wet j (t.pull f.oven.map), u.share = f.ref.fee v.share := by
  refine ⟨v.pull f.lift.gdMap f.lift.away,?_⟩
  erw [f.real,EStamp.Vertical.share,v.toVDiv_pull]
  exact (VDivR.pull_of ..).symm

variable [ChartedAPI R.k]

abbrev drip (i : C.Site) := i.pan.yard.drop R.p

lemma drip_shore (v : Wet i t) (r) : (drip i t r).supp ⊆ i.shore := by
  rw [drip,Yard.range]; exact i.beach v

variable [Finite σ]

omit [ChartedAPI R.k] in
lemma green (v : Wet i t) : Green i (coastStamp i t) := by
  obtain ⟨d,c,f⟩ := depth v
  refine ⟨d,f, ?_⟩
  have e : VDiv.cls v.toVDiv = -t.L.cls := ELine.cls_dual _
  change i.Q.H (-i.Q.desk.v d) = EPicR.cls (t.L.pull _)
  rw [map_neg, i.Q.H_v,c,Farm.cl,LinearMap.comp_apply,EStamp.Vertical.share,VDivR.cls_of,
    e,map_neg,map_neg,neg_neg]
  exact EPicR.pull_cls ..

lemma drip_green (v : Wet i t) (r) : Green i (coastStamp i (drip i t r)) :=
  green (i.vertical (drip_shore v r))

open Filter
variable {l : Ink i.total}

/-- Acid interval expansion of all sufficiently thin ink pushes (provided the ink
reaches; we use this only when it reaches after sufficient thinning).

This predicate is designed to survive products by splitting: the property
survives arbitrary priced twists, so the twist appearing on one of
the terms causes no problem. -/
def Crisp (l : Ink i.total) (s : EStamp i.total.gd) :=
  ∀ᶠ r in atTop, ∀ b : l.Reaches (drip i s r), Acid i (i.spec.kPull (l.push b))

variable [CartierAPI] [WK.CAPI R.k]

omit [Finite σ] in
lemma Crisp.same (e : s.Same t) (u : Wet i s) (h : Crisp l t) : Crisp l s := by
  filter_upwards [h] with r g
  intro b
  rw [l.push_same i.pan.yard.net (i.pan.sharp (drip_shore u r)) (i.pan.yard.same R.p e r)]
  exact g _

lemma Crisp.mul (u : Wet i s) (v : Wet i t) (g : Crisp l s) (h : Crisp l t) :
    Crisp l (s.mul t) := by
  filter_upwards [g,h] with r a b
  have sh := i.pan.sharp (drip_shore (u.mul v) r)
  rw [drip,Yard.mul] at sh ⊢
  intro e
  rw [l.push_mul i.pan.yard.net sh,map_add,twist_pull]
  exact (a _).add ((b _).twist_by (drip_green u r).fits)

lemma Crisp.power (h : Crisp l s) (u : Wet i s) {n : ℕ} (p : 0 < n) :
    Crisp l (s.pow n) := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    cases n with
    | zero => exact h
    | succ _ =>
      rw [EStamp.pow_succ_succ]
      exact Crisp.mul (u.power _) u (ih (Nat.succ_pos _)) h

/-- Some positive multiple represented by a crisp stamp; consequently (see
`crunch`) **any** representing stamp has a crisp power. -/
def Due (l : Ink i.total) (x : VDivR i.Q.M.param) :=
  ∃ n : ℕ, 0 < n ∧ ∃ t, ∃ v : Wet i t, v.share = n • x ∧ Crisp l t

lemma Due.add {x y} (a : Due l x) (b : Due l y) : Due l (x + y) := by
  obtain ⟨n,p,_,u,h,c⟩ := a
  obtain ⟨m,q,_,v,g,d⟩ := b
  refine ⟨_, mul_pos p q, _, (u.power m).mul (v.power n), ?_,
    Crisp.mul (u.power _) (v.power _) (c.power u q) (d.power v p)⟩
  rw [(u.power m).shareMul (v.power n),u.sharePower q,v.sharePower p,h,g,
    ← mul_smul,← mul_smul,smul_add,Nat.mul_comm]

lemma Due.crunch (u : Wet i s) (a : Due l u.share) : Crunch l s := by
  obtain ⟨n,p,t,v,e,f⟩ := a
  obtain ⟨m,q,r⟩ := (u.power n).comparable v i.healthy.good.toRegular
    (by rwa [u.sharePower p, eq_comm])
  have g : Crisp l (s.pow (n*m)) :=
    .same ((s.pow_mul n m).trans r) (u.power _) (f.power v q)
  exact ⟨n*m,mul_pos p q,g.mono fun _ h b => (h b).get⟩

variable [WK.TowerAPI R.k] [WK.Thickness R.k]

omit [WK.CAPI R.k] in
lemma crisp_leaf (v : Wet i t) {z : i.Q.Pixel}
    (h : z.set ⊆ (l.pull i.spec).lining.supp)
    (m : (coastStamp i t).supp ⊆ z.set)
    (c : Chip ⊤ z ((l.pull i.spec).read h)) :
    Crisp l t := by
  obtain ⟨d,rg⟩ := shoreline i
  have den : Dense d.suppᶜ := by rw [← rg]; exact i.dry
  obtain ⟨y,e,f⟩ := color c
  have cut : CutOut i.spec := ⟨i.pan.strict,i.pan.cart,i.pan.closed⟩
  refine (i.pan.yard.vertical_leaf R.p (i := l) cut (C.battalion.floor i).chart.reduced
    rg den ((i.beach v).trans rg.subset) (wide v (m.trans h))
    (coat_choices (X := i.view) z) (coat_d m) y (over_color m h e.symm)).mono ?_
  rintro r ⟨_,_,sp⟩ b
  have m' : (coastStamp i (drip i t r)).supp ⊆ z.set := by
    rw [coastStamp,EStamp.pull_supp] at m ⊢
    rw [drip,Yard.range]; exact m
  have k : i.spec.kPull (l.push b) = fleck m' y := sp
  rw [k]
  exact f _ (drip_green v r) m'

lemma Claim.due {d} (a : Claim (l.pull i.spec) d) : Due l (i.Q.costs.eCost d) := by
  induction a with
  | add _ _ b f => rw [map_add]; exact b.add f
  | @leaf d z h m c =>
    obtain ⟨n,p,_,v,e,j⟩ := EStamp.Vertical.get_share i.healthy.good (i.Q.costs.eff d)
    refine ⟨n,p,_,v,e,crisp_leaf v h ?_ c⟩
    rw [coastStamp,EStamp.pull_supp]
    exact (Set.preimage_mono j).trans m

variable [Node.EmptyK R.k] [GD.FloorAPI R.k]

/-- Main crust argument, given the invoice property (`ask_free`).

Call it on the ink over the stamp's extent, i.e. the reduced locus,
and divide up the depth of that stamp (`get_claim`). At the resulting
site, our chosen total lift really does give a stamp of the new depth
(`booked`) and the pulled ink still supports the claim (`claim_agree`).
So use `Claim.due` there. -/
lemma bake_flat (billing : ∀ z : i.Q.Pixel, ∀ x : (i.spot z).K, Ask False z x)
    (a : s.supp ⊆ l.lining.supp) (b : s.supp ⊆ i.shore) :
    ∃ j, ∃ f : C.Road i j, Crunch (l.pull f.oven) (s.pull f.oven.map) := by
  have v := i.vertical b
  obtain ⟨d,h,m⟩ := depth v
  obtain ⟨j,f,c⟩ := get_claim (l := l.pull i.spec)
    (z := plot (X := i.view) (coastStamp i s)) (Ink.wide_pull a i.spec) (billing _ _) m.subset
  obtain ⟨u,e⟩ := booked v f
  refine ⟨j,f, Due.crunch u ?_⟩
  rw [e,← h,← f.eCost_depth]
  exact Claim.due (claim_agree l (agree_symm f.heat) c)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet
end

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet
open _root_.CategoryTheory AG Space Node.Rive Counter Battalion

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  {C : City.{u} S σ T} {i j : C.Site}

open Dormant

variable [Finite σ] [C.Wealthy] [Ovens C] [Node.EmptyK R.k]
  [CladAPI R.k] [DressAPI R.k] [EulerAPI R.k] [EngineAPI.{max 1 u} R.k]
  [ChartDimAPI R.k] [GD.FloorAPI R.k] [StampAPI] [AmpleAPI] [MistSprayAPI R.k]
  [WK.StackAPI R.k] [WK.TowerAPI R.k] [WK.Thickness R.k] [WK.CAPI R.k] [CartierAPI]

lemma cash : Crust C :=
  fun _ _ _ => bake_flat (fun _ _ => ask_free _ _)

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Rivet
