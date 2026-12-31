module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive.Yard
public import OAI.NumberTheory.Langlands.AG.WK.Tower
public import OAI.NumberTheory.Langlands.AG.ThinTrim
import OAI.NumberTheory.Langlands.AG.GoodChart
import OAI.NumberTheory.Langlands.AG.QIdealDescent
import OAI.NumberTheory.Langlands.AG.QIdeal.Stamp
import OAI.NumberTheory.Langlands.AG.Affine
import OAI.NumberTheory.Langlands.AG.KoszE

/-! # Thinning tower -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

open Filter
variable [ChartedAPI k] (x : Yard X)
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]
variable (s : EStamp X.gd)

lemma Yard.incline {m n : ℕ} (e : m ≤ n) :
    (x.drop p s m).ideal ≤ (x.drop p s n).ideal := by
  let := (x.perf p).1
  let := (x.perf p).2
  rw [Yard.drop,Yard.drop,EStamp.thin_ideal,EStamp.thin_ideal]
  exact s.ideal.thin_monotone p e

lemma Yard.swallow {t : EStamp X.gd} (h : s.supp ⊆ t.supp) :
    ∀ᶠ n in atTop, t.ideal ≤ (x.drop p s n).ideal := by
  let := (x.perf p).1
  let := (x.perf p).2
  obtain ⟨A,b,_,a⟩ := x.net.atlas
  have hc := (Submodule.fg_iff_compact _).mp (t.stamp.fg b)
  simp only [EStamp.supp,QIdeal.good,compl_compl] at h
  have u : t.ideal.val b ≤ ⨆ n, (x.drop p s n).ideal.val b := by
    simpa only [Yard.drop,EStamp.thin_ideal,QIdeal.thinSum,QIdeal.val_iSup]
      using QIdeal.le_thinSum p x.chart h b
  have hm : Monotone (fun n => (x.drop p s n).ideal.val b) := fun _ _ e => x.incline p s e b
  obtain ⟨_,⟨m,rfl⟩,v⟩ := hc _ _ (Set.range_nonempty _) hm.directed_le.directedOn_range
    isLUB_iSup u
  filter_upwards [eventually_ge_atTop m] with n hn
  have w : t.ideal.val b ≤ (x.drop p s n).ideal.val b := v.trans (hm hn)
  refine a.joint.ideal_le (fun _ _ φ => ?_)
  change t.ideal.val (X.space.map φ b) ≤ (x.drop p s n).ideal.val (X.space.map φ b)
  erw [t.ideal.naturality,(x.drop p s n).ideal.naturality]
  exact Ideal.map_mono w

include x p in
lemma Yard.goodNet : X.gd.GoodNet :=
  ⟨x.net,x.chart.qsMap (PerfectQP.pt p).charted _,
    (x.airy.arr x.chart).1.qcMap x.chart _,(x.airy.arr x.chart).1.qsMap x.chart _⟩

namespace Splash

abbrev step (n) := slice (x.drop p s n)

abbrev face {m n} (h : m ≤ n) : Map (step x p s n) (step x p s m) :=
  Ink.shrink (x.incline p s h)

abbrev proj (n) : Map (lot (plot s)) (step x p s n) :=
  botLift (visit (plot s)) (blank_visit (x.range p n).symm.subset)

lemma strict {m n} (h : m ≤ n) : (face x p s h).Strict :=
  via_strict (u := slit _) rfl _ _

lemma strict_proj (n) : (proj x p s n).Strict :=
  via_strict (u := visit _) rfl _ _

def trim :=
  letI := (x.perf p).1
  letI := (x.perf p).2
  s.trim p x.chart

def tower : GD.Tower (S := (trim x p s).system) (lot (plot s)).gd
    (fun n => (proj x p s n).f) where
  stage n := (step x p s n).gd
  proj n := (proj x p s n).map
  map h := (face x p s h).map
  comm _ := rfl
  trans _ _ := rfl

lemma aff : (tower x p s).IsAffineLimit where
  limit := (trim x p s).isLimit
  transition a := ((trim x p s).closed_face a).affine
  proj n := GD.Map.Cart.of_trans (D := (slit (x.drop p s n)).map)
    (x.cart (plot s)) (slit_cart _)
  map {m n} _ := GD.Map.Cart.of_trans (D := (slit (x.drop p s m)).map)
    (slit_cart (x.drop p s n)) (slit_cart _)

variable [WK.TowerAPI k]

lemma cont (n) : WK.TowerContinuous (tower x p s) (i := n) (step x p s n).cap := by
  let d := x.drop p s n
  refine WK.TowerAPI.continuous (aff x p s)
    ((x.goodNet p).base (slit_cart d) d.ideal.closedImm_zeros.affine)
    (step x p s n).closed ?_
  intro A b
  have e : point b ⁻¹' (step x p s n).capᶜ = point (d.inc.app b) ⁻¹' X.capᶜ :=
    Set.ext (fun q => by
      change ptMap d.inc (point b q) ∈ X.capᶜ ↔ _
      erw [ptMap_point]
      rfl)
  rw [e]
  exact x.chart.compact_preimage X.closed.isOpen_compl _

omit [ChartedAPI k] [WK.TowerAPI k] in
private lemma zero {u : Map Y X} {v : X.K} (h : u.Strict)
    (z : WK.pullG u.map Set.Subset.rfl v = 0) : u.kPull v = 0 := by
  suffices ∀ t (a : ptMap u.f ⁻¹' X.cap = t), WK.pullG u.map a.subset v = 0 from this _ h
  rintro _ rfl
  exact z

omit [ChartedAPI k] [WK.TowerAPI k] in
private lemma lift_of (u : Map Y X) {t : Set X.space.Pt} {w : Y.K} (h : t = X.cap)
    {i : ptMap u.f ⁻¹' t ⊆ Y.cap} {v} (e : WK.pullG u.map i v = w) :
    ∃ v, u.kPull v = w := by
  subst t
  exact ⟨v,e⟩

lemma kernel {m} (v : (step x p s m).K) (e : (proj x p s m).kPull v = 0) :
    ∃ n, ∃ h : m ≤ n, (face x p s h).kPull v = 0 := by
  obtain ⟨n,h,w⟩ := (cont x p s m).kernel (strict_proj x p s m) v e
  exact ⟨_,h,zero (strict x p s h) w⟩

lemma lift (v : (lot (plot s)).K) :
    ∃ n, ∃ w, (proj x p s n).kPull w = v := by
  obtain ⟨n,h,w,j,e⟩ := (cont x p s 0).lift (strict_proj x p s 0) v
  exact ⟨n,lift_of _ (strict x p s h) e⟩

end Splash
end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

end

/-! # Ink extension -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive
open _root_.CategoryTheory AG Space

variable {k : Type} [Field k] {X Y Z : Node k}

variable {s : EStamp X.gd} {v : Set X.space.Pt}

lemma lot_pre {t : X.gd.Pixel} (h : t.set ∩ v ⊆ X.cap) :
    ptMap t.inc ⁻¹' v ⊆ (lot t).cap :=
  fun p a => h ⟨t.mem p,a⟩

lemma slit_pre (h : s.supp ∩ v ⊆ X.cap) :
    ptMap s.inc ⁻¹' v ⊆ (slice s).cap :=
  fun p a => h ⟨(slit_range s).subset (Set.mem_range_self p),a⟩

variable [ChartedAPI k] (x : Yard X)
variable (p : ℕ) [Fact p.Prime] [CharP k p] [PerfectRing k p]

open Splash
variable [WK.TowerAPI k]

include x p in
lemma Yard.ink_up (w : (Rive.lot (plot s)).K) :
    ∃ i : Ink X, ∃ h : s.supp ⊆ i.lining.supp, i.read (t := plot s) h = w := by
  obtain ⟨n,v,e⟩ := lift x p s w
  exact ⟨.of v, (x.range p n).symm.subset, e⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Rive

end
