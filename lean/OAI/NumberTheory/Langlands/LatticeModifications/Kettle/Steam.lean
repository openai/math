module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Peel
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.LintelOrchard
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bed
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.OrbitLaw

/-!
Uniform orchard protection.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Kettle
open AG Space Wall


open _root_.CategoryTheory Filter
attribute [local instance_reducible] Roster.duo
variable {R : Roster} {S : Shape R}

def ClearLevel (S : Shape R) (l : ℕ) : Prop :=
  ∀ b : Wall.Badge S R.home, (S.gd l).Eye (S.overhead l) (b.canopy l)

lemma clearLevel [ChartDimAPI R.k] [S.BedAPI] [S.OrbitLaw] :
    ∀ᶠ l in atTop, ClearLevel S l := by
  obtain ⟨n,hn⟩ := Shape.OrbitLaw.eventual_all (S := S)
  filter_upwards [eventually_ge_atTop n, eventually_gt_atTop 0] with l hl hl'
  intro b
  have : NeZero l := ⟨hl'.ne'⟩
  have h := S.bed l
  refine ⟨GD.isClosed_hull .., GD.stable_hull _ _, ?_,
    h.fresh.hull_irred h.charted isIrreducible_singleton⟩
  obtain ⟨X,f,hX,hd,-,hs,x,hx⟩ := hn l hl b
  have h₁ := Cup.Slim.closure_range_image hX h.charted f hd
  refine (h₁.subset (GD.hull_min (Set.singleton_subset_iff.mpr ?_) isClosed_closure
    (hs.close h.charted h.fresh.toAiry))).dim_red h.charted (GD.isClosed_hull ..)
  apply subset_closure
  exact ⟨bpt ((ptIso _).hom ≫ ofPoint x), by rw [← bpt_comp, Category.assoc, ofPoint_comp, hx]⟩

variable {l m : ℕ} {I : Type} {b : I → Wall.Badge S R.home}

lemma canopy_forget (b : Wall.Badge S R.home) (h : (l : ℕ∞) ≤ m) :
    Set.MapsTo (ptMap (S.forget h)) (b.canopy m) (b.canopy l) := by
  apply GD.mapsTo_hull (S.forgetMap h)
  rintro p rfl
  rw [← bpt_comp, Category.assoc, ofPoint_comp, Wall.Badge.forget_low]
  exact rfl

lemma ClearLevel.orchard (hc : ClearLevel S m) (ho : Orchard b l) (hle : l ≤ m) :
    Orchard b m where
  apart _ _ ne := Set.disjoint_left.mpr (fun _ hi hj => by
    have h : (l : ℕ∞) ≤ m := by exact_mod_cast hle
    exact Set.disjoint_left.mp (ho.apart ne) (canopy_forget _ h hi) (canopy_forget _ h hj))
  irred _ := (hc _).irred
  dim _ := (hc _).dim

lemma ClearLevel.twins (hc : ClearLevel S.duo l) (ho : Orchard b l) :
    Orchard (fun i => (b i).twin) l where
  apart i j ne := Set.disjoint_left.mpr fun _ hi hj =>
    Set.disjoint_left.mp (ho.apart ne)
      ((b i).peel_shade false hi) ((b j).peel_shade false hj)
  irred _ := (hc _).irred
  dim _ := (hc _).dim

end OAI.NumberTheory.Langlands.LatticeModifications.Kettle
