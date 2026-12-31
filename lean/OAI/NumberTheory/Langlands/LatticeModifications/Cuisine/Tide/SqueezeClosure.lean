module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Squeeze
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Coast
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.DescentSplit
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Primed.Reserve
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.BridgeCases
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Latch
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Scout
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Harbor
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Focal
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Bank
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Screen

/-!
# Squeezing descent down a paired ridge

See also `Ridge.Pier` for the two-sided version of this ridge argument
(also with a recipe at source). Here we've authenticated exit cuts,
separately, and need only exhibit a would-be source cut at bottom.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide

open PIT Supply Emission Filter
open scoped Ac

section
  open Ridge Cube Stereo

  section

  variable [Serre.Available.{0}]
  variable {K : Ac.{0}} [Tensor K]
  variable {I J Z : Type} {x : Lot K I} {y : Lot K J}

  variable [GeneralizedBooleanAlgebra Z]
  variable {B : Bight x y} (G : Bridge B) (X : Geo x) (Y : Geo y)
  variable {z : Z} {W : Qty → Prop} {r : Chest y Z}

  private def Throughout (G : Bridge B) (r : Chest y Z) (z : Z) (q : Qty) :=
    ∀ {a w d c}, Ship x q a w d c → G.Descends r z q a

  include X Y

  private lemma squeeze_pier {p : Permit y.M}
      {n : ℕ} {φ : Flight x.M n} {ψ : Flight y.M n} {w : Qty}
      {t : Buoy I K}
      (ne : x.hedge.st.F.Nonempty)
      (live : Live y.hedge.st r W)
      (rule : Rule y.hedge.st y.v W W p r)
      (ht : t.Valid x)
      (l : W t.fare) (h : W (t.fare + w))
      (pair : B.Copies φ ψ)
      (v : φ.Valid x.hedge.st w) (v' : ψ.Valid y.hedge.st w) (pv' : p w ψ)
      (high : Throughout G r z (t.fare + w)) :
      G.Descends r z t.fare (t.batch x) := by
    obtain ⟨c,s⟩ := X.float ht
    have fit := fits_old ne pair.early ht
    have fit' := fits_right G ne pair v ht
    obtain ⟨i,hi,edge⟩ := pair.couple t ht (fun u => X.holds (swell v s fit u))
    have out (e : Exit n) := swell_exit v s fit e
    choose cuts paint using (fun e => (high (out e)).all_links X Y live h (out e))
    have b := swell_bottom v s fit
    have db : G.Descends r z t.fare ((t.batch x).mul (φ.load ⊥)) := by
      refine ⟨((t.reindex B.g).batch y).mul (ψ.load ⊥),_,G.has (X.sound b) (hi ⊥),
        screen (fun e => mealMap x.U x.v.lamp (egress x.v φ (t.batch x) e)) cuts,?_⟩
      rw [rule l (G.float X Y s) v' pv' h fit']
      exact paints_screen G.left.exact G.right.exact (fun e => edge _ _ e.2)
        (fun e => paint e _ _ (G.has (X.sound (out e)) (hi _)))
    obtain ⟨f,g,hfg,hgf⟩ := to_bottom v (t.batch x)
    exact db.path X Y live l (.edge
      (i := ⟨_,_,meal_cancel (X.holds s) hgf,meal_cancel (X.holds b) hfg⟩)
      ⟨_,_,b⟩ ⟨_,_,s⟩
      ⟨⟨_,_,_,_,b,s,Eventually.of_forall fun _ => le_rfl⟩,g,rfl⟩)

  end

  variable [Serre.Available.{0}] [Coast]
  variable {K : Ac.{0}} [Tensor K]
  variable {I : Type} {S : Theme I} {x : Years K S}
  variable {U : UFrame I} {p : x.Buttons} {s : ℕ → ℕ} {t : Twin} {m : S.Records}
  variable {J : Type} {T : Theme J} {y : Years K T} {V : UFrame J}
  variable {b : U.Branch V} {k : Calendar x b y} {q : y.Buttons} {n : T.Records}
  variable {Z : Type} [GeneralizedBooleanAlgebra Z]
  variable {σ : Strait t} {r : Recipe V (y.lamp n) Z} {z : Z} {a w : Qty}

  private lemma squeeze_haul
      {B : Bight (x.harbor U t.face m) (y.harbor V t.face n)}
      (hx : Ready U p s t m) (hy : Ready V q s t n)
      (G : Bridge B) (mir : Mirror B (yearPolicy p m) (yearPolicy q n))
      (ss : σ.Sound) (level : Level σ n r)
      (l : σ.Wide a) (ray : t.face.Sunray w)
      (high : Throughout G r z (a+w)) :
      Throughout G r z a := by
    intro _ _ _ c u
    by_cases pos : 0 < c
    · obtain ⟨b,hb,rfl,i,path⟩ := hx.xy.moored u pos
      refine Bridge.Descends.path hx.xy.geo hy.xy.geo level.live l path ?_
      obtain ⟨_,s⟩ := hx.xy.geo.float hb
      have rays := mir.paired_dry hx.xy hy.xy le_rfl le_rfl ray
      obtain ⟨φ,ψ,v,v',pair,_⟩ := rays.left ManyRoles.univ s.marked.regular.spare
      have rule : RidgeRel σ σ n r := pack hy ⟨ss,ss,.refl _⟩ level
      exact squeeze_pier G hx.xy.geo hy.xy.geo hx.xy.age.choose_spec.nonempty
        level.live rule hb l (l.add ray.supports ray.nonneg) pair v.2.1 v'.2.1 v' high
    · exact Bridge.descends_zero hx.xy.geo u pos

  private lemma squeeze_test (hx : Ready U p s t m) (hy : Ready V q s t n)
      (e : k.Match m n) (rep : Mirrors k p q)
      (ss : σ.Sound) (level : Level σ n r)
      {h : (k.harbor t.face m n).Plugged} {high : Qty → Prop}
      (A : Async (n.station V t.face) t r high)
      (l : σ.Wide a) (ray : t.face.Sunray w) (hw : high (a+w))
      (pt : KSPoint h r z (a+w)) : KSAll h r z a := by
    obtain ⟨G⟩ := bridge_lens hx.xy hy.xy e h
    have high : Throughout G r z (a+w) := by
      obtain ⟨_,_,_,_,pos,u,_,_,_,_,_,paint⟩ := pt
      intro _ _ _ _ v
      exact Bridge.Descends.high hy.xy.geo hx.xy level.live A
        (l.add ray.supports ray.nonneg) hw pos ⟨_,_,u⟩ ⟨_,_,v⟩
        ⟨_,_,G.has (hx.xy.geo.sound u) ⟨_,_,_,rfl⟩,_,paint⟩
    intro _ _ _ _ u
    have low := squeeze_haul hx hy G (mirror_calendar e h rep) ss level l ray high u
    obtain ⟨_,paint⟩ := low.all_links hx.xy.geo hy.xy.geo level.live l u
    exact ⟨_,fun _ _ _ _ => paint _ _ (G.has (hx.xy.geo.sound u) ⟨_,_,_,rfl⟩)⟩

end

theorem squeezeKS [Serre.Available.{0}] [Coast] : SqueezeKS := by
  exact ⟨fun hx hy e rep ss level A l ray hw => squeeze_test hx hy e rep ss level A l ray hw⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide
