module

public import OAI.NumberTheory.Langlands.AG.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.RialtoAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Center.Enact
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Switch.Outlet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Voltage
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Switch.Billing
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Radio.Showtime

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Clip
variable {c : S.Center}

private lemma residence {F : FieldOver R.toGround} (C : Scene S F) (t : Tag R.p F.K)
    (h : ∀ j, C.tag j = t) {z : c.Quill} {s} (fits : z.Fits s) :
    Residence c C t h z.closed.ideal
      (c.showplace C t h s (WittVector.map (algebraMap _ _)) 1) where
  sub _ _ := c.showplace_sub ..
  anti := by
    rintro _ _ _ _ le _ ⟨y,hy⟩
    exact ⟨y,hy.mono (fun _ _ => le)⟩
  hit {D} pos _ v hm := by
    let : IsLocalRing (shingle F t D) := (F.pebble_local t D pos).1
    erw [c.showplace_iff _ _ _ _ _ _ pos hm,inv_one,map_one,Profile.Cast.slide_one]
    change _ ↔ v ∈ s.troupe (algebraMap _ (shingle F t D))
    erw [fits (shingle F t D)]
    exact (z.closed.defines.mem _).symm


variable [ChartedAPI R.k]

private lemma restrict_arr {X Y : Space R.k} {G : GD X}
    (f : Y ⟶ X) (hx : Charted X) (hy : Charted Y) (hg : G.Airy) :
    Charted (G.restrict f).arr := by
  let e : (G.restrict f).arr ≅ pb (pb.fst G.src f ≫ G.tgt) f := {
    hom := {
      app a := ⟨(⟨(a.val,a.left),a.edge.src⟩,a.right),a.edge.tgt⟩
      naturality _ _ := rfl
    }
    inv := {
      app p := ⟨p.1.1.1.2,p.1.2,p.1.1.1.1,⟨p.1.1.2,p.2⟩⟩
      naturality _ _ := rfl
    }
    hom_inv_id := rfl
    inv_hom_id := rfl
  }
  exact Charted.of_iso e ((hg.pb f hy).1.pb hy hx _ _)

set_option backward.isDefEq.respectTransparency.types false in
private lemma value {m : c.Chronicle} {A : Ordnance S} {d : A.D.Compass} {n : ℕ+}
    {U : Set A.D.Stone} {X : A.Rig} {u : EStamp X.farm.gd} {w}
    [FpqcSheaf (pit c)] (s : Switch m A d n)
    (h : Stock m d n U X u w) (v : u.Vertical X.farm.param) :
    w.FaceValue v (panel c) := by
  unfold Through.FaceValue Face
  rw [s.supp]
  obtain ⟨ρ,-,rfl⟩ := h.signal
  have le : (1 : ℕ∞) ≤ X.O.level := by
    exact_mod_cast Nat.le_trans (Nat.succ_le_of_lt n.pos)
      ((Nat.le_add_right (n : ℕ) n).trans ρ.medium.high)
  have hx := (s.day X).chart
  have hy := charted_pool (u := u) hx
  obtain ⟨_,F,hf,e⟩ := ρ.showtime (X.M.special.gd.restrictMap (pool X.M u).ι) le hy
    (restrict_arr _ hx hy (s.day X).airy) (fun y => pool_vanish y)
  refine ⟨_,hf,F,fun j => ?_⟩
  obtain ⟨i,rfl⟩ := c.idx.surjective j
  have kw (k) : S.widthPrice (Regalia.kronecker k) = S.widthPart k := by
    classical
    simp [S.widthPrice_eq,Regalia.kronecker,ite_smul]
  erw [X.farm.hrz_eq le,←EPicR.pull_comp,kw]
  have q (L : QC.Line (pit c)) : rest L = L.quiet := rest_eq rfl
  unfold panel
  erw [Equiv.symm_apply_apply,←q]
  exact e i

theorem festival [R.Valid]
    (fpqc : ∀ c : S.Center, FpqcSheaf (c.profile.castSpace c.a R.k)) : API S where
  books c m z s fits := by
    refine ⟨⟨fun _ => Stock m⟩, fun _ _ v _ d' _ _ h _ _ _ hw => Stock.relabel hw v d' h, ?_⟩
    intro A d n trade usable epoch keyed listed tells
    let sw : Switch m A d n := ⟨trade,usable,epoch,power keyed d c.i,listed,tells⟩
    let : FpqcSheaf (pit c) := fpqc c
    exact ⟨{
      issue := sw.issue
      priced hw := ⟨_,Stock.price hw⟩
      up a hw := ⟨_,_,sw.up a (along a) hw,fun _ _ _ _ _ _ _ _ => rfl⟩
      agree hw hz _ _ := sw.agrees hw hz
      union hw hz h := ⟨_,sw.union hw hz h⟩
      face := value sw
    },fun _ _ _ _ hw _ C _ active t h y _ _ =>
      sw.billing (residence C t h fits) hw active y⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
