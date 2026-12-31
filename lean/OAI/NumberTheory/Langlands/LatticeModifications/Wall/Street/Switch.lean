module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Plant
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Priced
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Grid
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.TuneIn
import OAI.NumberTheory.Langlands.Substrate

@[expose] public section
noncomputable section
open CategoryTheory

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
open AG Space Shape
variable {R : Roster} {S : Shape R}

open Clip
variable {c : S.Center} {m : c.Chronicle} {A : Ordnance S}
    {d : A.D.Compass} {n : ℕ+} {U : Set A.D.Stone} {X : A.Rig}
    {u : EStamp X.farm.gd}

structure Switch (m : c.Chronicle) (A : Ordnance S) (d : A.D.Compass) (n : ℕ+) where
  trade : m.market.Trade A () n
  usable : A.Usable
  epoch : A.Epoch
  power : Power A c.i d.aim
  listed : m.Listed A.T n
  tells : (m.latch _ _ listed).Tells

namespace Switch
variable (s : Switch m A d n)
include s

lemma day (X : A.Rig) : X.farm.Day S.dim := s.epoch.body.day X.cell

lemma supp (v : u.Vertical X.farm.param) :
    X.farm.supp v.imprint = belt X.M u :=
  (s.day X).supp_imprint _

variable (v : u.Vertical X.farm.param) (h : m.market.Prices () n U X v.imprint)
include h

lemma lit {Y : Space R.k} (f : Y ⟶ X.M.special.space)
    (hf : ∀ y, ptMap f y ∈ belt X.M u) :
    Lit X.r (f ≫ X.M.special.map) := by
  obtain ⟨a,-,q,t,r,-,e⟩ := h
  intro y
  have hy := hf (ratPt y)
  rw [← s.supp v,← e, ptMap_ratPt] at hy
  let L := m.latch _ _ a
  obtain ⟨z,hz,-⟩ := L.over_face s.epoch.body
    (Center.Latch.supp_fee_subset s.epoch.body r hy)
  obtain ⟨b,l,hb,hp⟩ := L.white_exists X.r z
  exact ⟨b,l,hb,hp.trans hz⟩

lemma lit_pool : Lit X.r (scan X.M u) :=
  s.lit v h _ (pool_ι X u)

lemma hue : Hue U X u := by
  intro y hy b l white p
  obtain ⟨a,-,q,t,r,cost,e⟩ := h
  rw [← s.supp v,← e] at hy
  exact (cost.test_fee s.epoch.body r
    (Center.Latch.supp_fee_subset s.epoch.body r hy) white p).mp hy

lemma stock [ChartedAPI R.k] (live : Live c d n X u) :
    ∃ w, Stock m d n U X u w := by
  obtain ⟨g,hg⟩ := live (charted_pool (s.day X).chart) _ (pool_ι X u)
  have med := medium_priced s.tells s.usable.solid (s.day X) v
    ((m.prices _ s.listed ..).mp h)
  obtain ⟨ρ,hρ⟩ := tune_in (s.day X).chart ((s.day X).airy.arr (s.day X).chart).1
    med hg (s.lit_pool v h)
  exact ⟨_,v,h,s.hue v h, live, ρ, hρ, rfl⟩

end Switch

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
