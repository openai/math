module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Switch
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street.Interference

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
    {w : Trace c X u}
    {V : Set A.D.Stone} {Y : A.Rig}

namespace Switch
variable [ChartedAPI R.k] (s : Switch m A d n)
include s

lemma issue (coin : A.D.Coin U) : ∃ X u w, Stock m d n U X u w := by
  obtain ⟨X,e,h⟩ := s.trade.issue coin
  obtain ⟨Y,-,hy⟩ := s.power n 0
  obtain ⟨Z,⟨a⟩,⟨b⟩⟩ := s.epoch.armed.upper X Y
  have hz := hy.up b.reads
  have price := s.trade.up a h
  obtain ⟨u,v,e',-⟩ := priced_medium s.tells s.usable.solid
    ((m.prices _ s.listed ..).mp price)
  rw [← e'] at price
  exact ⟨Z,u,s.stock v price fun _ cy f hf => hz cy _ (s.lit v price f hf)⟩

lemma union {r} {z : Trace c X r} (hu : Stock m d n U X u w)
    (hv : Stock m d n V X r z) (h : Disjoint U V) :
    ∃ t, Stock m d n (U ∪ V) X (u.mul r) t := by
  have cost := s.trade.union hu.price hv.price h
  rw [← EStamp.Vertical.imprint_mul] at cost
  refine s.stock _ cost ?_
  have both : belt X.M (u.mul r) = belt X.M u ∪ belt X.M r := by
    change ((u.mul r).pull X.farm.gdSp).supp = (u.pull X.farm.gdSp).supp ∪ (r.pull X.farm.gdSp).supp
    rw [EStamp.pull_mul,EStamp.mul_supp]
  have apart := s.trade.apart hu.price hv.price h
  rw [s.supp,s.supp] at apart
  unfold Live
  rw [both]
  exact Aura.union hu.live hv.live (EStamp.closed_supp _) (EStamp.closed_supp _)
    apart (by rw [← both]; exact fun _ => s.lit _ cost)

lemma together (a : X.Arrow Y)
    (ha : Along Y.farm.param X.farm.param a.farmMap.map)
    {r} {z : Trace c Y r} (hu : Stock m d n U X u w)
    (hv : Stock m d n V Y r z) :
    z.Agrees (w.pull a.farmMap.gdMap ha) := by
  obtain ⟨ρ,hρ,rfl⟩ := hv.signal
  obtain ⟨σ,hσ,rfl⟩ := hu.signal
  intro _ _ y _ _ p q
  exact interference a.map a.reads (s.day Y).chart (s.day X).chart hρ hσ
    (s.lit_pool _ hv.price) (ha y).symm p (q.push ha)

lemma agrees {r} {z : Trace c X r} (hu : Stock m d n U X u w)
    (hv : Stock m d n V X r z) : w.Agrees z := by
  obtain ⟨ρ,hρ,rfl⟩ := hu.signal
  obtain ⟨σ,hσ,rfl⟩ := hv.signal
  intro _ _ y _ _ p q
  exact interference (.refl _) (.refl _) (s.day X).chart (s.day X).chart hρ hσ
    (s.lit_pool _ hu.price) rfl p q

lemma up (a : X.Arrow Y)
    (ha : Along Y.farm.param X.farm.param a.farmMap.map)
    (hu : Stock m d n U X u w) :
    Stock m d n U Y _ (w.pull a.farmMap.gdMap ha) := by
  have live : Live c d n Y (u.pull a.farmMap.gdMap) := by
    intro _ cy f hf
    obtain ⟨g,hg⟩ := hu.live cy (f ≫ a.special.map) (fun y => by
      erw [ptMap_comp]
      have h := hf y
      change _ ∈ ((u.pull a.farmMap.gdMap).pull Y.farm.gdSp).supp at h
      rw [a.farmMap.pull_stamp_sp,EStamp.pull_supp] at h
      exact h)
    erw [Category.assoc,a.special.over,← Category.assoc] at hg
    exact ⟨g,hg.of_reads a.reads⟩
  obtain ⟨z,hz⟩ := s.stock (U := U)
    (hu.vert.pull a.farmMap.gdMap a.farmMap.away)
    (by rw [EStamp.Vertical.imprint_pull hu.vert]; exact s.trade.up a hu.price) live
  exact Through.ext (s.together a ha hu hz) ▸ hz

end Switch

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Street
