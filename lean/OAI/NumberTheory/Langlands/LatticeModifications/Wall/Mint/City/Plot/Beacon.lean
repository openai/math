module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Plot.Spark
public import OAI.NumberTheory.Langlands.AG.Dormant.EngineAPI.Engine
public import OAI.NumberTheory.Langlands.AG.Dormant.Spray

/-! # A cheap solution on a strip -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Plot
open _root_.CategoryTheory AG Space Counter Battalion

open Dormant

universe u
variable {R : Roster} {S : Shape R} {σ : Type} {A : Type} [Preorder A] {T : Node.Tower R.k A}
  [Finite σ]
  {C : City.{u} S σ T} [C.Wealthy] {i j : C.Site}
  {w : Plot i}

def Hit (w : Plot i) (x : (i.spot w.z).K) :=
  ∃ p : w.Post, Chip p.W p.Y (p.base.kPull x)

variable {L : ELine i.Q.gd}

omit [Finite σ] in
lemma post (s : Seed w.meter i L) : Nonempty w.Post :=
  ⟨⟨i,.id i,_,s.reserve⟩⟩

variable [ChartedAPI R.k]

lemma hit (p : w.Post) {x}
    (e : w.dawn.reaches p.now (p.base.kPull x)) : w.Hit x := by
  obtain ⟨q,t,h⟩ := e
  change w.Post at q
  obtain ⟨u,rfl⟩ := via t
  refine ⟨q,?_⟩
  rw [u.base,Node.Map.kPull_trans]; exact h

lemma slim (h : w.z ⊓ i.cap ≤ w.d) : Slim w.lamp := by
  intro (p : w.Post)
  refine ⟨_,p.haze,?_⟩
  intro x hx
  apply h
  exact ⟨p.le (p.Y.mem x), (p.f.strict).ge hx⟩

lemma fat (h : w.z ≤ i.cap) : Fat w.lamp :=
  fun (p : w.Post) => p.base.univ (fun _ _ => h (w.z.mem _))

variable
  [CladAPI R.k] [DressAPI R.k] [EulerAPI R.k] [EngineAPI.{max 1 u} R.k]
  [GD.FloorAPI R.k] [StampAPI] [AmpleAPI]

lemma dark_hit (h : w.z ⊓ i.cap ≤ w.d) (s : Seed w.meter i L) (x) :
    w.Hit x := by
  obtain ⟨p⟩ := post (w:=w) s
  have : Fuel w.lamp := fuel_of Wealthy.haven
  have := EngineAPI.slim w.lamp (slim h)
  exact hit p (spark.all _)

omit [CladAPI R.k] [DressAPI R.k] [EulerAPI R.k] in
lemma ray_hit (h : w.z ≤ i.cap) (s : Seed w.meter i L)
    {X : Space R.k} {M : ELine (GD.discrete X)} {d} {x : pile X}
    (r : Ray.{max 1 u} M d x)
    {f : w.z.space ⟶ X} (g : GD.Map w.z.gd (GD.discrete X) f)
    (e : (L.pull w.z.map).sheaf ≅ (M.pull g).sheaf)
    (a : ptMap f ⁻¹' d ⊆ ptMap w.z.inc ⁻¹' w.d.set) :
    w.Hit (WK.pullG g (fun _ _ => h (w.z.mem _)) x) := by
  have : Fuel w.lamp := fuel_of Wealthy.haven
  have := EngineAPI.fat w.lamp (fat h)
  obtain ⟨p⟩ := post (w:=w) s
  apply hit p
  apply w.dawn.soon
  erw [Node.Map.kPull, ← WK.pullG_trans p.base.map g (u:=Set.univ) _ _ (fat h p.now)]
  refine r spark p.now (fat h p.now) _ ?_ ⟨_,p.haze,?_⟩
  · have b := (s.2.pull p.f.pocket_pays).mono (pocket_le _ _ p.D)
    exact (p.seen b).iso ((EQC.pull p.base.map).mapIso e)
  · intro y m
    rw [Set.mem_preimage,ptMap_comp] at m
    have g := a m
    rw [Set.mem_preimage, ← ptMap_comp] at g
    change ptMap (p.Y.inc ≫ p.f.ref.sp) y ∈ _ at g
    rw [ptMap_comp] at g
    exact g

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Plot
