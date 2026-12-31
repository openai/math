module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Approx
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Glow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Scoop
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Hasse

/-!
# Spending a single PEff reserve
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke

open LinearAlgebra.Langlands

open _root_.CategoryTheory AG Space GD
variable {R : Roster} {S : Shape R} {D : Setting R}
variable {A : Ordnance S}
open Filter Ordnance

abbrev spool {O : Layer S} (r : Reading D O) (Z : Special O) : Film D S :=
  ⟨O,r,Z⟩

variable {X Y : A.Rig} {J : EPicR X.farm.special.gd}

lemma descend (g : A.Armed) (a : X.Arrow Y) (ok : Lifeline a) {s}
    (up : Y.Smolders (ptMap a.special.map ⁻¹' s) (collect a.special J)) :
    X.Smolders s J := by
  intro K k
  filter_upwards [up (collect a.special K) (by rw [← map_sub]; exact ok _ k),
    eventually_ge_atTop Y] with T h l c p hp
  obtain ⟨b⟩ := l
  have e := g.policy.uniq c.move (a.trans b).move
  rw [Rig.Arrow.transplant_trans] at e
  rw [e] at hp ⊢
  change EPicR.pull (b.transplant.map.trans a.transplant.map) K ∈ _
  rw [EPicR.pull_comp]
  apply h
  change ptMap (b.transplant.sp ≫ a.special.map) p ∈ s at hp
  rwa [Set.mem_preimage, ← ptMap_comp]

lemma valid [ScanAPI R] [ChartedAPI R.k] (X : A.Rig) : X.farm.special.Valid :=
  valid_special (ScanAPI.sp X.nice.layer).chart X.nice.toValid

variable [ScreenAPI R] [ScanAPI R] [ChartedAPI R.k] [CourtyardAPI R.k] [PDAPI R.k]
variable {Z : Special X.O} (g : A.Armed) (z : Z.Valid)
  (a : Special.Map (.refl _) Z X.farm.special)
include g z

lemma spend {v} (p : Z.gd.PEff v)
    (adds : ∀ ε : ℝ, 0 < ε → Glows (spool X.r Z) (collect a J + ε • v)) :
    X.Smolders (Set.range (ptMap a.map)) J := by
  intro K k
  have ox := (ScanAPI.sp X.nice.layer).chart
  have d : X.farm.Day _ := g.policy.day X
  obtain ⟨L,l⟩ := d.tiled
  obtain ⟨r,-,reserve⟩ := PDAPI.uniform (d.airy.tileBase d.chart) z.charted (cart a)
    (proper a ox z (valid X)).universallyClosed l p
  obtain ⟨ε,he,balance⟩ := PointedCone.mem_algInterior_iff.mp k (-(r • L))
  obtain ⟨U,hu,M⟩ := adds ε he
  obtain ⟨T,t,-⟩ := g.above_screen hu 0
  filter_upwards [eventually_ge_atTop T] with Y high b y s
  have d' : Y.farm.Day _ := g.policy.day Y
  let e := east a b.special
  let w := west a b.special
  have sq := square a b.special
  have c := valid_cross a b.special ox z (valid Y) (valid X)
  have pay := M (spool Y.r _) (t.trans (Rig.screen_le high)) c.charted ⟨_,b.reads,w⟩
  have co := PDAPI.pb w.gdMap z.charted c.charted sq (reserve _ s)
  have base := (cross a b.special).act.fresh.tileBase c.charted
  have together := PDAPI.add base (co.smul he.le) pay
  rw [smul_neg, ← sub_eq_add_neg, sub_sub] at balance
  rw [← sub_add_cancel K (J + ε • r • L), map_add]
  refine add_mem (mem_weak_iff.mp (weak_pull b.transplant.map balance) _) ?_
  apply PDAPI.norm (F := e.gdMap) (d'.airy.tileBase d'.chart) d'.airy (cart e)
    (proper e (ScanAPI.sp Y.nice.layer).chart c (valid Y)).universallyClosed d'.tiled
  have bill : collect e (collect b.special (J + ε • r • L)) =
      ε • collect w (collect a (r • L) - v) + collect w (collect a J + ε • v) := by
    rw [← cross_class, ← map_smul, ← map_add, smul_sub, ← map_smul]
    congr 1
    rw [map_add]
    abel
  convert together using 1
  exact bill

lemma bank (body : A.Body)
    (h : Approx {v | Glows (spool X.r Z) v} (collect a J)) :
    X.Smolders (Set.range (ptMap a.map)) J := by
  obtain ⟨v,⟨U,hu,hv⟩,adds⟩ :=
    h.ray (fun _ a _ b => Glows.add a b) (fun _ a _ b => Glows.smul a b)
  obtain ⟨Y,b,ok,high⟩ := raise body X hu
  have c := valid_cross a b.special (ScanAPI.sp X.nice.layer).chart z (valid Y) (valid X)
  let w : Walk (spool X.r Z) (spool Y.r (cross a b.special)) := ⟨_,b.reads,west a b.special⟩
  apply descend g b ok
  rw [← east_range]
  apply spend g c _ (hv _ high c.charted w)
  intro ε p
  rw [← cross_class]
  simpa only [map_add,map_smul] using Glows.pull (adds ε p) w

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke
