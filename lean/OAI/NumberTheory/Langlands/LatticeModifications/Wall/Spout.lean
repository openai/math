module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Store.Vault

/-!
# One radius per coast

Transport the spigot using that badges over one coast have equal shade.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open Filter AG Space

variable {R : Roster} {S : Shape R} {A : Ordnance S}


open _root_.CategoryTheory

namespace Watermark
lemma move_spot {X Y : Space R.k} (f : X ⟶ Y) (x : X R.home) :
    ptMap f (Axle.spot x) = Axle.spot (f.app x) := by
  rw [Axle.spot,← bpt_comp,Category.assoc,ofPoint_comp]
  rfl
end Watermark

variable {b c : Badge S R.home}

open Watermark

private lemma shade_sub (h : b.coast = c.coast) (l : ℕ) :
    c.shade l ⊆ b.shade l := by
  obtain ⟨a,ha,rfl⟩ := Badge.exists_act h
  let G := S.gd l
  apply GD.hull_min _ (G.isClosed_hull _) (G.stable_hull _)
  rintro _ rfl
  let x : G.arr R.home := ⟨b.low l, _, ha.lower le_top⟩
  have k := G.stable_hull {Axle.spot (b.low l)} (Axle.spot x)
  rw [move_spot,move_spot] at k
  rw [Badge.low_act]
  exact k.mp (G.subset_hull rfl)

lemma Badge.shade_same_coast (h : b.coast = c.coast) (l : ℕ) :
    b.shade l = c.shade l := (shade_sub h.symm l).antisymm (shade_sub h l)

namespace Ordnance.Rig
variable {X : A.Rig}

lemma Drip.sibling {d} (h : X.Drip b d) (e : b.coast = c.coast) :
    X.Drip c d where
  weak p := by
    rw [arborSp,Badge.shade_same_coast e.symm]
    exact h.weak p
  vanish v := by
    rw [arbor,Badge.shade_same_coast e.symm]
    exact h.vanish v

lemma Spigot.sibling {r} (h : X.Spigot b r) (e : b.coast = c.coast) :
    X.Spigot c r where
  reflect act v := by
    rw [arbor,Badge.shade_same_coast e.symm]
    exact h.reflect act v
  zone act d hd := by
    rw [← e]
    exact h.zone act d (hd.sibling e.symm)

end Ordnance.Rig

namespace Watermark
open Ordnance

variable [AnchorAPI R.k] [AxleLaw S] [ScreenAPI R] [PlateauAPI R]

lemma Store.Keeps.spigot {s : Store S} {r}
    (h : s.Keeps b r) (sp : Springboard S) (ha : A.Armed) :
    ∀ᶠ X : A.Rig in atTop, X.Spigot b r := by
  filter_upwards [ha.tendsto_level_watermark.eventually (Rig.eventually_situ b), h.pours ha]
  rintro X hx ⟨d,ap,⟨t⟩⟩
  exact Rig.Raindrops.spigot (Rig.Situ.raindrops (hx X rfl)) ha fun act =>
    ⟨d,ap,t.vanish h.ready,t.read sp h.ready act⟩

variable [BuildAPI R] [ArmAPI R] [PlumbAxleLaw S]

lemma spigot (b : Badge S R.home) (k : Keys S) (sp : Springboard S)
    (tall : Tall S) (re : Store.Reusable S) :
    ∃ r : ℝ, 0 < r ∧ ∀ {A : Ordnance S}, A.Armed → ∀ᶠ X : A.Rig in atTop, X.Spigot b r := by
  by_cases h : Nonempty (Setting R) ∧ Wakes R
  · obtain ⟨⟨D⟩,hw⟩ := h
    obtain ⟨_,_,_,_,q⟩ := (Store.keeps k sp tall re D hw b).exists
    exact ⟨_,q.pos,q.spigot sp⟩
  exact ⟨1,one_pos,fun {A} _ => Eventually.of_forall fun _ =>
    ⟨fun act => (h ⟨⟨A.D⟩, wakes act⟩).elim, fun act => (h ⟨⟨A.D⟩, wakes act⟩).elim⟩⟩

lemma pump (k : Keys S) (sp : Springboard S)
    (tall : Tall S) (re : Store.Reusable S) : PumpAPI S where
  spigot y := by
    obtain ⟨b,rfl⟩ := Badge.coast_surjective y
    obtain ⟨r,p,h⟩ := spigot b k sp tall re
    exact ⟨r,p,fun ha _ e => (h ha).mono fun _ i => i.sibling e.symm⟩
  pumped ha _ hg hv := (ha.pumped_plus tall hg hv).mono fun _ => Exists.imp fun _ h => h.1

end Watermark

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
