module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Watermark.Store.Vault

/-!
Reuse and compare a reference height even if only bounding from below.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open _root_.CategoryTheory Filter AG Space

variable {R : Roster} {S : Shape R}

namespace RibbonFamily

open Layer Ordnance Watermark

variable {A : Ordnance S}
variable [ScreenAPI R] [AxleLaw S] [AnchorAPI R.k] [PlateauAPI R]

lemma spray (sp : Springboard S) (re : Store.Reusable S)
    (s : Store S) (b : Badge S R.home) {r c : ℝ} (hr : 0 < r)
    (set : b.Settled s.l) (n : s.Neutral r)
    {h : Watermark.Gauge S s.l} (hc : s.M.Captures h s.e)
    (support : ∀ (V : ValEnv R.k) (x) (hx), h V ⟨x,hx⟩ ≠ 0 →
      ptMap (plain S s.l).base (V.center x) ∈ b.shade s.l)
    (paid : ∀ {F} {C : Scene S F} {t}, A.Active C t →
      ∀ (a : Reading A.D (plain S s.l)) (y : C.Framed) (i) (x) (hx),
        a.Arrived t y.pilot i x →
        c * (A.reservoirBasin b.coast).stoneHeight y.strings i ≤
          h F.naturalEnv ⟨x,hx⟩)
    (ha : A.Armed) (ha' : (A.withFloor s.l).Armed) :
    ∀ᶠ X : A.Rig in atTop, X.Spigot b (r * c) := by
  obtain ⟨a⟩ := (sp A.D s.l).2
  obtain ⟨_,u⟩ := re s n (A := A.withFloor s.l) le_rfl a
  filter_upwards [Store.climbs ha ha' u,
    ha.tendsto_level_watermark.eventually (Rig.eventually_situ b)]
  rintro X ⟨d,ap,⟨e⟩⟩ g
  apply Rig.Raindrops.spigot_sub (Rig.Situ.raindrops (g X rfl)) (r := r) ha
  intro F C t act
  refine ⟨d,ap,e.vanish_of set hc support,?_⟩
  intro x i
  obtain ⟨q,y,p,hp,rfl,rw,ar⟩ := e.used sp hc act x i
  rw [rw,mul_assoc]
  exact mul_le_mul_of_nonneg_left (paid act q y i p hp ar) hr.le

end RibbonFamily

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
