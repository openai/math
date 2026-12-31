module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Venue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Anchor
import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Bridge.Arm

/-!
# Angular synthesis core and final resizing
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular

open _root_.Filter Tiles

@[expose] def Mesh (c : Tempo) : Prop := ∃ y : YKit c.r, MeshOK y c.d c.L

/-- Synthesis goal on a mesh at fixed tempo. -/
structure Engine : Prop where
  deep {K : Sky} {S : Static} {F : Surface K S} {C : Climate S} {c} {f : Frame c K}
      (hs : Setup F C f) (h : Mesh c) : f.Deep F C
  pack {M : Mission} (L : Stage M) {d m : ℕ} {T : ℝ}
      (hs : Setup L.F L.C (Frame.tiles L d m T)) (h : Mesh ⟨d,M.r,m,T⟩)
      (hp : ∀ p, M.good p → L.K.good p) :
    L.PackKit (Tempo.k ⟨d,M.r,m,T⟩) T

variable [CMGeometry]

private lemma large {d r m : ℕ} (hm : 10^30 ≤ m)
    (hd : 0 < d) (hd' : d ≤ m) (hr : r ≤ m) :
    ∀ᶠ T in atTop, Tempo.Big ⟨d,r,m,T⟩ ∧ Mesh ⟨d,r,m,T⟩ := by
  obtain ⟨l,hl⟩ := eventually_atTop.mp (CMGeometry.mesh r d)
  filter_upwards [eventually_ge_atTop l, eventually_ge_atTop ((m:ℝ)^2000000)]
    with T h1 h2
  have hc : Tempo.Big ⟨d,r,m,T⟩ :=
    ⟨show 10^30 ≤ (m:ℝ) by exact_mod_cast hm,hd,hd',hr,h2⟩
  exact ⟨hc,hl _ (h1.trans hc.L_top)⟩

lemma Engine.gateway [Anchor] (e : Engine) : Gateway where
  tiles M d m hm hd hd' hr := by
    have : 0 < m := (by norm_num : 0 < 10^30).trans_le hm
    refine ⟨m ^ 1000000,pow_pos this _,?_⟩
    filter_upwards [large hm hd hd' hr] with T h
    intro L hr hp hg
    have hs : Setup L.F L.C (Frame.tiles L d m T) := ⟨h.1,hr,hg⟩
    rw [show m ^ 1000000 = Tempo.k ⟨d,M.r,m,T⟩ by simp only [Tempo.k]]
    exact ⟨Frame.Deep.tiles hs (e.deep hs h.2), e.pack L hs h.2 hp⟩
  arm d r m hm hd hd' hr := by
    obtain ⟨a,ha⟩ := Anchor.reduce (m^1000000) r
    have : 0 < a := Nat.zero_le _ |>.trans_lt ha.larger
    refine ⟨1000*a,by positivity,?_⟩
    have ht : Tendsto (fun t : ℝ ↦ 4*t) atTop atTop :=
      tendsto_id.const_mul_atTop (by norm_num)
    filter_upwards [ht.eventually (large hm hd hd' hr)] with T h
    intro K S F C α β hr f hf aim hg
    have hs (i) : Setup F C (f i) := ⟨h.1,hr,hg i⟩
    rw [show m ^ 1000000 = Tempo.k ⟨d,r,m,4*T⟩ by simp only [Tempo.k]] at ha
    exact Bridge.arm hf hs rfl ha aim fun i ↦ e.deep (hs i) h.2

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
