module
public import OAI.NumberTheory.RankCircuits.Crystal.Drizzle
public import OAI.NumberTheory.RankCircuits.Freeze.Seam
import OAI.NumberTheory.RankCircuits.Place.Complete

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Crystal.Port
open NSA

open Growth ScaleSeq Square Igneous Harp

variable {E : EC.Env} {p : HPrime}

open EC Freeze.Keys

@[internal] def RodLabel (E : Env) (w : Hy Z) :=
  ★[J := job E](pr w ∈ E.level J.d)

@[internal] def facet (i : Iris E) (h c : ℕˢ) (w : Hy Z) (m j : ℤˢ) : PointFn E :=
  ★[J := job E, d := bud i](fun x =>
    J.gate h w (m • x.1 + j • d x.2) /
    (J.gate h (m • w) x.1 * (J.gate c (j • w) x.2 *
      J.bow x.2 (j • J.drift i.frob (pr w)))))

variable (i : Iris E) (h c : ℕˢ) (w : Hy Z) (m j : ℤˢ)

lemma cross_facet (a b) : facet i h c w 1 j (ipair a b) =
    (★[J := job E, d := bud i](crossRatio J h c i.frob d j w a b) : (field E).K) := by
  standardize; simp [crossRatio,mul_assoc]

lemma slope_facet (a b) : facet i h c w 0 1 (ipair a b) =
    (★[J := job E, d := bud i](slopeRatio J h c i.frob d w b) : (field E).K) := by
  standardize; simp [slopeRatio]

omit i h c w m j in
private lemma twist [PlaceAPI] {J : Job E} (r : Rain J)
    {h c : ℕ} {w : Z} (m j : ℤ) (hy : pr w ∈ E.level J.d)
    (hh : h ∣ J.d) (hc : c ∣ J.d) :
    r.Tinge (h^2) (pr w) (J.gate h w) ∧
    r.Tinge (h^2) (m • pr w) (J.gate h (m • w)) ∧
    r.Tinge (c^2) (j • (Forecast.freeze r).F (pr w))
      (fun t => J.gate c (j • w) t * J.bow t (j • J.drift (Forecast.eye r).frob (pr w))) := by
  have lab (k : ℤ) : pr (k • w) ∈ E.level J.d := by rw [map_zsmul]; exact (E.level _).zsmul_mem hy _
  refine ⟨r.tinge_gate hy hh, map_zsmul pr m w ▸ r.tinge_gate (lab m) hh, ?_⟩
  have g := (r.tinge_gate (lab j) hc).drift (j • J.drift (Forecast.eye r).frob (pr w))
  rw [map_zsmul, AddSubgroup.coe_zsmul, Job.drift_val _ _ hy, ←smul_add,
    add_sub_cancel] at g
  exact g

omit i w in
private lemma amounts {d e : ℝˢ} (p : HPrime) (q : p.num ≤ brim) (hm : m = 1 ∨ m = 0)
    (hd : 3*(h : ℝˢ)^2 + allowance ≤ d)
    (he : 2*p.num*(j : ℝˢ)^2*(h : ℝˢ)^2 + (c : ℝˢ)^2 + allowance ≤ e)
    (top : e ≤ roof E) :
    ∃ v : ℕˢ, 2*m^2*↑(h^2) + ↑(h^2)+2 ≤ (hnceil d : ℤˢ) ∧
      2*j^2*↑(h^2)+1+2 ≤ (v : ℤˢ) ∧ v < masterN E ^ 2 ∧
      v*p.nat+c^2+flask^110 ≤ hnceil e := by
  rw [show p.num = _ from @Eq.refl ℝˢ p.nat] at q he
  have pp : (1:ℝˢ) ≤ p.nat := p.num_two_le.trans' (by norm_num)
  refine ⟨hnceil (2*(j : ℝˢ)^2*(h : ℝˢ)^2+3), ?_, ?_, ?_, ?_⟩
  · rcases hm with rfl|rfl <;> xrtrop +cash only [hd]
  · xrtrop +cash only
  · xrtrop +cash only [he,pp,top]
  · xrtrop +cash only [he,q]

theorem gate {d e : ℝˢ} (q : i.p.num ≤ brim) (hy : RodLabel E w)
    (hh : h ∣ masterN E) (hc : c ∣ masterN E)
    (hm : m = 1 ∨ m = 0)
    (hd : 3*(h : ℝˢ)^2 + allowance ≤ d)
    (he : 2*i.p.num*(j : ℝˢ)^2*(h : ℝˢ)^2 + (c : ℝˢ)^2 + allowance ≤ e)
    (h₁ : d ≤ roof E) (h₂ : e ≤ roof E) :
    Crafted i (384*sealDepth) d e (facet i h c w m j) := by
  have := placeAPI
  obtain ⟨v,l,r,y,f⟩ := amounts h c m j _ q hm hd he h₂
  have x : hnceil d < masterN E ^ 2 := by xrtrop +cash only [h₁]
  have sp := span E
  have dep := depth_le
  standardize with q hy hh hc l r x y f sp dep
  norm_cast at l r
  rintro a rfl
  obtain ⟨u,b,z⟩ := twist a m j hy hh hc
  have g := (Forecast.freeze a).pair hy (sp _ q) dep u b z l r x y
  exact ⟨g.1,g.2.inflate ⟨le_rfl,f⟩⟩

end OAI.NumberTheory.RankCircuits.Crystal.Port
