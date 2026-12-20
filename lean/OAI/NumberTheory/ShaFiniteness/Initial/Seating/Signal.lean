module
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Tags
public import OAI.NumberTheory.ShaFiniteness.Initial.Seating.Seated
public import OAI.NumberTheory.EllipticRank.Ambient.Radio.Ration

/-!
# Pruning on Sonar in Palette coordinates

Strengthens Ambient.Radio.Ration's sonar_prune using the selectors.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.EllipticRank.Casting

open OAI.NumberTheory.RankCircuits Square Gate Gems FQ NSA Growth HX ScaleSeq
set_option synthInstance.maxSize 4096
open scoped Performance

namespace Run

set_option allowUnsafeReducibility true in
attribute [local reducible] snapshot sceneOf

open Filter

variable [PrismAPI] (z : Run) [z.toPlayhouse.OffBook]
    {p : HPrime} {o : Obs z.G} (hp : z.cfg.Has p)
    {I : Type} [Nonempty I] [Fintype I] {e : fixed I ⟶ᵢ z.cfg.k.fin p}
    {c : Palette z.H I}

lemma seat_signal [z.Starry] (he : ★(Function.Bijective e))
    (cfit : z.press.toPlant.Fits (z.label z.v p) (z.seatTag hp e) c) (j : I)
    {U : z.H.Zone z.String} {i : z.Bit o}
    (l : U ≤ z.fleet p) (hi : i ∈ₕ U) :
    ∃ y ∈ₕ c.pick {j} U, i - y ∈ₕ c.pick {j}ᶜ U ∧
      ∀ᶠ ω in z.sonar p o, Same z.cfg.sea
        ((z.cfg.prune (z.cfg.placeFlag (seatPoint (e ★(j))))).hit (ω.color i)) (ω.color y) := by
  obtain ⟨x,hx,rfl⟩ := (z.anchor p).lift (l hi)
  let W := (z.flood p z.mast).whereIn z.pull U
  have fwd : W.image z.pull ≤ U := by
    intro o y h
    obtain ⟨a,ha,rfl⟩ := Zone.mem_image.mp h
    exact (Zone.mem_whereIn.mp ha).2
  let m (s : Set I) : z.Mask := ★[τ := z.seatTag hp e](fun v => τ v ∉ s)
  have step (s : Set I) {a} (ha : a ∈ₕ c.pick s W) :
      z.H.act z.pull a ∈ₕ c.pick s U ∧
      ∀ᶠ ω in z.sonar p o, z.morse hp ω.cell ∈ m s →
        ω.color (z.H.act z.pull a) ∈ₗ z.cfg.sea := by
    refine ⟨c.mono s fwd (c.sends s W z.pull (Zone.mem_image.mpr ⟨_,ha,rfl⟩)), ?_⟩
    have g : c.pick s (z.flood p z.mast) = z.hood p (m s) :=
      cfit.veil s z.aboard.listen (m s) (by standardize; intros; rfl)
    have hl : W ≤ z.flood p z.mast := fun {_} _ h => (Zone.mem_whereIn.mp h).1
    exact z.sonar_blind hp (hl (c.pick_le s W ha)) (g.le (c.mono s hl ha))
  have hxw : x ∈ₕ c.pick {j}ᶜ W ⊔ c.pick {j} W := by
    rw [sup_comm,c.split]; exact Zone.mem_whereIn.mpr ⟨hx,hi⟩
  obtain ⟨a,ha,b,hb,rfl⟩ := Zone.mem_sup.mp hxw
  obtain ⟨ha',fa⟩ := step _ ha
  obtain ⟨hb',fb⟩ := step _ hb
  rw [HX.act_add]
  refine ⟨_,hb',by simpa using ha',?_⟩
  filter_upwards [z.sonar_add hp (l (c.pick_le _ _ ha')) (l (c.pick_le _ _ hb')), fa, fb]
    with ω add pa pb
  have eq : ω.cell ∈ z.cfg.placeFlag (seatPoint (e ★(j))) ↔
      z.seatTag hp e (z.morse hp ω.cell) = ★(j) := by
    dstd with hp he
    suffices ∀ v, v = e j ↔ Function.invFun (P.emb hp ∘ e) (P.emb hp v) = j from this _
    rintro v
    obtain ⟨k,rfl⟩ := he.2 v
    have h : Function.invFun (P.emb hp ∘ e) (P.emb hp (e k)) = k :=
      Function.leftInverse_invFun ((P.emb hp).injective.comp he.1) k
    rw [h, he.1.eq_iff]
  by_cases k : ω.cell ∈ z.cfg.placeFlag (seatPoint (e ★(j)))
  · rw [z.cfg.prune_on k]
    apply add.trans
    rw [Same,add_sub_cancel_right]
    rw [eq] at k
    exact pa (by standardize with k; simpa)
  · rw [z.cfg.prune_off k]
    apply Same.symm
    rw [Same,sub_zero]
    rw [eq] at k
    exact pb (by standardize with k; simpa)

end Run
end OAI.NumberTheory.EllipticRank.Casting
