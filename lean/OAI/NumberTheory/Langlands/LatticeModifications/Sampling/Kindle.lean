module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Wick
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TwoStageExist
import OAI.NumberTheory.Langlands.AG.UniversallyClosed

/-! # Producing foils -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}

private lemma ultra_forall {I J : Type} {f : Filter I} {R : I → J → Prop} {Q : I → J → Prop}
    (h : ∀ (U : UFrame (I × J)), Tendsto Prod.fst U.f f →
      (∀ᶠ a in U.f, R a.1 a.2) → ∀ᶠ a in U.f, Q a.1 a.2) :
    ∀ᶠ i in f, ∀ j, R i j → Q i j := by
  by_contra! bad
  let z : Set (I × J) := {a | R a.1 a.2 ∧ ¬Q a.1 a.2}
  have ne : (comap Prod.fst f ⊓ 𝓟 z).NeBot := by
    apply frequently_iff_neBot.mp
    rintro ⟨s,hs,g⟩
    obtain ⟨i,⟨j,hij⟩,hi⟩ := (bad.and_eventually hs).exists
    exact g (show (i,j) ∈ Prod.fst ⁻¹' s from hi) hij
  let U : UFrame (I × J) := ⟨Ultrafilter.of (comap Prod.fst f ⊓ 𝓟 z)⟩
  have k : U.f ≤ comap Prod.fst f ⊓ 𝓟 z := Ultrafilter.of_le _
  have t : Tendsto Prod.fst U.f f := map_le_iff_le_comap.mpr (k.trans inf_le_left)
  have b : ∀ᶠ a in U.f, a ∈ z := le_principal_iff.mp (k.trans inf_le_right)
  obtain ⟨_,⟨_,n⟩,q⟩ := (b.and (h U t (b.mono fun _ e => e.1))).exists
  exact n q


variable {c : ℝ → Bulb.Relay.Coat (d := d) (ι := S.Wing O.level) F}

private lemma sparkling (w : l.relay.Wears c t)
    (m : Mask l.face.x (ptMap Y.spIncl '' s₀.set)) :
    ∀ᶠ b in 𝓝[<] 1, ∀ᶠ r in 𝓝[>] 0, ∀ x,
      l.relay.OpenWith (c r) t x ∧ l.relay.Retains (c r) x → m.Light b x := by
  suffices e : ∀ᶠ p in (𝓝[<] 1) ×ˢ 𝓝[>] 0, ∀ x,
      l.relay.OpenWith (c p.2) t x ∧ l.relay.Retains (c p.2) x → m.Light p.1 x from
    e.curry
  apply ultra_forall
  intro U tend hx
  obtain ⟨T⟩ := TwoStage.nonempty F U
  have g := (w.chirp T (tendsto_snd.comp tend) Prod.snd (hx.mono fun _ h => h.1)).mp
    (hx.mono fun _ h => h.2)
  obtain ⟨b,hb,e⟩ := (m.seen T Prod.snd).mp g
  filter_upwards [e,((tendsto_fst.comp tend).mono_right nhdsWithin_le_nhds).eventually
    (lt_mem_nhds hb)] with i h hi a ha using (h a ha).trans hi.le

private lemma kindle (w : l.relay.Wears c t)
    (m : Mask l.face.x (ptMap Y.spIncl '' s₀.set)) {b} (hb : b < 1) :
    ∀ᶠ r in 𝓝[>] 0, ∀ x, l.relay.OpenWith (c r) t x ∧ m.Light b x →
      l.relay.Retains (c r) x := by
  apply ultra_forall
  intro U tend hx
  obtain ⟨T⟩ := TwoStage.nonempty F U
  exact (w.chirp T tend Prod.snd (hx.mono fun _ h => h.1)).mpr
    ((m.seen T Prod.snd).mpr ⟨_,hb,hx.mono fun _ h => h.2⟩)


lemma Wick.exists_lit [RetentionAPI] [ChartDimAPI R.k] [UltraCharted R.k]
    (l : Lantern H) (P : Y.Spar) (hx : Charted Y.space)
    (hs : ClosedImm (s₀.inc ≫ Y.spIncl))
    (h : Y.Clings Z s₀) (ht : 0 < -Real.log ‖t‖) :
    ∃ k : Wick l, k.Lit P Z ∧ ∀ᶠ r in 𝓝[>] 0, ∃ c : Foil l F,
      c.toWick = k ∧ c.t = t ∧ c.scale = r ∧ c.Shines := by
  have hc : IsClosed (ptMap Y.spIncl '' s₀.set) := by
    rw [← s₀.range, ← Set.range_comp, ← ptMap_comp']
    exact hs.pt.isClosed_range
  obtain ⟨m⟩ := Mask.exists_mask l.face.toPane hc
  obtain ⟨c,w⟩ := RetentionAPI.issue F l.works t ht
  obtain ⟨b,hb,b0,f,g⟩ := (eventually_mem_nhdsWithin.and (Eventually.and
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds zero_lt_one))
    ((m.catches h).and (sparkling w m)))).exists
  change b < 1 at hb
  have light : Tube (ptMap Y.spIncl '' s₀.set) _ := P.clings_backlight (F := F) hx hs (m.tube hx hb)
  obtain ⟨e,he,be,L⟩ := (eventually_mem_nhdsWithin.and (Eventually.and
    (mem_nhdsWithin_of_mem_nhds (lt_mem_nhds hb)) (m.catches light))).exists
  refine ⟨⟨m,b,e⟩,⟨b0,be.le,m.tube hx he,f,?_⟩,?_⟩
  · rintro x y a ⟨p,h₁,h₂,-⟩ h
    exact L y ⟨p,h₁,x,h₂.symm,h⟩
  filter_upwards [g,w.good,self_mem_nhdsWithin,kindle w m he]
    with r g good hr k
  exact ⟨⟨_,c r,t,r⟩,rfl,rfl,rfl,good,ht,hr,fun _ h j => g _ ⟨h,j⟩,fun _ h j => k _ ⟨h,j⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
