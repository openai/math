module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Camp
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Wrap
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bare.BareDock
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Settlement
import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Sky
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.SampleBase
import OAI.NumberTheory.Langlands.ArithmeticShtukas.Bear.Settling
import OAI.NumberTheory.Langlands.TrussProducer

/-!
# Activating the sparse prices at a border
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef

open ArithmeticShtukas
open Supply PIT Emission Cuisine Stereo DG _root_.CategoryTheory Seawall Filter Topology

set_option autoImplicit false

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I : Type} {S : Theme I}
variable {x : Years K S} {U : UFrame I} {t : Twin} {m : S.Records}
variable {L : Type} {W : UFrame L} {H : L → Type} {Z : ∀ i, UFrame (H i)}
variable {M : Type} [GeneralizedBooleanAlgebra M]
variable (π : (W.bind Z).Reindex U) (h : Perch x U t.fx t.fy m)
  (p : x.Buttons) (s : ℕ → ℕ) (σ : Tide.Strait t)
  (r : Recipe U (x.lamp m) M)
  (rs : ∀ i, Recipe (Z i) (Tide.rowLamp π x m i) M)
  (Ω : M)

open Stand
variable {π h p s σ r rs Ω} {l : Aglet I}

private lemma high {F : Face} {a : (test x U F m).Packet → Prop}
    (tail : (test x U F m).Tail a) :
    ∀ᶠ z in atTop, ∀ u, (test x U F m).label u = z → a u := by
  obtain ⟨r,hr⟩ := tail
  choose q hq using fun c => exists_rat_gt (r c)
  filter_upwards [eventually_ge_atTop q] with z hz u e
  apply hr
  rw [e]
  intro c
  exact sub_pos.mpr ((hq c).trans_le (Rat.cast_le.mpr (hz c)))

private lemma selling (j : h.Listed p s σ r) (a : h.Moon l) :
    Pane.Market p s σ (h.cart σ r Ω l) :=
  ⟨j.valid,j.toReady,j.sound,a,rfl,rfl⟩

variable [PaneLaw]

private lemma purse (j : h.Listed p s σ r) (a : h.Moon l) {v u w}
    (hx : (h.cart σ r Ω l).HotX v u) (hy : (h.cart σ r Ω l).HotY w) :
    ∃ f, Pane.Purse σ (h.cart σ r Ω l) f v u w := by
  obtain ⟨f,hf,_⟩ := j.live
  exact ⟨f,(PaneLaw.fiscal (selling j a) hf).purse v u w hx hy⟩

set_option backward.isDefEq.lazyProjDelta false -- faster at the interface of many aliases
private theorem market [Bare.Hand] (b : Border π h p s σ r rs Ω)
    (q : Tracer x π m) (d : Ink x π m) :
    Market π h σ r rs Ω q d where
  complete := complete b.listed
  assembled l v u w g hx hy := by
    obtain ⟨_,a⟩ := purse b.listed g.moon hx hy
    exact due_asm b.listed a.wide a.swell
  highX _ v g := high (x := h.ex) ((selling b.listed g.moon).tailX v)
  highY _ g := high (x := h.ey) (selling b.listed g.moon).tailY
  steady l v u _ hx := shell_steady l v u hx
  paid l v u w g hx hy ox oy := by
    have tint : Tints q := fun _ k _ _ hs =>
      Bear.tint_settles q k hs
    obtain ⟨_,a⟩ := purse b.listed g.moon hx hy
    have rows : ∀ᶠ i in W.f,
        σ.Wide (labels l v u w i) ∧
        Approaches (Z i) t.face
          (fun n => Pane.turn (h.cart σ r Ω l) (nut v) u w (π.piece i n))
          (labels l v u w i) := by
      filter_upwards [b.rows,g.rows,shell_steady (rs := rs) l v u hx,v.eligible,ox,oy]
        with i j g h e a c
      obtain ⟨_,p⟩ := purse j g (h e a) (w := retick w i c) hy
      exact ⟨p.wide,p.swell.marked.approaches⟩
    exact Border.paid q d b tint a.swell
      ⟨a.wide,rows.mono fun _ h => h.1,
       Tide.sampleApproaches π a.swell.marked.approaches (rows.mono fun _ h => h.2)⟩
      (rows.mono fun _ h => h.2)

omit [Serre.Available] in
theorem campLaw [Bare.Hand] [MintLaw] [PileLaw] [MirrorLaw] : CampLaw where
  camp {K _ _ I S x U t m L W H Z M _ π h p s σ r rs Ω} b := by
    let q : Tracer x π m := Heart.truss (pigment x m) π
    let := b.ci
    obtain ⟨d⟩ : Nonempty (Ink x π m) := Scale.exists_scale ..
    have cx : h.ex.Choir π p s t.fx m :=
      ⟨b.ci,b.bij,b.listed.valid.gx,b.rows.mono fun _ j => j.valid.gx⟩
    have cy : h.ey.Choir π p s t.fy m :=
      ⟨b.ci,b.bij,b.listed.valid.gy,b.rows.mono fun _ j => j.valid.gy⟩
    obtain ⟨mx⟩ := MirrorLaw.exists_mirror (x := h.ex) q d cx
    obtain ⟨my⟩ := MirrorLaw.exists_mirror (x := h.ey) q d cy
    exact ⟨⟨q,d,mx,my,market b q d⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
