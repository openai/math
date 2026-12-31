module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Camp
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef.Sampan

/-!
# Sparse lease comparison

Given leases at clipped seeds and literally retaken packets, on
the flat years and on rows, we use the leases themselves to see the
landings are clip vertices. Anchor the lease invoices there. Then,
assuming the ticks for the leases are hot, we have a solution of
the mooring problem (`Camp.clearsY`, `Camp.clearsX`).
This also directly yields the Sampan law.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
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

-- Through defeq seams across both axes.
set_option backward.isDefEq.lazyProjDelta false

variable {π h}
variable (l : Aglet I)

structure CoinX (l : Aglet I) (v : h.seed) (w : h.tY.Packet)
    (σ : Tide.Strait t) (r : Recipe U (x.lamp m) M) (Ω : M) where
  row : Row M h.X.Obj
  lease : (h.cart σ r Ω l).LeaseX v w row

variable (v : Nut π h) (u : h.tX.Packet) (w : h.tY.Packet)

structure NetY where
  dry : Coin l (nut v) u σ r Ω
  ok : L → Prop
  large : ∀ᶠ i in W.f, ok i
  shell i : ok i → Shell v i
  lasts i : ok i → Lasts π u i
  wet i (a : ok i) : Coin (replay π l i) (nuts v i (shell i a))
    (retick u i (lasts i a)) σ (rs i) Ω

structure NetX where
  dry : CoinX l (nut v) w σ r Ω
  ok : L → Prop
  large : ∀ᶠ i in W.f, ok i
  shell i : ok i → Shell v i
  lasts i : ok i → Lasts π w i
  wet i (a : ok i) : CoinX (replay π l i) (nuts v i (shell i a))
    (retick w i (lasts i a)) σ (rs i) Ω

variable {σ r rs Ω l v u w}

namespace NetY

variable (n : NetY σ r rs Ω l v u)

abbrev clip : (h.ey.clips π t.fy m).Clip :=
  ⟨_,n.dry.lease.here, fun _ => l.width, n.large.mono fun i a => (n.wet i a).lease.here⟩

abbrev site : (cgraph h.ey π t.fy m).Obj := (n.clip,0)

abbrev invoice :
    Invoice M ((gen h.ey U t.fy m).obj ((flap h.ey π t.fy m).obj n.site)) :=
  ⟨n.dry.row,n.dry.lease.iso⟩

abbrev retaking : Retaking M n.site where
  ok := n.ok
  large := n.large
  lift i a := (n.wet i a).lease.here
  row i a := ⟨(n.wet i a).row,(n.wet i a).lease.iso⟩

end NetY

namespace NetX

variable (n : NetX σ r rs Ω l v w)

abbrev clip : (h.ex.clips π t.fx m).Clip :=
  ⟨_,n.dry.lease.here, v.width, n.large.mono fun i a => (n.wet i a).lease.here⟩

abbrev site : (cgraph h.ex π t.fx m).Obj := (n.clip,0)

abbrev invoice :
    Invoice M ((gen h.ex U t.fx m).obj ((flap h.ex π t.fx m).obj n.site)) :=
  ⟨n.dry.row,n.dry.lease.iso⟩

abbrev retaking : Retaking M n.site where
  ok := n.ok
  large := n.large
  lift i a := (n.wet i a).lease.here
  row i a := ⟨(n.wet i a).row,(n.wet i a).lease.iso⟩

end NetX

variable (c : Camp π h σ r rs Ω) (g : Spring π h l)
include g

omit g in
theorem Mirror.lasts_eventually
    {F : Face} {q : Tracer x π m} {d : Ink x π m}
    (M : Mirror F q d) z :
    ∀ᶠ i in W.f, Lasts π (M.tick z) i :=
  M.large.mono (M.lasts z)

theorem Camp.clearsY (n : NetY σ r rs Ω l v u) (hu : (h.cart σ r Ω l).HotX (nut v) u) :
    c.my.Clears n.invoice n.retaking := by
  apply c.my.clears (c.fatY g hu n.dry.lease)
  filter_upwards [c.market.highY l g] with z hz
  have hw := hz _ (c.my.label z)
  have paid := c.market.paid _ _ _ _ g hu hw
    (n.large.mono n.lasts) (c.my.lasts_eventually z)
  exact c.my.sampled (n.dry.lease.earns _ hw)
    (.of_forall fun i a e => (n.wet i a).lease.earns (retick _ i e) hw) paid

theorem Camp.clearsX (n : NetX σ r rs Ω l v w) (hw : (h.cart σ r Ω l).HotY w) :
    c.mx.Clears n.invoice n.retaking := by
  apply c.mx.clears (c.fatX g hw n.dry.lease)
  filter_upwards [c.market.highX l (nut v) g] with z hz
  have hu := hz _ (c.mx.label z)
  have paid := c.market.paid _ _ _ _ g hu hw
    (c.mx.lasts_eventually z) (n.large.mono n.lasts)
  exact c.mx.sampled (n.dry.lease.earns _ hu)
    ((c.market.steady _ _ _ g hu).mono fun i hs a e =>
      (n.wet i a).lease.earns _ (hs (n.shell i a) e)) paid

omit g

theorem Camp.crossed {a : h.seed} (wash : Washed π l a u) (dry : Coin l a u σ r Ω)
    (wet : ∀ i, Coin (replay π l i) (wash.seedAt i) (wash.packet i) σ (rs i) Ω)
    (moon : h.Moon l) (hu : (h.cart σ r Ω l).HotX a u) :
    Crossed wash dry wet c.my.river := by
  let v : Nut π h :=
    ⟨_,a.grown,fun _ => a.grain.width,.of_forall wash.seed⟩
  let n : NetY σ r rs Ω l v u :=
    ⟨dry,fun _ => True, .of_forall fun _ => trivial, fun i _ => wash.seed i,
      fun i _ => wash.pkt i, fun i _ => wet i⟩
  obtain ⟨m,h⟩ := c.clearsY ⟨moon,.of_forall wash.moon⟩ n hu
  refine ⟨m,fun μ => ?_⟩
  obtain ⟨f,hf⟩ := h μ
  exact ⟨⟨f.rod,f.eq⟩, hf.mono fun _ t _ => t trivial⟩

omit [Serre.Available] in
theorem sampan [CampLaw] : Sampan where
  carry b := by
    obtain ⟨c⟩ := CampLaw.camp b
    exact ⟨c.my.river, fun _ _ _ => c.crossed⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
