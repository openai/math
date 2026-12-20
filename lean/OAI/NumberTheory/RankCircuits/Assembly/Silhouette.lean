/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Assembly.Twins
public import OAI.NumberTheory.RankCircuits.Assembly.Pooling
public import OAI.NumberTheory.RankCircuits.Assembly.Cab
public import OAI.NumberTheory.RankCircuits.Square.STA.Fork
public import OAI.NumberTheory.RankCircuits.Tunnel.DeckMass

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Assembly

open NSA Growth HX HX.Obj Square Igneous Freeze VF

variable [PlaceAPI] {z : Archive}

set_option synthInstance.maxSize 4096


variable {s l r : Slot} {c : ℝˢ}

def crack (z : Archive) (hs : s.Good gS) (h : s.Halves c l r) :
    z.main.X s ≃ₕ (z.main.X l ×ₕ z.main.X r) :=
  ⟨_,(z.main.fork (by trop) h).bij⟩

/-- A radially coherent family. -/
structure Silhouette (z : Archive) (A : ∀ s, (z.main.X s).Flag) : Prop where
  legal : Legal A
  halves {s l r : Slot} {c : ℝˢ} (hs : s.Good gS) (hl : l.Good gS) (hr : r.Good gS)
    (h : s.Halves c l r) :
    Flag.Twins gS (crack z hs h) (A s) (A l) (A r)

namespace Silhouette

omit [PlaceAPI]

private theorem mulout {x y : Camp.main.G.R} (hs : s.Good gS)
    (e : x = y / (z.main.X s).volumeUnit) :
    Camp.main.G.res s.mu * x = y := by
  rw [e, ← z.main.volumeUnit_X (by trop)]
  exact mul_div_cancel₀ _ (z.main.X s).volumeUnit_pos.ne'

variable {A B : ∀ s, (z.main.X s).Flag} (x : Silhouette z A) (y : Silhouette z B)
variable {n : ℕˢ} [Nonempty (HFin n)]
include x y

local notation "v" => Camp.main.G.res gS.v


theorem squared (hs : s.Good gS) (hn : gS.Mod n) :
    (A s).nd (B s)^2 =ₐ[v]
      ravg (fun i : HFin n => (A (s.sector i)).nd (B (s.sector i))^2) := by
  have : Testable (HFin n) := by rw [testable_iff_card,hcard_hFin]; trop
  refine Pools.mean (f:=fun s => (A s).nd (B s)^2) ?_
    hn (by trop only) hs (by have hx : Legal A := x.legal; have hy : Legal B := y.legal; legal)
  intro a l r c h _ _ ha hl hr
  rw [mulout ha ((A a).nd_sq _), mulout hl ((A l).nd_sq _), mulout hr ((A r).nd_sq _)]
  exact (x.halves ha hl hr h).squared (y.halves ha hl hr h) (by trop only)


theorem d₁ (hs : s.Good gS) (hn : gS.Mod n) :
    (A s).nd₁ (B s) =ₐ[v]
      ravg (fun i : HFin n => (A (s.sector i)).nd₁ (B (s.sector i))) := by
  have : Testable (HFin n) := by rw [testable_iff_card,hcard_hFin]; trop
  refine Pools.mean (f:=fun s => (A s).nd₁ (B s)) ?_
    hn (by trop only) hs (by have hx : Legal A := x.legal; have hy : Legal B := y.legal; legal)
  intro a l r c h _ _ ha hl hr
  rw [mulout ha ((A a).nd₁_eq _), mulout hl ((A l).nd₁_eq _), mulout hr ((A r).nd₁_eq _)]
  exact (x.halves ha hl hr h).taxicab (y.halves ha hl hr h)


theorem tail_sq (hs : s.Good gS) (hn : gS.Mod n)
    (u : Camp.main.G.R) (m : gS.Mod u.val) :
    (A s).ntail (B s) u^2 =ₐ[v]
      ravg (fun i : HFin n => (A (s.sector i)).ntail (B (s.sector i)) u^2) := by
  have : Testable (HFin n) := by rw [testable_iff_card,hcard_hFin]; trop
  refine Pools.mean (f:=fun s => (A s).ntail (B s) u^2) ?_
    hn (by trop only) hs (by have hx : Legal A := x.legal; have hy : Legal B := y.legal; legal)
  intro a l r c h _ _ ha hl hr
  rw [mulout ha ((A a).ntail_sq _ _), mulout hl ((A l).ntail_sq _ _), mulout hr ((A r).ntail_sq _ _)]
  exact (x.halves ha hl hr h).tails (y.halves ha hl hr h) (by trop only) _ m


omit y in
theorem move {f : ∀ s, (z.main.X s).Aut} (leg : Legal f)
    (across : ∀ {s t}, Slot.Good gS s → Slot.Good gS t → t ≤ s →
      (z.main.res s t).comp (f s).hom = (f t).comp (z.main.res s t)) :
    Silhouette z (fun s => f s • A s) where
  legal := by have hx : Legal A := x.legal; legal
  halves hs hl hr h := by
    refine (x.halves hs hl hr h).move ?_
    simp only [crack]
    ext a
    simpa using And.intro (Hom.congr (across hs hl h.left) a) (Hom.congr (across hs hr h.right) a)

end Silhouette


section
omit [PlaceAPI]

theorem mu_halves (h : s.Halves c l r) : l.mu + r.mu = s.mu := by
  have e (a : Slot) : a.mu = a.t * (hlog a.b - hlog a.a) := by
    standardize; rw [Band.ell_eq]
  rw [e,e,e,h.la,h.lb,h.lt,h.ra,h.rb,h.rt]
  ring

private theorem midPrecision {u v : Camp.main.G.R} (e : u =ₐ[Camp.main.G.res pin.v] v) :
    u =ₐ[Camp.main.G.res gS.v] v := by rtrop

private theorem span {u v : Camp.main.G.R} (hl : l.Good gS)
    (e : u / Camp.main.G.res l.mu =ₐ[Camp.main.G.res pin.v] v) :
    u =ₐ[Camp.main.G.res gS.v] v * Camp.main.G.res l.mu := by
  have a := (midPrecision e).mul_right
    (show Camp.main.G.res l.mu ≼ₐ[Camp.main.G.res gS.v] 1 by rtrop only [hl])
  rwa [div_mul_cancel₀ _ (by rtrop only [hl])] at a

end

theorem silhouette_of_dawn {o : Output z} (d : Dawn o) : Silhouette z o.Y := by
  refine ⟨o.legalY,?_⟩
  intro s l r c hs hl hr h
  have m (u) : (o.Y u).Fits gS := (d.boxY u).fits (by trop only)
  have js : s.Good pin := by trop only [hs]
  have jl : l.Good pin := by trop only [hl]
  have jr : r.Good pin := by trop only [hr]
  apply Flag.Twins.forge (by trop only) (m _) (m _) (m _)
  · intro t
    rw [Iso.cut_move,Flag.cut_prod, ← d.res js jl h.left, ← d.res js jr h.right]
    simp only [crack]
    rw [Hom.image_le]
    intro _ x a
    rw [Hom.mem_preimage,Hom.pair_apply,Sub.mem_prod, Hom.mem_image, Hom.mem_image]
    exact ⟨⟨x,a,by simp⟩,⟨x,a,by simp⟩⟩

  · intro t
    have w := ((span hl (d.length jl js t)).add (span hr (d.length jr js t))).symm
    rwa [← mul_add, ← Scale.res_add (by trop only [hl]) (by trop only [hr]),
      mu_halves h,div_mul_cancel₀ _ (by rtrop only [hs])] at w

theorem Cab.silhouette_lamp (F : Cab z) {p : HParam} (hp : NS p) :
    Silhouette z (fun s => F.lamp s p) :=
  silhouette_of_dawn (F.dawn_ret hp)
