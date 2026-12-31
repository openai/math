module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR.Orbit
import OAI.NumberTheory.Langlands.BandBasic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR

open scoped Ac

variable {G Y V A : Type} {q : G → Y} {C : Ac} [Abel C]

namespace Grain

variable {X X' : Win C}

def descend (g : Grain G X) (q : G → Y) : Grain Y X :=
  fun w J => g w (J.comap q)

variable {s : Site A G} {t : Site A Y} {g : Grain G X} {g' : Grain G X'}
  (hq : Orbit q) (m : s.Match t q)
include hq m

theorem Law.descend [Measured C] {H} (h : g.Law s H) : (g.descend q).Law t H where
  mono hw hu hj hk := h.mono hw hu (Band.comap_mono hj) (m.fits hq hk)
  cap hw hj _ _ ab := by
    rw [← m.n, ← hq.mass_eq]
    exact h.cap hw (m.fits hq hj) ab
  isSub hw hj := h.isSub hw (m.fits hq hj)
  upper hw hj := h.upper hw (m.fits hq hj)
  cover hw hk J eq := h.cover hw (m.fits hq hk) (fun i => (J i).comap q) (by
    rw [← eq]; ext; simp)
  sheet hw J hj hs _ _ ab := by
    have e := h.sheet hw _ (fun i => m.fits hq (hj i)) (m.sheet hs) ab
    simp only [m.n, hq.mass_eq] at e
    exact e
  forward hl hj hJ hK hp _ _ hc := h.forward hl hj (m.fits hq hJ) (m.fits hq hK)
    (m.pair hp) (by rwa [m.ν hq])
  reverse hh hj hl hJ hK hp _ _ _ hc hd := h.reverse hh hj hl (m.fits hq hJ) (m.fits hq hK)
    (m.pair hp) (by rwa [m.ν hq]) (by rwa [hq.right, m.L])

theorem Step.descend {x f} (h : g.Step g' s x f) :
    (g.descend q).Step (g'.descend q) t x f where
  push hw hj := h.push hw (m.fits hq hj)
  onto hz _ _ hw hj := h.onto (by rwa [Site.here, m.addr]) hw (m.fits hq hj)
  reset hp hx _ hw c _ _ ab := by
    have e := h.reset (m.addr.trans hp) hx hw c ab
    rw [Site.period, m.L] at e
    exact e

end Grain

namespace Layer

variable {D : Diagram C V (Option A) G}

def descend (F : Layer D G) (q : G → Y) : Layer D Y where
  g v x := (F.g v x).descend q

variable [Measured C] [Fintype V] [Fintype A]
  {F : Layer D G} {W : World V (Option A) G}
  {s : V → Site A G} {t : V → Site A Y} {rd c : ℝ}

theorem Law.descend (h : F.Law W s rd c)
    (hq : Orbit q) (m : ∀ v, (s v).Match (t v) q) :
    (F.descend q).Law W t rd c := by
  have total_eq : total s = total t := by
    funext a
    simp only [total, fun v => (m v).n]
  have de : degree s = degree t := by funext; rw [degree, degree, total_eq]
  refine ⟨h.valid, fun v => (m v).n.symm.trans (h.same v), ?_,
    fun v _ hx => (h.grain v hx).descend hq (m v),
    fun v _ _ hyx hy => (h.step v hyx hy).descend hq (m v), ?_, ?_⟩
  · exact fun v => ⟨(h.reg v).n_pos.trans_le (m v).n.le, (h.reg v).long.trans (m v).L.le⟩
  · intro x hx a b ab ι _ v w J u hw hj hu
    exact h.translate hx (by rwa [de]) v w _ u hw (fun i => (m _).fits hq (hj i)) hu
  · intro x hx a hd u hu w hw J S M hj
    have r := h.bound hx (a := a) (by rwa [de]) hu hw (hj.comap q)
    rwa [de, total_eq, hq.cost_eq, hq.mass_eq] at r

end Layer
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr.SFR
