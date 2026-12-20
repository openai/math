module
public import OAI.NumberTheory.RankCircuits.Keelson.Breakwater
public import OAI.NumberTheory.RankCircuits.Freeze.Cruise

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

namespace Igneous.HighSeas
open NSA Growth ScaleSeq Crystal.Deck Arena.Pt Archive Dynamo Freeze Harp.Instrument Square Tunnel
set_option linter.unusedSectionVars false

variable [PlaceAPI] [Rails]
variable {z : Archive} [z.Ukulele] [z.Printer] (R : Cruise z)

/-- Raw unsailed Sharp, as a function of clock offsets. -/
def run (c : Clocks) := z.harp.twin z.seed R.h R.C.duet (slide c R.t)

theorem pair_eq (p) : R.pair p = run R (ipair p.a p.b) := by
  simp [Cruise.pair,Cruise.clocks, run, slide]

variable {s : Slot} (l : Low s) {a : Bay}
variable (v : R.Valid a)

include v in
theorem center {c} (h : Temperate c) : Center (slide c R.t) := by
  simp only [Center,slide,ifst_ipair,isnd_ipair]
  trop [v.time,h.1,h.2]

theorem fits_slide {L x c} (hx : Chart L x c) :
    Fits (via L) (slide c R.t) 0 (R.clocks x.panel) x.theta := by
  simpa only [Cruise.clocks,slide,chartClocks,ifst_ipair,isnd_ipair] using hx.fits.slide R.t

def loc (x : Pano3 z) (X : (z.Pool s).Pt) := ∃ m, R.Sailed x m ∧ X = R.look l x m

variable {f : Ramp.Profile} (sky : z.Sky f)
variable (anc : z.harp.Anchor z.seed a) (flat : Flat (run R))

include v sky flat

theorem bow_ui {p q : Pano z} (hp : NS p) (hq : NS q) :
    (R.bow p).UI (R.bow q) := by
  have raw : (R.pair p).UI (R.pair q) := by
    rw [pair_eq,pair_eq]
    exact flat.ui (by simpa [Temperate] using And.intro hp.pan_a.bounded hp.pan_b.bounded)
      (by simpa [Temperate] using And.intro hq.pan_a.bounded hq.pan_b.bounded)
  obtain ⟨x,pass,h,_⟩ :=
    (R.accepts hp).2.pass (R.accepts hq).2 v.ok.retire (hp.pan_c.hdist hq.pan_c)
  have sailed : (R.bow p).UI (z.motion (R.tack q) (R.pair p)) :=
    sky.unison.ui (by simpa using v.ok.retire) (v.node hp)
      (by simpa using pass) h
  refine sailed.trans ⟨fun _ ha hb => ?_,fun _ ha hb => ?_⟩
  · rw [Cruise.bow,Arena.Obj.Iso.tail]
    exact raw.pos ha hb
  · rw [Cruise.bow,Arena.Obj.Iso.tail]
    exact raw.neg ha hb

variable [z.Weld] [z.Airtime]
include anc

theorem law : HarborLaw (run R) f.speed2 (loc R l) where
  row := flat
  weight := by trop [f.normalized]
  near := by rintro x _ ⟨m,h,_⟩; exact h.1
  compare := by
    rintro L x _ c y _ d ⟨m,px,rfl⟩ hx tc ⟨n,py,rfl⟩ hy td
    have h := px.1.ch_panel.pan_c.hdist py.1.ch_panel.pan_c
    obtain ⟨score,pass,_,mk⟩ := px.2.pass py.2 v.ok.retire h
    have z' := mk f
    have through : f.sum score ≼ₐ[Q 120] 1 := by trop [f.normalized]
    have k := sky.seen_sq l anc v.has pass (std true)
      (center R v tc) (center R v td)
      (v.center px.1.ch_panel) (v.center py.1.ch_panel)
      (by trop [px.1.ch_theta.bounded]) (by trop [py.1.ch_theta.bounded])
      (fits_slide R hx) (fits_slide R hy) through
    have e (x : Pano3 z) : x.panel.c = x.c := by standardize; rfl
    rw [e,e] at z'
    change ((R.look l x m).d (R.look l y n)).val^2 =ₐ[_]
      ((run R c).d (run R d)).val^2 + _ at k
    trop only [k,z']

theorem geometry : R.Geometry where
  looks l _ _ _ _ px py := (law R l v sky anc flat).distance ⟨_,px,rfl⟩ ⟨_,py,rfl⟩
  half := by
    rintro s l _ _ _ _ _ _ px py pm rfl
    have h := (law R l v sky anc flat).mid ⟨_,px,rfl⟩ ⟨_,py,rfl⟩ ⟨_,pm,rfl⟩
    xrtrop
  ui := bow_ui R v sky flat
  anti x := by
    rw [pair_eq,pair_eq,HPanel.a_zero,HPanel.b_zero,show (Cruise.polar z).a = -1 by unfold Cruise.polar; standardize; rfl,
      show (Cruise.polar z).b = 1 by unfold Cruise.polar; standardize; rfl]
    exact flat.anti x

end Igneous.HighSeas
end OAI.NumberTheory.RankCircuits
