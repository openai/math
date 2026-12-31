module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Prism
public import OAI.NumberTheory.Langlands.LatticeModifications.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.DayLaw
import OAI.NumberTheory.Langlands.QuotesUtil
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone

/-!
# Ruler feeding to receipts

On bare years, if a paid ruler (with left stamp) feeds the bare
venue at a horizontal stencil, extract a full horizontal receipt,
by realizing the seed values via the raw matrix.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Rees Teller Wall Emission

set_option autoImplicit false

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {r : Roster} {S : Wall.Shape r}
  {x : Years K T} {U : UFrame I} {F : Face} {m : T.Records}
  {p : x.Wide} {Q : Counter S F}
  {D : Deposit (m.station U F) (x.wide p m) Q}
  {b : x.Buttons} {j : ℕ → ℕ} {H : F → ℚ}

open DG _root_.CategoryTheory Lab
variable [Serre.Available.{0}] {w : Kiosk (x.machine m)}

variable {σ : Type} {d : σ → ℕ}
  {a : Ruler (x.machine m) Q.Yaw (Probe.Line ℚ d)}

abbrev axisRoad (H : F → ℚ) (r : a.Runs D.layer) : Road (pod D H) σ :=
  ⟨_, a.pipe _ r⟩

omit [Serre.Available] in
theorem road_good [Finite σ] {s : Stencil σ Q.ι}
    (k : a.Calibrated D.layer s) (yaw : ∀ t, (a.tag t).yaw = 0) :
    (axisRoad H k.toRuns).Good :=
  ⟨k.add, fun q i _ h => k.koszul q i h, yaw, fun t => k.rank t.level⟩

open Shuttle

abbrev yardGraph (x : Years K T) (U : UFrame I) (F : Face) (m : T.Records) :=
  (x.garden U F m).grove.graph

abbrev rawRow {C : DGCat} (g : Enh (cpx (x.raw U F m)) C) :
    (yardGraph x U F m).Rep C.Obj :=
  (caught (x.garden U F m) (x.viewer m)).post (cpx.ι _ ⋙ g.h)

variable (D w a)

abbrev rowRoll :=
  ((Abacus.mk w.left a).roll D.paint.bill).pre (Graph.row _ _ (0 : Q.Yaw))

variable {D w a}

omit [Serre.Available] in
lemma white_ne_zero {F : Face} {x} (h : F.HasOneSlot) (u : F.White x) : x ≠ 0 := by
  rintro rfl
  obtain ⟨r,e⟩ := h
  obtain ⟨_,p⟩ := u.positive r (by simp [e])
  exact lt_irrefl _ p

lemma live_post (h : D.Fits b j)
    (yaw : ∀ t, (a.tag t).yaw = 0)
    (r : a.Runs D.layer) (s : x.raw U F m) (t)
    (p : (axisRoad H r).opened (seat x U F m w) s t) :
    (rowRoll D w a).live (index s) t := by
  change Q.ledger.live _ (0 + 0 + (a.tag t).yaw)
  rw [yaw, zero_add, zero_add]
  refine h.healthy.live_hor p.supports p.nonneg ?_
  apply white_ne_zero h.one p

variable {N : Mint (D.office.reader U).heart}
  {g : Enh (cpx (x.raw U F m)) (N.metal.probe d)}

set_option backward.isDefEq.lazyProjDelta false in
lemma receipt_of_frame
    (h : D.Fits b j) (hinge : Hinged (x.garden U F m) (x.viewer m))
    (yaw : ∀ t, (a.tag t).yaw = 0) (r : a.Runs D.layer)
    (z : (N.metal.portrait d).Draws ((rowRoll D w a).post N.up) (rawRow g)) :
    Nonempty (Receipt (seat x U F m w) (axisRoad H r) (D.office.reader U) N g) := by
  obtain ⟨z⟩ := z
  let dr := live_post (H := H) (w := w) h yaw r
  refine ⟨⟨fun s t u => (z.vertex (index s)).iso t (dr s t u), ?_, ?_⟩⟩
  · intro s s' f nf t u u'
    obtain ⟨q,rfl⟩ := hinge.onto (Yard.forward nf) f
    refine ⟨q, ?_, ?_⟩
    · exact (yearCatch q).mono fun _ e => congrArg (fun x => x.arr) e
    · exact @z.naturality (index s) (index s') q t (dr s t u) (dr s' t u')
  · intro s t t' f u u'
    exact ⟨_, r.go f, rfl, (z.vertex (index s)).naturality f (dr s t u) (dr s t' u')⟩

variable (D w a) [Fintype σ]

abbrev crossedRoll :=
  ((Abacus.mk w.left a).roll D.paint.bill).pre D.door

def Scans (l : Stencil σ F) :=
  (x.venue U .direct F m).Feeds (H := (D.office.reader U).heart)
    ((x.scene U F m).gen .direct) l (crossedRoll D w a) 1

variable {D w a} {l : Stencil σ F}

theorem disperse [TicketLaw] (h : D.Fits b j) (yaw : ∀ t, (a.tag t).yaw = 0)
    (r : a.Runs D.layer) (s : Scans D w a l) (n : N.Good 1) :
    ∃ J : Light (x.venue U .direct F m).C N.metal d,
      Light.Softly (x.venue U .direct F m) J l 1 ∧
      Nonempty (Receipt (seat x U F m w) (axisRoad H r) (D.office.reader U) N
        (J.rep.comp (x.matrix U F m))) := by
  have gift := h.age.choose_spec.gift
  let row := Graph.row (yardGraph x U F m) (PIT.relief F.plainHead.eff) (0:Idle)
  have f := (Venue.Feeds.pre s row).of_iso gift.read.some
  obtain ⟨J,j0,d0⟩ := f.feeds_one n
  refine ⟨J,j0,receipt_of_frame h gift.hinged yaw r ?_⟩
  rw [rawRow, DGCat.Obj.comp_h]
  exact d0

section

variable {ι : Type}

omit [Serre.Available] in
lemma unit_stencil (h : ι → ℚ) (z : ℂ) :
    (Stencil.mk 0 (fun _ : Unit => h)).route (fun _ => z) =
      fun i => z * (h i : ℂ) := by
  have e : (fun _ : Unit => z) = z • rc (Euler.axis ()) := by
    funext i; simp [Euler.axis_eq_single]
  rw [Stencil.route_apply, e, map_smul, cx_rc, rx_axis, Stencil.mat_axis]
  ext i
  simp

end

section

variable [Probe.PricingAPI] {d : Unit → ℕ}

lemma realize_raw {M : Metal} (g : M.Good)
    (J : Light (x.venue U .direct F m).C M d)
    (ph : ∀ i, 0 < H i)
    (soft : Light.Softly (x.venue U .direct F m) J ⟨0,fun _ => H⟩ 1)
    (v : (x.venue U .direct F m).Staffed)
    (z : ℂ) (hz : 0 < z.im) (X : (cpx (x.raw U F m)).Obj) :
    (Probe.price d ⟨M.price, g.complete⟩ (fun _ => z)).fare
      ((J.rep.comp (x.matrix U F m)).ob X) = x.chime U F m H z X := by
  have u : (Stencil.mk 0 (fun _ : Unit => H)).route (fun _ => z)
      ∈ F.cone.tube := by
    rw [unit_stencil]
    intro i
    change 0 < (z * (H i : ℂ)).im
    simpa using mul_pos hz (Rat.cast_pos (K := ℝ) |>.mpr (ph i))
  obtain ⟨k,k0⟩ := v.bound
  have sh := (soft.shines k0 (fun _ => hz) u).shows g
  rw [unit_stencil] at sh
  have fare := sh.fare ((x.matrix U F m).ob X)
  rw [one_smul] at fare
  rw [DGCat.Obj.comp_ob]
  exact fare

variable {e : Option F → ℕ}
  {f : Ruler (x.machine m) Q.Yaw (Probe.Line ℚ d)}
  {g : Ruler (x.machine m) Q.Yaw (Probe.Line ℚ e)}

/-- Criterion for supplying the sun from paired scans. -/
theorem two_scan [DayLaw] [TicketLaw] [MintLaw]
    {s : Stencil Unit Q.ι} {t : Stencil (Option F) Q.ι} {n : Stencil (Option F) F}
    (h : D.Fits b j) (ph : ∀ i, 0 < H i)
    (c : f.Calibrated D.layer s) (k : g.Calibrated D.layer t)
    (yaw : ∀ t, (f.tag t).yaw = 0) (vy : ∀ t, (g.tag t).yaw = 0)
    (wf : ∀ t, (f.tag t).width = t.level () • F.extend H)
    (wg : ∀ t, (g.tag t).width = fan (pod D H) t.level)
    (edge : ∀ t, g.sheet (Probe.bundle _ (fun j => j.elim (t.level ()) (fun _ => 0))) = f.sheet t)
    (f_scan : Scans D w f ⟨0,fun _ => H⟩) (g_scan : Scans D w g n) :
    SunReady (pod D H) (seat x U F m w) (D.office.reader U) (x.chime U F m H) := by
  obtain ⟨N,N0⟩ := MintLaw.rich (D.office.reader U).heart
  obtain ⟨J,j0,jr⟩ := disperse (H := H) h yaw c.toRuns f_scan N0.toGood
  obtain ⟨_,_,gr⟩ := disperse (H := H) h vy k.toRuns g_scan N0.toGood
  intro X inp realize
  have ext {a b : D.layer.Packet} : a.val = b.val → a = b := by cases a; cases b; simp
  refine ⟨_, _, road_good c yaw, road_good k vy, wf, wg,
    fun t => ext (edge t), N, N0.toGood, _, _, jr, gr, ?_⟩
  intro z hz
  obtain ⟨M,i,m0,fare,finish⟩ := realize z hz
  refine ⟨M,i,m0,fun X => (fare X).trans ?_,finish⟩
  exact (realize_raw N0.metal J ph j0
    (h.age.choose_spec.lights .direct).staffed z hz X).symm

end
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
