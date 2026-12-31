module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Stereo
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Amplifier
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Poster.Downstage

/-!
# Fairy music

The stereo stage descends through the haze. At a pure ticket
it induces a monomorphism of pixels.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology
open scoped Ac

set_option autoImplicit false

variable {r : Roster} {I : Type} {S : Wall.Shape r} {B : Machine I}
  {x y : Pod S B} {v : Arena S B} {U : Lamps B}
  {w : Kiosk B}
  {o : Opera x y v U w}

section amp

variable {J : Type} {u : UFrame I} {v' : UFrame J} {k : ℝ}
  (i : v'.Reindex u) (full : ∀ j, (U (i j)).Full)
  (power : ∀ j, (U (i j)).eye.Power) (X : ∀ j, B.N (i j))
  (kpos : 0 ≤ k)
  (scale : Tendsto (fun j => (B.bench (i j)).rank (X j)) v'.f (𝓝 k))

def amp (full : ∀ j, (U (i j)).Full)
    (power : ∀ j, (U (i j)).eye.Power) (X : ∀ j, B.N (i j))
    (kpos : 0 ≤ k)
    (scale : Tendsto (fun j => (B.bench (i j)).rank (X j)) v'.f (𝓝 k)) :
    AnnualRelay u (fun a => (U a).film) v' (fun j => (U (i j)).film) k where
  index := i
  year j := (power j).T.right (X j)
  exact j := ((power j).scales _).exact
  short := by
    refine Eventually.of_forall fun j Y g => ?_
    have e := (full j).cylinder_scalar (power j) (full j).wr Y (X j)
    change (U (i j)).τ.app Y = 0 at g
    rw [g,AF.map_zero] at e
    exact e.symm
  nonneg := kpos
  scale Y c g := by
    rw [mul_comm]
    exact ((g.comp i.tendsto).mul scale).congr (fun j =>
      ((full j).cylinder_ν (power j) (Y (i j)) (X j)).symm)

lemma range_amp [Serre.Available.{0}] (Y : ∀ a, (U a).C) :
    let s := haze u (fun a => (U a).film)
    let t := haze v' (fun j => (U (i j)).film)
    let P := amp i full power X kpos scale
    P.relay.af.sub ((s.depth (s.fuse.obj Y)).range) =
      (t.depth (t.fuse.obj fun j => P.year j (Y (P.index j)))).range := by
  intro s t P
  rw [P.relay.exact.sub_range,s.depth_obj,P.map,t.depth_obj]
  refine congrArg Mor.range (congrArg t.fuse.map (funext fun j => ?_))
  exact (full j).cylinder_scalar (power j) (full j).wr _ _

end amp

namespace Ticket

variable (t : Ticket o)

abbrev atmosphere (o : Opera x y v U w) :=
  haze v.st.U o.P.spectrum.ink

def second (o : Opera x y v U w) :
    v.st.U.Reindex x.wharf.st.U :=
  ⟨Prod.snd,by rw [← o.left.uf]; exact v.turret.snd _⟩

def lhs :
    AnnualRelay x.wharf.st.U o.till.ink v.st.U o.P.spectrum.ink 1 :=
  amp (second o) (U := U) (fun _ => o.full _) o.power t.left zero_le_one t.left_rank

def rhs :
    AnnualRelay v.st.U o.P.spectrum.ink v.st.U o.P.spectrum.ink t.mass⁻¹ :=
  amp (.id _) (U := o.P.spectrum.lamp) (fun _ => o.full _) o.power t.right
    (inv_nonneg_of_nonneg t.cash.le) t.right_rank

open Amplifier
variable [Serre.Available.{0}] (p q : Poster x w)

abbrev α := fader t.lhs
abbrev δ := fader t.rhs

abbrev lamps (o : Opera x y v U w) := light v.st.U o.P.spectrum.ink

abbrev ticketIn := t.α (o.hearer.obj p.notice)
abbrev ticketOut := t.δ (o.P.reader.obj (t.playbill p))

abbrev inlet := (atmosphere o).fuse.obj (t.input p)
abbrev outlet := (atmosphere o).fuse.obj (t.output p)

def ice : Sq (t.inlet p) (lamps o (t.ticketIn p)) :=
  window t.lhs (p.rules o).good

def glass : Sq (t.outlet p) (lamps o (t.ticketOut p)) :=
  window t.rhs (t.houseRules p).good

abbrev jet : Mor (t.inlet p) (t.outlet p) :=
  (atmosphere o).fuse.map (t.stereo p)

lemma ice_lo : (t.ice p).lo = ((atmosphere o).depth (t.inlet p)).range := by
  refine (base t.lhs _).trans ?_
  rw [p.flush o]
  exact range_amp (second o) (U := U) (fun _ => o.full _) o.power t.left zero_le_one
    t.left_rank (fun i => o.till.obj p.notice.box i)

lemma stencil (c : Bool) :
    (t.jet p).pull
        (t.rhs.relay.af.sub (o.P.spectrum.airRoom v.st (t.playbill p) c)) =
      (atmosphere o).fuse.cut (fun i => t.kernel p i c) := by
  rw [Spectrum.airRoom,t.rhs.cut]
  exact (Fuse.cut_pull (atmosphere o).fuse (t.stereo p)
    (fun i => (t.R i).sub (o.P.spectrum.room (t.playbill p) c i))).symm.trans
      (congrArg _ (funext fun i => t.stereo_pull p i c))

lemma aligned (hp : p.Pure) :
    ∃ r : Mor (t.ticketIn p) (t.ticketOut p),
      r.Monic ∧ (t.ice p).Square (t.glass p) (t.jet p) ((lamps o).map r) := by
  obtain ⟨need,waste⟩ := t.harmless p hp
  refine Amplifier.mono _ _ (t.ice_lo p) _ ?_ ?_
  · have s : _ = (atmosphere o).fuse.cut (fun i => t.kernel p i false) :=
      (congrArg (t.jet p).pull (roof t.rhs (t.houseRules p).good)).trans
        (t.stencil p false)
    change (t.jet p).pull (t.glass p).hi = _ at s
    rw [s,← Fuse.cut_top]
    exact (haze.cut_le ..).mpr need
  · have s : _ = (atmosphere o).fuse.cut (fun i => t.kernel p i true) :=
      (congrArg (t.jet p).pull (base t.rhs (t.houseRules p).good)).trans
        (t.stencil p true)
    change (t.jet p).pull (t.glass p).lo = _ at s
    rw [s]
    change _ ≤ ((atmosphere o).fuse.map _
      : Mor ((atmosphere o).fuse.obj (t.input p)) _).range
    rw [← Fuse.cut_range]
    exact (haze.cut_le ..).mpr waste

abbrev wave (hp : p.Pure) := (t.aligned p hp).choose

lemma wave_natural (hp : p.Pure) (hq : q.Pure) (m : MX B p.notice.box q.notice.box)
    (pass : (passage o.P).pass false (t.playbill p) (t.playbill q) (t.pack p q m)) :
    t.α.map (Poster.cue o p q m) ≫ₐ t.wave q hq =
      t.wave p hp ≫ₐ t.δ.map (o.P.reader.map (t.playbill p) (t.playbill q) (t.pack p q m)) := by
  let F := (atmosphere o).fuse
  let l : Mor (t.inlet p) (t.inlet q) :=
    F.map (fun i => (t.L i).map (o.till.map m i.2))
  let r : Mor (t.outlet p) (t.outlet q) :=
    F.map (fun i => (t.R i).map (o.P.spectrum.map (t.pack p q m) i))
  have a : (t.ice p).Square (t.ice q) l ((lamps o).map (t.α.map (Poster.cue o p q m))) :=
    Amplifier.square t.lhs _ _ (p.square o q m)
  have b : (t.glass p).Square (t.glass q) r
      ((lamps o).map (t.δ.map (o.P.reader.map (t.playbill p) (t.playbill q) (t.pack p q m)))) :=
    Amplifier.square t.rhs _ _ ((t.houseRules p).square (t.houseRules q) pass)
  have e : l ≫ₐ t.jet q = t.jet p ≫ₐ r :=
    (F.map_seq _ _).symm.trans
      ((congrArg F.map (funext fun i => t.stereo_routes p q i m)).trans (F.map_seq _ _))
  apply (light_sat v.st.U o.P.spectrum.ink).faithful
  rw [AF.map_seq,AF.map_seq]
  refine (a.seq (t.aligned q hq).choose_spec.2).unique ?_
  rw [e]
  exact (t.aligned p hp).choose_spec.2.seq b

abbrev guestPass (hp : p.Pure) := t.wave p hp ≫ₐ t.δ.map (t.dress p).hom

theorem entrance_monic (hp : p.Pure) : (t.guestPass p hp).Monic :=
  (t.aligned p hp).choose_spec.1.seq (t.δ.iso (t.dress p)).hom_monic

theorem entrance_natural (hp : p.Pure) (hq : q.Pure)
    {m : MX B p.notice.box q.notice.box} {g} (h : t.Licensed p q m g) :
    t.α.map (Poster.cue o p q m) ≫ₐ t.guestPass q hq =
      t.guestPass p hp ≫ₐ t.δ.map g := by
  rw [guestPass,guestPass,← Mor.seq_assoc,t.wave_natural p q hp hq m h.1,Mor.seq_assoc,
    ← AF.map_seq,h.2,AF.map_seq,Mor.seq_assoc]

end Ticket
end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
