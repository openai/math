module

import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Still
import OAI.NumberTheory.Langlands.SenDensity
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Wick
public import OAI.NumberTheory.Langlands.LatticeModifications.Hot

/-!
# Ordinary activation

Spark and comparison. Receipts and long secants exclude the alarm.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Campaign
open Wall Scene Sampling Filter Set _root_.Topology Gale

universe u
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {U : UFrame I} {r : Station I l y} {a : Badges} {P : Reserve}
  {B : Type} [Fintype B] [DecidableEq B]
  {Q : Shape (l.roster B)} {C : Scene Q l.field}
  {w : Watcher r.v Q} {hv : w.view.Views a.slots} {L : Lens C}

open MulOpposite
variable {J D : Type} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D]
  [SMul J C.Strings]
  {M : Landing l B D} {G : Plaques J D} {h g : Sticker G C.Strings} {α : G.Stone}
  {β : I → ℝ} {ω : Arrays S a.slots} {H : ℝ} {s : Skyfall r U a ω β H}

lemma Trained.reindex (t : Trained r a U P w hv L)
    {I' : Type u} {V : UFrame I'} {f : I' → I} (hf : Tendsto f V.f U.f) :
    Trained (r.reindex f) a V P (w.along f) hv L :=
  ⟨t.valid.reindex ⟨f,hf⟩, t.sees,t.matched,t.harbor⟩

omit [SMul J C.Strings] in
lemma cap_of_sticker (u : h.Bounded) : Capped h.atD := by
  obtain ⟨K,b⟩ := u
  exact ⟨K,fun _ _ => (le_abs_self _).trans (b ..)⟩

namespace Skyfall.Alarm

lemma blocks {k : D → C.Strings → ℝ}
    (v : s.Alarm (w.roll r a hv C M .ord) k)
    (t : Trained r a U P w hv L) (soft : C.Soft) (lat : Lateral M J C)
    (hw : Tendsto β U.f (𝓝 1))
    (e : s.Stock w hv L v.site)
    {R val : ℝ} (rp : 0 < R) {b : Bill C.Strings D (Poster l B)}
    (hon : M.Honest b.toPacket)
    {F : Layout l y a.slots} (ready : ∀ᶠ i in U.f, F.Ready (r.v i))
    (pay : s.High (w.cashZone hv F b β R) val)
    {g : J} {γ} (walk : Passage U.ultra v.label b g γ)
    {d : ℝ} (dp : 0 < d) (gap : R + F.gap < d)
    {z} (near : z ∈ C.ball (g • b.x) d)
    {q : ℝ} (qv : q < val) :
    ∀ᶠ i in U.f, ∀ y ∈ C.crossBall (w.scene i) z d, q ≤ e.flux.charge L i y := by
  obtain ⟨c,l,h⟩ := exists_between qv
  obtain ⟨c',l',h'⟩ := exists_between h
  obtain ⟨x,cross,stamp⟩ := receipt lat soft t.close ready hon rp pay
    (Eventually.of_forall v.supports) walk
  obtain ⟨n,rights⟩ := v.rights
  have fit : ∀ᶠ i in U.f, β i*R+F.gap ≤ d :=
    ((hw.mul_const R).add_const F.gap).eventually (ge_mem_nhds (by simpa))
  filter_upwards [fit,cross d,stamp c' h',t.complete,eventual_lower_cash hw l',
    e.crossing z dp (c-q) (by linarith)] with i fit cx mark hc cash price y hy
  have inside : (w.put hv (v.site i) y).Inside r.x (r.micro i) a := by
    simpa only [Venue.Pose.Inside, Watcher.put, Viewlet.Sees.offset_repose] using (rights i).inside
  have stamp := mark _ inside (by rw [w.label_put,v.scan]) (by
    rw [w.strings_put hv hc]
    have near' : CrossNear (.const d) (g • b.x) z :=
      (show C.Near _ _ _ from near).crossNear
    exact ((cx.symm.trans (near'.trans hy)).mono (Shape.Depths.const_mono fit)).near)
  linarith [abs_le.mp (price y hy)]

end Skyfall.Alarm

variable [U.CI] [MatchAPI] [TuningAPI] [RippleAPI.{u}]
    {A : Type*} [Lattice A] {E : Surface (U.Sky (r.poses a)) A} {vp : Viewport U}

theorem Audible.fluent [IsTopologicalGroup J]
    (aud : Audible r U a (r.votes a P) vp.width E)
    (valid : r.Valid U a)
    (sees : w.view.Sees r.v0 C)
    (mat : w.view.Matched r.v0 r.s0 r.x P a C L.w L.V)
    (api : BallChordAPI) (soft : C.Soft)
    (vg : ∀ d : ℝ, 0 < d → ∃ d' > 0, d' ≤ d ∧ VG l.field.K d')
    (lat : Lateral M J C) (hw : Tendsto vp.width U.f (𝓝 1)) :
    Fluent r a vp E w hv L M G where
  tuned h g T t c₀ tp F act steady hh gg trap ball ε μ ep mp cmin gap shot := by
    have tr : Trained r a U P w hv L := ⟨valid,sees,mat,steady.harbor⟩
    refine aud.tuned .ord (cap_of_sticker hh.bounded)
      (cap_of_sticker gg.bounded) F M w hv t ε μ ?_
    intro ξ c d j N clear R dR I' V f hf H s reads paid v
    have := (show V.Reindex U from ⟨f,hf⟩).ci
    obtain ⟨α,e,follows,sting⟩ :=
      v.ember (tr.reindex hf) lat (hw.comp hf) reads ep.le steady hh gg vg
    have cp := (inv_pos.mpr mp).trans_le clear.low
    have rp := (cp.trans clear.lt).trans_le dR
    obtain ⟨i,k,γ,walk,z,sel,pos,x,_,near,q,qv,low⟩ :=
      clear.dispatch.flare api ball follows sting steady hh gg trap
        (shot.reduce tp.le clear.ξ_le le_rfl)
        cp (cmin.trans clear.low) clear.lt tp mp.le rp.le
    have fit : R + F.gap < d + R := by
      linarith [(gap.trans clear.low).trans_lt clear.lt]
    have ok := v.blocks (tr.reindex hf) soft lat (hw.comp hf) e rp (clear.honest i)
      (hf.eventually act.ready) (paid i z sel pos) walk (add_pos (cp.trans clear.lt) rp)
      fit near qv
    obtain ⟨i,ok,y,m,lt⟩ := (ok.and (low _)).exists
    exact lt.not_ge (ok y m)
  fill h c₀ d _ steady hh trap m reads := by
    apply aud.strikes m reads (cap_of_sticker hh.bounded) 0
    intro I' V f hf H s _
    rw [w.roll_along, w.roll_along]
    intro reads
    rw [show h.atD = (fun z x => h.atD z x - 0) by simp]
    intro v
    have := (show V.Reindex U from ⟨f,hf⟩).ci
    have tr : Trained r a U P w hv L := ⟨valid,sees,mat,steady.harbor⟩
    obtain ⟨α,e,_,sting⟩ :=
      v.ember (tr.reindex hf) lat (hw.comp hf) reads le_rfl steady hh hh vg
    obtain ⟨K,b⟩ := hh.bounded
    obtain ⟨K',b'⟩ := steady.bounded
    have cap (x) : max (h α x) 0 ≤ K + K' + L.V x :=
      max_le (by linarith [abs_le.mp (b α x),abs_le.mp (b' x)])
        (by linarith [abs_le.mp (b α x),abs_le.mp (b' x)])
    have ch := sting.challenged steady cap trap (hh.plateau _ le_rfl)
    obtain ⟨x,hx⟩ := ch.low
    exact hx.not_ge (by simpa using (le_max_left ..).trans (ch.floor x))


attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

omit [MatchAPI] [TuningAPI] [RippleAPI.{u}] in
lemma small_vg (l : S.Scope p) (d : ℝ) (hd : 0 < d) :
    ∃ d' > 0, d' ≤ d ∧ VG l.field.K d' := by
  have lt : Real.exp (-d) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  let := denselyNormedFieldOfIsAlgClosed l.field.K
  obtain ⟨x,b,a⟩ := NormedField.exists_lt_norm_lt l.field.K (Real.exp_pos _).le lt
  have pos := (Real.exp_pos _).trans b
  exact ⟨-Real.log ‖x‖, neg_pos.mpr (Real.log_neg pos a),
    neg_le.mpr ((Real.lt_log_iff_exp_lt pos).mpr b).le,
    x, by rw [neg_neg,Real.exp_log pos]⟩

def ordinaryLateral (C : Scene Q l.field) :
    Lateral (ordinary l B) (l.roster B).JAll C where
  turn := id
  cont := continuous_id
  shift _ _ := rfl
  stable _ := mapsTo_univ ..
  label _ _ _ _ := rfl

omit [MatchAPI] [TuningAPI] [RippleAPI.{u}] in
theorem softView {v : Venue l y} {z : Viewlet l y B} (h : z.Sees v C) : C.Soft := by
  cases h
  intro d x g
  simp only [Scene.Near, eventually_all]
  intro i
  filter_upwards [((continuous_apply i).tendsto g).eventually
    ((v.quake (z.slot i)).local_shift (s := z.side i) (x i) (g i) d)] with g hg
  exact hg.box

open AG

theorem Audible.hot [Ranked A] [Lowers A] [OrderBot A]
    (aud : Audible r U a (r.votes a P) vp.width E)
    (tre : Treasurer r a vp E)
    (api : BallChordAPI)
    (hw : Tendsto vp.width U.f (𝓝 1)) :
    r.Hot U a P vp E where
  toTreasurer := tre
  width := hw
  vital {B} _ _ {Q C w hv f} sees mat := by
    have u := aud.fluent (hv := hv) (L := f) (G := (l.setting B).plaques) tre.valid sees mat api
      (softView sees) (small_vg l) (ordinaryLateral C) hw
    exact ⟨tre,hw,sees,u.toll,u.fill⟩
  lateral sees mat := fun lat => aud.fluent tre.valid sees mat api (softView sees) (small_vg l) lat hw

end OAI.NumberTheory.Langlands.LatticeModifications.Campaign
