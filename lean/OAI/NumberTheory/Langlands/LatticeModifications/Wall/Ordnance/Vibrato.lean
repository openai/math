module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Piano
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Neck
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.Damper
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance.TieTracks
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Magnet
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.TieFine

/-!
# Vibrato

Production of the piano service. Tempo/valid-width can be chosen
after both loom and terminal coasts. Tune a damper, controlling
the possible loss of the mass on gates in terms of missed labels.
It is tuned on just the all-label gates before making any finer
choices; its protection passes automatically to all later labeled
gates.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
open AG Filter

variable {R : Roster} {S : Shape R} {A : Ordnance S}
variable {p : Birch A} {a : Aperture S} {μ : Set A.D.D → ℝ} {e : A.Epoch}
variable {X Y Z : A.Rig} {w : S.Panel → ℝ}
variable {B I : Type}

namespace Drum
def riff (r : Drum A) (J : X.Chord) (α D K : ℝ) : Riff X where
  length := r.length
  coast := r.coast
  J := J
  boost := α
  damage := D*K
  bound := wide
  slope := r.slope

structure Vibrato (p : Birch A) (e : A.Epoch) (r : Drum A) (w)
    (J : X.Chord) (α D : ℝ) (b : Bean X.Fingers B I) (L : B → X.Chord)
    (i : X.Arrow Y) (f : Y.Notes) : Prop where
  damper : e.Damper w (i.chime J) f D
  track : r.Track p r.whole wide f
  paint : Farm.Paint b i.drop (fun j => i.chime (L j))
  loud (y n) : b.F.dim n = 0 → b.reach (i.drop y) n ≤ α * y.eval f

variable {b : Bean X.Fingers B I} {L : B → X.Chord} {r : Drum A}
variable {i : X.Arrow Y} {f g d : Y.Notes} {J : X.Chord} {α D K : ℝ}

variable (v : r.Sound a w) (h : p.Sells e μ a) (m : p.Mirrors) (k : A.Klavier)

include h k in
lemma Vibrato.pull (t : Vibrato p e r w J α D b L i f) (j : Y.Arrow Z) :
    Vibrato p e r w J α D b L (i.trans j) (j.transplant.fee f) where
  damper := by rw [i.chime_trans]; exact t.damper.pull j
  track := t.track.pull h j
  paint := by simp only [i.chime_trans]; exact t.paint.on k j
  loud y n hy := by rw [j.eval_drop]; exact t.loud (j.drop y) n hy

variable {U : r.Labels}
include v h m k

lemma clip (read : r.Read U) (good : r.Track p U wide g)
    {u c} (pos : 0 < u) (cp : 0 < c) (le : c ≤ wide) (rat : Till.Cash c) :
    ∀ᶠ (i : Y.Above) in atTop,
      r.Track p U c ((Y.till u).fee i (fun y => min (y.eval g / u) (r.slope * c / u))) := by
  have := k.directed
  let : Nonempty A.Rig := ⟨Y⟩
  obtain ⟨Z,q⟩ := eventually_atTop.1 (v.tracks h read cp le rat)
  obtain ⟨B,y,z⟩ := exists_ge_ge Y Z
  filter_upwards [eventually_ge_atTop (⟨B,y⟩ : Y.Above)] with i hi
  obtain ⟨ch,thin⟩ := q i.val (z.trans hi)
  suffices fits : (Y.till u).Fits i (fun y => min (y.eval g / u) (r.slope * c / u)) ch by
    rw [fits.fee_eq (k.fine Y i)]
    exact thin
  intro t
  rw [(good.pull h (i.val.prompt i.property)).clip v h m thin cp.le le t, Rig.till_money,
    mul_min_of_nonneg _ _ pos.le, mul_div_cancel₀ _ pos.ne', mul_div_cancel₀ _ pos.ne',
    Rig.Arrow.eval_drop]

variable (det : ∀ Z, (e.seed Z).Detailed)
include det

lemma Vibrato.press (t : Vibrato p e r w J α D b L i f)
    (read : r.Read U) (good : r.Track p U wide g)
    (bad : r.Track p (fun i => (U i)ᶜ) wide d)
    (loss : r.LossRate p e μ w K) :
    ∃ key : (r.riff J α D K).Keys Y,
      Riff.Keys.Play (p.album e μ) key U b L (X.farm.hrz w) := by
  let key : (r.riff J α D K).Keys Y := ⟨i,fun y => y.eval f,fun y => y.eval g⟩
  have split := t.track.split v h m good bad
  refine ⟨key,t.damper.good.nn,fun y => (split y).imp And.left And.left,t.loud,
    fun pos _ => t.paint.etch k pos,?_,t.track.high v h,fun pos _ _ cp hi rat =>
      clip v h m k read good pos cp hi rat,?_⟩
  · intro u pos _
    have eq : key.volume u = Y.note u g := by funext y; rw [Rig.note_apply]; rfl
    rw [eq]
    apply k.gold pos (good.rat v h) (L := i.chime _)
    rw [Rig.Arrow.chime,e.armed.pull_hrz]
    exact (good.fee v h read).earn
  · intro u pos cash M ask admits lo br low σ non rat dom
    have slice := fun y => (split y).imp And.right And.right
    have q := t.damper.sound k det (bad.fee v h read.compl) (bad.rat v h) slice
      pos cash admits br low non rat dom
    filter_upwards [q] with j rj s hs
    have cost := loss read.compl (bad.pull h (j.val.prompt j.property))
    change _ ≤ (D*K) * ∑ i, μ (U i)ᶜ
    rw [mul_assoc]
    refine le_trans (rj s ?_) (mul_le_mul_of_nonneg_left cost t.damper.pos.le)
    intro n hn y
    obtain ⟨lost,gain⟩ := hs n hn
    change y.eval g < y.eval f at lost
    obtain ⟨zero,eq⟩ := (split y).resolve_left (fun a => lost.ne a.1)
    rw [eq]
    exact ⟨lt_of_eq_of_lt zero.symm lost,gain⟩
variable (nn : ∀ U ∈ A.D.plaques.large, 0 ≤ μ U)
include nn

lemma sing (hw : S.ValidWidth w) (pos : 0 < α)
    (paint : Farm.Paint b i.drop (fun j => i.chime (L j)))
    (full : r.Track p r.whole wide f)
    (loud : ∀ y n, b.F.dim n = 0 → b.reach (i.drop y) n ≤ α * y.eval f) :
    ∃ r : Riff X, r.Works (p.album e μ) b L (X.farm.hrz w) := by
  obtain ⟨J,jp,d,M,key⟩ := X.keyhole hw e.armed
  obtain ⟨D,damp⟩ := e.damper hw (full.fee v h r.read_whole) (full.rat v h) (key.pull e.armed i)
  have t : Vibrato p e r w J α D b L i f := ⟨damp,full,paint,loud⟩
  obtain ⟨K,kp,loss⟩ := v.loss h nn
  refine ⟨r.riff J α D K,v.apart,pos,v.slope,v.cash,wide_pos,wide_cash,v.tuned.note,
    cap.le,jp,e.armed.width X hw,key.dom,mul_pos damp.pos kp,?_⟩
  intro U read
  change r.Read U at read
  filter_upwards [eventually_ge_atTop Y,v.tracks h read wide_pos le_rfl wide_cash,
    v.tracks h read.compl wide_pos le_rfl wide_cash]
  rintro Z ⟨j⟩ ⟨g,good⟩ ⟨d,bad⟩
  exact (t.pull h k j).press v h m k det read good bad loss

end Drum
namespace Birch

variable {W : Founts S}

/-- Execute the neck mechanism on the requested ordnance itself.
Because the polished model is loose at the *same* layer, we obtain
an actual refinement arrow. -/
private lemma neck [NeckAPI S] (e : A.Epoch) (vw : W.Valid)
    [Finite B] [Nonempty B] [LinearOrder I] [Finite I]
    {l : Lace X.farm.special.gd B I} (v : l.Valid) :
    ∃ w : Neck X.M B I, w.Valid l W ∧
      ∃ (Y : A.Rig) (i : X.Arrow Y),
        Farm.Paint w.toBean i.drop (fun b => i.chime (l.horiz b)) := by
  obtain ⟨w,h,Z,n,lo,f,u,r,eq,p⟩ :=
    NeckAPI.weave vw X.nice X.loose (e.armed.high.trans X.high) (e.armed.policy.day X) v
  have reads : f.layer.Reads X.r X.r := by rw [r]; exact .refl _
  exact ⟨w,h,⟨X.O,X.r,Z,n,lo,X.high⟩,⟨f,u,reads,eq⟩,p⟩

open Drum
variable [LinearOrder I]

private lemma roots (sell : p.Sells e μ a) (src : p.Source a W) (k : A.Klavier)
    (t : A.Tuned) (hw : S.ValidWidth w)
    {l : Lace X.farm.special.gd B I}
    {b : Neck X.M B I} (h : b.Valid l W)
    {i : X.Arrow Y} (paint : Farm.Paint b.toBean i.drop (fun j => i.chime (l.horiz j))) :
    (∀ Z, (e.seed Z).Detailed) → (∀ U ∈ A.D.plaques.large, 0 ≤ μ U) →
    ∃ r : Riff X, r.Works (p.album e μ) b.toBean l.horiz (X.farm.hrz w) := by
  intro det nn
  obtain ⟨s,sp,_,cash,wid⟩ := tariff b.coast a (U := {w}) isCompact_singleton (by simpa)
  let r : Drum A := ⟨b.length,b.coast,s⟩
  have v : r.Sound a w :=
    ⟨t,wid w (Set.mem_singleton _),h.apart,sp,cash⟩
  have := e.armed.atTop_many
  obtain ⟨Z,⟨j⟩,ping,ok,loud⟩ :=
    ((eventually_ge_atTop Y).and (h.speaker src)).exists
  have track : r.Track p r.whole wide (s • ∑ i, ping i) := by
    refine ⟨ping, fun j => ?_, rfl⟩
    rw [cap]
    exact ok j
  let g := i.trans j
  apply Drum.sing v sell src.mirrors k det nn hw (div_pos h.pos sp) (i := g) ?_ track
  · intro y n term
    obtain ⟨i,r⟩ := loud g.map g.unit n term y
    refine r.trans ?_
    rw [map_smul,map_sum,smul_eq_mul,← mul_assoc,div_mul_cancel₀ _ sp.ne']
    exact mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun i _ => sell.nonneg (ok i) y) (Finset.mem_univ i)) h.pos.le
  simp only [g,i.chime_trans]
  exact paint.on k j

end Birch
private lemma slower (sell : p.Sells e μ a) (m : p.Mirrors)
    {d f b c} (s : p.tells X d b) (t : p.tells X f c)
    (y : b.y = c.y) (u : b.U = c.U) (h : b.cap ≤ c.cap) (w : c.w ≤ b.w)
    (z : X.Fingers) :
    z.eval d ≤ z.eval f := by
  apply (mul_le_mul_iff_right₀ A.positive).mp
  refine m (fun r => r ⟨_,_,s⟩ ≤ r ⟨_,_,t⟩)
    (isClosed_le (continuous_apply _) (continuous_apply _)) le_rfl ?_ z
  intro _ _ _ _ x i
  have nn := (sell.valid t).stoneHeight_nonneg x i
  refine csSup_le (Set.insert_nonempty ..) ?_
  rintro q (rfl | ⟨hq,j,hj,e⟩)
  · exact nn
  rcases le_total q 0 with lo | hi
  · exact lo.trans nn
  rw [y] at e
  rw [u] at hj
  exact (sell.valid t).le_stoneHeight (hq.trans h)
    ⟨j,hj,e.mono (fun i k => mul_le_mul_of_nonneg_left (w i k) hi)⟩

public theorem vibrato [NeckAPI S] {W : Founts S}
    (vw : W.Valid) (t : A.Tuned)
    (sell : p.Sells e μ a) (src : p.Source a W)
    (det : ∀ X, (e.seed X).Detailed)
    (nn : ∀ U ∈ A.D.plaques.large, 0 ≤ μ U) :
    p.Piano e μ a := by
  have k := of_policy e.armed.policy
  refine ⟨sell,k,det, ?_, slower sell src.mirrors⟩
  intro X B I _ _ _ _ l v
  obtain ⟨b,h,Y,i,p⟩ := Birch.neck e vw v
  exact ⟨b.toBean,h.inspects,h.dim,fun _ hw => Birch.roots sell src k t hw h p det nn⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Ordnance
