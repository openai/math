module

public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Alarm
public import OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots.Drill
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Flash
public import OAI.NumberTheory.Langlands.LatticeModifications.Campaign.Reception
import OAI.NumberTheory.Langlands.SenDensity

/-!
# Alarm lights a wick on the piece

The {`Plate`, `Wick`} argument in this setting.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots

open PressureRoots Filter

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p}
  {w : Piece l}

open Wall Scene Campaign Trial _root_.Topology Sampling

attribute [local instance] ordinaryAction ordinaryActOnStrings
attribute [local instance high] ordinarySMul

abbrev Piece.landing (w : Piece l) : Landing l w.Slot w.setting.D :=
  ordinary l w.Slot

variable {a : Trial w} {s : w.Face} {q : Squall a s}
  {h g : w.Label s} {α : w.setting.plaques.Stone} {c δ : ℝ}

namespace Squall

abbrev label (q : Squall a s) (j) := a.label (q.x j)
abbrev stone (q : Squall a s) := w.setting.plaques.diagram ∘ q.label

namespace Stock
variable (e : q.Stock)

def flux : Flux q.scene (w.sheet s) where
  rep _ := a.rep s
  u := e.u
  trace := Set.univ

lemma ripple [MatchAPI] (v : (w.lens s).Steady c) :
    ∃ M, (w.sheet s).Ripple q.V q.scene (w.lens s).b M (w.lens s).w e.u Set.univ := by
  obtain ⟨K, vk⟩ := v.bounded
  refine ⟨-K-1, ripple_of_print v.harbor ?_ ⟨by simp, by simp⟩
    (fun n ε he => (e.plate n ε he).mono fun _ p => p.1) ?_⟩
  · exact fun d => (q.tends.eventually (a.near s d)).mono fun _ ht => ht.symm
  · intro n
    filter_upwards [q.nonneg, e.plate n 1 one_pos] with j hp plate _ _ z hz _
    linarith [abs_le.mp (vk (a.rep s z)), abs_le.mp (plate.2 z hz), hp (a.put s (q.x j) z)]

lemma crossing (y : (w.sheet s).Strings) {d ε} (hd : 0 < d) (he : 0 < ε) :
    ∀ᶠ j in q.V.f, ∀ z, CrossNear (.const d) y z →
      |e.flux.charge (w.lens s) j z - q.rain j (a.put s (q.x j) z)| ≤ ε := by
  obtain ⟨n, hn⟩ := (a.bounded_cross s y hd).exists
  exact (e.plate n ε he).mono fun j p z hz => p.2 z (hn _ z hz)

end Stock

private lemma small_vg (l : S.Scope p) {b : ℝ} (hb : 0 < b) :
    ∃ d > 0, d ≤ b ∧ VG l.field.K d := by
  let := denselyNormedFieldOfIsAlgClosed l.field.K
  obtain ⟨y, lt, hi⟩ := NormedField.exists_lt_norm_lt l.field.K (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hb))
  have pos := (Real.exp_pos _).trans lt
  exact ⟨_, neg_pos.mpr (Real.log_neg pos hi),
    neg_le.mpr ((Real.lt_log_iff_exp_lt pos).mpr lt).le,
    y, by rw [neg_neg,Real.exp_log pos]⟩

namespace Alarm

variable (v : q.Alarm (fun z x => h.atD z x - δ) g.atD)
include v

lemma following :
    ∃ α : w.setting.plaques.Stone, Following w.landing.Bounded q.V.ultra q.label α := by
  let lat : Lateral w.landing (l.roster w.Slot).JAll (w.sheet s) :=
    ⟨id, continuous_id, fun _ _ => rfl, fun _ _ _ => trivial, fun _ _ _ _ => rfl⟩
  obtain ⟨n, hx⟩ := v.allows
  exact lat.following _ _ n (.of_forall fun j => ⟨trivial, fun k => ((hx j k.1).tier k.2).label⟩)

lemma floor (e : q.Stock) (tune : w.Tuned)
    (gg : g.Regular (w.sheet s).ball c) (focus : Tendsto q.stone q.V.f (𝓝 α))
    (y : (w.sheet s).Strings) {ε} (he : 0 < ε) :
    ∃ d, ∀ᶠ j in q.V.f, ∀ z, CrossNear (.const d) y z →
      max (g α y) 0 ≤ e.flux.charge (w.lens s) j z + ε := by
  obtain ⟨n, hn⟩ := v.allows
  obtain ⟨d, dep, hd, cd⟩ := ((a.depart s).and
    ((eventually_gt_atTop 0).and (eventually_ge_atTop c))).exists
  obtain ⟨m, hm, dep, bd⟩ := ((eventually_ge_atTop n).and
    ((dep y).and (a.bounded_cross s y hd))).exists
  let b := g α y - ε/4
  have lab : ∀ᶠ j in q.V.f, b ≤ g (q.stone j) y :=
    ((gg.printed y).continuousAt.tendsto.comp focus).eventually
      (le_mem_nhds (by unfold b; linarith))
  refine ⟨d, ?_⟩
  filter_upwards [q.tends.eventually dep, q.tends.eventually (a.complete tune),
    q.tends.eventually (a.close s d), lab,
    v.home m b (g α y - ε/2) (by unfold b; linarith),
    q.nonneg, e.crossing y hd (half_pos he)]
    with j anchor complete close gb rain pos price z hz
  let x := a.put s (q.x j) z
  have st := a.strings_put s complete (q.x j) z
  have hx := a.open_put s complete ((hn j).mono hm) (bd _ _ hz)
  have charged : g α y - ε/2 ≤ q.rain j x := by
    refine rain _ ((a.taken _ _).mpr ⟨anchor _ (by rw [st]; exact hz) hx, ?_⟩)
    unfold Trial.sticker
    rw [a.label_put, ← a.rep_strings, st]
    exact gb.trans (gg.plateau d cd (q.stone j) y _ (hz.trans (close z).symm).near).ge
  have err : |e.flux.charge (w.lens s) j z - q.rain j x| ≤ ε/2 := price z hz
  apply max_le <;> linarith [pos x, abs_le.mp err]

lemma spark [MatchAPI] (tune : w.Tuned) (steady : (w.lens s).Steady c)
    (hh : h.Regular (w.sheet s).ball c) (gg : g.Regular (w.sheet s).ball c)
    (sub : 0 ≤ δ) :
    ∃ α, ∃ e : q.Stock,
      Following w.landing.Bounded q.V.ultra q.label α ∧
      e.flux.Stings q.V (w.lens s) h g α δ := by
  obtain ⟨α, f⟩ := v.following
  have focus : Tendsto q.stone q.V.f (𝓝 α) := f.lim
  obtain ⟨e⟩ := v.stock
  refine ⟨α, e, f, fun d => q.tends.eventually (a.close s d), e.ripple steady,
    fun y _ _ => v.floor e tune gg focus y, ?_⟩
  obtain ⟨n, hn⟩ := v.face
  obtain ⟨y, arr⟩ := a.arrive s q.tends q.x hn
  obtain ⟨d, hd, le, vg⟩ := small_vg l (b := ((n:ℝ)+1)⁻¹) (by positivity)
  obtain ⟨u, high, b, bu, low⟩ := v.low
  let η := (u-b)/4
  have he : 0 < η := by unfold η; linarith
  refine ⟨y, trivial, d, hd, vg, δ+η, by linarith, ?_⟩
  filter_upwards [arr, q.tends.eventually (a.close s d), low, q.nonneg, e.crossing y hd he,
    focus.eventually (hh.patterned α y d hd η he)] with j hn close low pos price pat
  let z := a.strings s (q.x j)
  have near := hn.mono (Shape.Depths.const_mono le)
  have ball : e.flux.rep j z ∈ (w.sheet s).ball y d :=
    (near.trans (close z).symm).near
  have hi : u ≤ h (q.stone j) (e.flux.rep j z) - δ := high j
  have err := price z near
  rw [show a.put s (q.x j) z = _ from a.put_strings s (q.x j)] at err
  have et : η = (u-b)/4 := rfl
  refine ⟨z, near, ?_, ?_⟩ <;>
    linarith [abs_le.mp (pat _ ball), abs_le.mp err, pos (q.x j)]

end Alarm
end Squall

lemma Weather.expand [MatchAPI] [RippleAPI.{0}] {A : Type*} [Preorder A]
    {P : Surface a.Sky A} (t : Weather P)
    (tune : w.Tuned) (fit : Fit h)
    {z} (yes : (a.roll home s).Strikes P z h.atD) :
    (a.roll (a.face s) s).Strikes P z h.atD := by
  obtain ⟨c, steady, hh⟩ := fit.large.exists
  refine t.strikes fit.capped 0 yes (fun q _ v => ?_)
  have v' : q.Alarm (fun d x => h.atD d x - 0) h.atD := by simpa
  obtain ⟨α, e, _, st⟩ := v'.spark tune steady hh hh le_rfl
  obtain ⟨K, hk⟩ := steady.bounded
  obtain ⟨B, hb⟩ := hh.bounded
  have bound (x) : max (h α x) 0 ≤ B + K + (w.lens s).V x := by
    apply max_le <;> linarith [abs_le.mp (hb α x), abs_le.mp (hk x)]
  have ch := st.challenged steady bound fit.trap (hh.plateau _ le_rfl)
  obtain ⟨x, lt⟩ := ch.low
  exact lt.not_ge ((sub_zero _).le.trans ((le_max_left ..).trans (ch.floor x)))

end OAI.NumberTheory.Langlands.LatticeModifications.MixedSlots
