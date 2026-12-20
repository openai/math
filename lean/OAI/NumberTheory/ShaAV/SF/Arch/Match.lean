module

public import OAI.NumberTheory.ShaAV.SF.Arch.Bend
public import OAI.NumberTheory.ShaFiniteness.Arch.Transport
public import OAI.NumberTheory.ShaFiniteness.Arch.Taper

/- Modified from ShaFiniteness.Arch.Match; see also credits in ShaFiniteness. -/

/-!
# Matching cuts

After the bend, allow small errors in the input and output cuts
in order to have exact transmission on good label pairs.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch.Canvas

open OAI.NumberTheory.RankCircuits NSA NumberField OAI.NumberTheory.HeckeWeil.AR Stage Obj Paint

variable {u : ParamV} {D : ActDataV u} {d : ℕ} [NeZero d]
    {S : Square D.script} {t : Tape S} [t.Register] [IsTotallyComplex D.script.K]
    {n : ℕ} {w : ℝ} (c : Canvas t n w)
    (F : FrameV D d) (g : u.Grid d → Gate)
    (r : InfinitePlace D.script.K → u.Grid d → u.Grid d → Prop)

def MatchV (X Y : t.Cut) (δ : ℝ) : Prop :=
  ∃ U V, (∀ z, t.Cheap (U z)) ∧ (∀ z, t.Sp (U z)) ∧
    (∀ v i j, r v i j → U (v,j) ≤ V (v,i)) ∧
    dist ((t.act (F.bend g)).map X) ((c.mesh F.point).blocks.glue U) ≤ δ ∧
    dist ((t.act (F.bend g)).map Y) ((c.mesh F.point).blocks.glue V) ≤ δ

variable {c F g r} {δ ε : ℝ} {X Y : t.Cut} {f : D.script.R} {m p q : ℕ}

lemma MatchV.gap_taper (h : c.MatchV F g r X Y δ)
    (hm : m ≤ n) (hp : p ≤ q) (hq : q ≤ m)
    (hf : f.Good D.n) (hu : f.Pure) (hc : f.cost D.n ≤ c.span (q-p))
    (hs : Sharp F.point r (wet D.script f) w ε) :
    gap ((t.act (F.twist g f)).map (c.taper m p X)) (c.taper m q Y) ≤ ε + δ + δ := by
  have eqn (k : ℕ) (hk : k ≤ n) (Z) :=
    c.map_taper (m := m) (F.bend_good g) (F.bend_cost g).le (F.bend_bijective g t) hk Z
  rw [F.gap_twist g t hf.rat, eqn _ ((hp.trans hq).trans hm), eqn _ (hq.trans hm)]
  obtain ⟨U,V,hU,hU',hUV,hX,hY⟩ := h
  refine (c.gap_taper hm hp hq hf hu hc ..).trans
    ((Hom.gap_map_dist ..).trans (add_le_add (add_le_add ?_ hX) hY))
  refine c.gap_sharp (c.rate_scaled hf hu hc) ?_ hU hU' hUV
  rw [wet_mul D.script (c.retreat_pure _) hu]
  exact hs.shrink c.q (c.span_nonneg _)

lemma MatchV.gap_raw (h : c.MatchV F g r X Y δ)
    (hm : m ≤ n) (hy : (c.back m).Stable Y)
    (hf : f.Good D.n) (hu : f.Pure) (hc : f.cost D.n ≤ c.span m)
    (hs : Sharp F.point r (wet D.script f) w ε) :
    gap ((t.act (F.twist g f)).map X) Y ≤ ε + δ + δ + m / n + m / n := by
  refine (Hom.gap_map_dist ..).trans (add_le_add (add_le_add
    (h.gap_taper hm (Nat.zero_le m) le_rfl hf hu hc hs) ?_) ?_)
  · rw [dist_comm]
    exact c.dist_taper hm (Nat.zero_le m) (by rw [back_zero]; exact .one)
  · rw [dist_comm]
    exact c.dist_taper hm le_rfl hy

end OAI.NumberTheory.ShaFiniteness.Arch.Canvas
