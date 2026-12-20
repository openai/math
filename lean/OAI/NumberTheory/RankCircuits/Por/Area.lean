/- Changed for OAI.NumberTheory.EllipticRank (sparse legality / new wire or station setup). -/
module

public import OAI.NumberTheory.RankCircuits.Por.Token
public import OAI.NumberTheory.RankCircuits.Por.Split

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Por

open Growth NSA St MeasureTheory Velo


def span (ε x : ℝˢ) := sts (x/ε)

lemma Size.span {ε x} (s : Size x ε) : HasSt (x / ε) (span ε x) := has_sts (by trop)
lemma Size.span_pos {ε x} (s : Size x ε) (e : 0 < ε) : 0 < Por.span ε x :=
  (HasSt.zero.lt s.span).mpr (by trop)

open Square ScaleSeq Igneous Freeze HX HX.Obj Assembly
open Pas (Deck Across)
set_option synthInstance.maxSize 4096

variable [PlaceAPI]
  {z : Archive} {F : Cab z} {ξ ε : ℝˢ} {r : Grove}

namespace Stage

variable (S : Stage F ξ ε r)
  {a b : Slot} {i j : ℤ} {w h : ℝˢ}

/-- Mass-density. -/
def rate (_S : Stage F ξ ε r) (w : ℝˢ) := z.main.G.res (w * r.panelMass)
def area (w h : ℝˢ) := z.main.G.res h * S.rate w

lemma rate_add {u} (W : Size w ε) (U : Size u ε) :
    S.rate (w+u) = S.rate w + S.rate u := by
  unfold rate
  rw [add_mul,Scale.res_add (by trop [S.mat,S.xi,S.e]) (by trop [S.mat,S.xi,S.e])]

lemma area_size (W : Size w ε) (H : Size h ε) :
    S.board.m ≼ S.area w h ∧ S.area w h ≼ S.board.m := by
  change z.main.G.res (ε^2*r.panelMass) ≼ _ ∧ _ ≼ z.main.G.res (ε^2*r.panelMass)
  unfold area rate
  rtrop [S.mat,S.e,S.xi]


lemma area_mass (W : Size w ε) (H : Size h ε) :
    HasSt (S.area w h / S.board.m) (span ε w * span ε h) := by
  have eq : S.area w h / S.board.m =
      z.main.G.res ((w/ε)*(h/ε)) := by
    change z.main.G.res h * z.main.G.res (w*r.panelMass) / z.main.G.res (ε^2*r.panelMass) = _
    rw [← Scale.res_mul,← Scale.res_div]
    · have x := S.mat.1.ne'
      have y := S.e.1.ne'
      congr 1; field_simp
    all_goals trop [S.mat,S.xi,S.e]
  rw [eq]
  rtrop [W.span.mul H.span]


/-- Free rolled object with standard area. -/
structure Block (w h : ℝˢ) (X : z.main.H.Obj) : Prop where
  width : Size w ε
  depth : Size h ε
  free : X.Free (z.main.G.res h) (S.rate w)

namespace Block
variable {S} {X Y Z : z.main.H.Obj}

lemma dim (p : S.Block w h X) : X.dim = S.area w h := p.free.dim
lemma sized (p : S.Block w h X) : S.board.Sized X := by
  rw [Board.Sized,p.dim]; exact S.area_size p.width p.depth
lemma mass (p : S.Block w h X) (d : Body S.board X) :
    d.mass = span ε w * span ε h :=
  d.mass_st.unique (by rw [p.dim]; exact S.area_mass p.width p.depth)

variable {u v : ℝˢ}

lemma kernel (p : S.Block w h X) (q : S.Block w u Y)
    (le : z.main.G.res u ≤ z.main.G.res h) {f} (epi : (f : X ⟶ₕ Y).Surjective) :
    X.rollIm (z.main.G.res u) = f.ker := by
  apply Obj.Sub.eq_of_le_of_dim_ge
  · rw [← Hom.preimage_bot, ← Hom.image_le, Hom.image_rollIm, epi.range,
        Obj.Sub.roll_top,q.free.kill]
  · have d := p.free.depth (z.main.G.res u)
    rw [max_eq_left (S.pos q.depth).le,min_eq_left le,← q.free.dim,Obj.depth] at d
    have k := f.dim_ker_add_range
    rw [epi.range,Sub.dim_top] at k
    linarith


lemma split (p : S.Block w h X) (q : S.Block w u Y) (r : S.Block w v Z)
    {d : Body S.board X} {e : Body S.board Y} {s : Body S.board Z}
    (sum : h = u + v) {f g} (a : Bridge d e f) (b : Bridge d s g)
    (len : ∀ t, (d.base.cut t).dim ≤ₐ[z.main.G.res gS.v]
                        (e.base.cut t).dim + (s.base.cut t).dim) :
    Split d e s f := by
  have eq : z.main.G.res h = z.main.G.res u + z.main.G.res v :=
    sum.symm ▸ Scale.res_add (S.mod_size q.depth) (S.mod_size r.depth)
  apply split_roll a b (z.main.G.res u) (p.kernel q _ a.epi).le _ len
  · linarith [S.pos r.depth]
  · rw [p.free.ker,← p.kernel r _ b.epi,eq,add_sub_cancel_left]
    linarith [S.pos q.depth]
