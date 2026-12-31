module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Bow.Arrow
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Engine
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Negative endgame: hidden-wire reading and packing sensor
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable [Noise.Channels]

namespace Bow

variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r} {V : Alphabet}

variable (d : Bow F C w y V)

abbrev spool (_ : Bow F C w y V) := y.outer.prod p.mask

def route : Port d.roll ((V.prod (torus c.r p.n)).prod d.spool) where
  get z := ((z.1.1,z.2.2),z.2.1,z.1.2)
  put _ a := ((a.1.1,a.2.2),a.2.1,a.1.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

omit [Noise.Channels] in
lemma deliver (u : Vec c.r) :
    S.run d.route (rename (d.hover u) (S.run (.left _ _) d.aim)) =
    S.run (.left _ _) (C.tag (hide V p.n u d.time) (-p.u)) := by
  rw [aim, ← C.tag_trans, rename_tag, ← C.tag_trans, ← C.tag_trans]
  congr 1
  ext

  rename_i z a
  refine Prod.ext (Prod.ext rfl ?_) rfl
  let shift (x : V) := col p.n u (d.time x)
  change ((z.1.2 : Z p.n c.r) + -shift z.1.1) + - -shift a =
    z.1.2 - shift z.1.1 + shift a
  abel

lemma read (hb : FitsBand c.T b) {R} (hr : Radius c R) :
    f.Reads F C f.positive.flip b p R (-p.u) d.spool
      (fun i => hide V p.n (f.v _ _ i) d.time) := by
  have h := pivot_close d.jig.slot (f.pix _ b) d.lit (d.plain_bias b) d.jig.film_dist
  refine (d.ticket hb hr).2.reads (d.jig.venue hb) hr (by norm_num)
    (h.trans ?_) d.route (fun i ↦ d.deliver _)
  tropical [d.jig.big.start,d.jig.error_pos]


lemma score (b : Band) :
    dist ((d.slot b).adjoin (d.plain b) d.jig.film)
      ((d.slot b).play (C.tag ((Port.left V _).trans (.left _ _)) (-p.u))) ≤
        c.k * p.error := by
  rw [C.tag_trans, Screen.play_run, ← Screen.adjoin_zero]
  apply (dist_triangle _ ((d.slot b).adjoin (d.plain b) (0 : S.Flag d.grid)) _).trans
  rw [Screen.dist_adjoin_right, Screen.dist_adjoin_left]
  refine (add_le_add
    ((mul_le_of_le_one_left dist_nonneg (Rack.rank_le_one _)).trans d.jig.film_dist)
    (d.plain_bias b)).trans ?_
  tropical [d.jig.big.start,d.jig.error_pos,c.cast_k]

end Bow

lemma Setup.negative (h : Setup F C f) (mesh : Mesh c)
    (p : c.Plan) (hp : p.Deep) (V : Alphabet) (u : V → ℝ)
    (hn : Negative c.k c.T p.N p.J V u) :
    ∃ spool, ∀ (b : Band), FitsBand c.T b → ∀ R, Radius c R →
      f.Reads F C f.positive.flip b p R (-p.u) spool
        (fun i => Stage.hide V p.n (f.v _ _ i) u) := by
  obtain ⟨w,hw⟩ := h.good.paint p
  obtain ⟨y,hy⟩ := mesh
  obtain ⟨d,rfl⟩ := Bow.make (w := w) (y := y) ⟨h,hw,hp,hy⟩ hn
  exact ⟨d.spool, fun _ hb _ hr ↦ d.read hb hr⟩

omit [Noise.Channels] in
lemma Tempo.Plan.u_single {p : c.Plan} (h : p.J = 1) : p.u = (√(log p.N))⁻¹ := by
  simp [Tempo.Plan.u, h, one_div]


variable {M : Mission} {L : Stage M} {D m : ℕ} {T : ℝ}

namespace Bow
variable {p : (tempo M D m T).Plan}
    {w : (Frame.tiles L D m T).Paint p} {y : YKit M.r} {V : Alphabet}
    (d : Bow L.F L.C w y V)

def hideSensor : L.HideSensor p.n V where
  W := p.mask
  O := y.outer
  pad := d.plain
  residue := d.jig.film
  coarse := d.jig.hint

lemma good (h : p.J = 1) :
    d.hideSensor.Good d.time (tempo M D m T).k T p.N where
  close {b} _ := by rw [← Tempo.Plan.u_single h]; exact d.score b
  coarse := d.jig.hint_close
  steady := d.jig.film_steady
  budgetPlain hb := (d.jig.venue hb).budget fun _ hr ↦ (d.ticket hb hr).1
  budgetCall hb := (d.jig.venue hb).budget fun _ hr ↦
    (d.ticket hb hr).2.exact_target (d.jig.venue hb) hr (by norm_num)

end Bow

lemma Setup.hide (h : Setup L.F L.C (Frame.tiles L D m T))
    (mesh : Mesh (tempo M D m T))
    (n N : ℕ) [NeZero n] (hr : DeepRange (tempo M D m T).k T n N 1)
    (V : Alphabet) (u : V → ℝ) (hu : Negative (tempo M D m T).k T N 1 V u) :
    ∃ d : L.HideSensor n V, d.Good u (tempo M D m T).k T N := by
  let := deep_neZero hr
  obtain ⟨w,hw⟩ := h.good.paint (h.big.plan hr)
  obtain ⟨y,hy⟩ := mesh
  obtain ⟨d,rfl⟩ := Bow.make (w := w) (y := y) ⟨h,hw,hr,hy⟩ hu
  exact ⟨d.hideSensor, d.good rfl⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
