module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Flight
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Hide
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.PixelCrop
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Pixel.PixelOps
import OAI.Analysis.Langlands.Growth.Tropical

/-!
# Positive endgame
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


variable [Noise.Channels]

namespace Kite

variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r} {V : Alphabet}

variable (d : Kite F C w y V)

variable (θ : Fin p.J → ℝ)

def route : Port d.roll ((p.cycles.prod d.grid).prod p.mask) where
  get x := ((x.2,d.encode.symm x.1.1),x.1.2)
  put _ a := ((d.encode a.1.2,a.2),a.1.1)
  get_put _ _ := by simp
  put_get _ := by simp
  put_put _ _ _ := rfl

def offset (_ : Kite F C w y V) (θ : Fin p.J → ℝ) (v : Vec c.r)
    (z : y.outer) (i : Fin p.J) : ℝ :=
  p.N * θ i * (v ⬝ᵥ y.offset z)

omit [Noise.Channels] in
lemma offset_eq (v : Vec c.r) (z : d.grid) (i) :
    row p.N v (atPoint z.2) (θ i) (d.offset θ v z.1 i) =
      Pos.literal p.N y θ v z i := by
  rw [row,offset,Pos.literal,
    show y.point z = y.offset z.1 + atPoint z.2 from rfl,
    dotProduct_add,mul_add,add_comm]

omit [Noise.Channels] in
lemma deliver (v : Vec c.r) :
    S.run d.route (rename (d.beat θ v) (S.run (.left _ _) d.aim)) =
    S.run (.left _ _) (C.tag (read p.n p.N v θ y.outer (d.offset θ v)) p.u) := by
  rw [aim, ← C.tag_trans, rename_tag, ← C.tag_trans, ← C.tag_trans]
  refine d.jig.climate.tag_eq_hot d.jig.u_pos.le ?_
  intro x z

  let shift : d.grid → Z p.N p.J := Pos.literal p.N y θ v
  have he (u : p.cycles.prod d.grid) :
      (read p.n p.N v θ y.outer (d.offset θ v)).get u = (u.1 : Z p.N p.J) + shift u.2 :=
    funext fun i ↦ congrArg (u.1 i + ·) (d.offset_eq ..)
  change d.encode.symm (d.encode (d.encode.symm x.1.1) + shift x.1.2) =
      d.encode.symm (d.encode (d.encode.symm z.1.1) + shift z.1.2) ↔
    (read _ _ _ _ _ _).get x.1 = (read _ _ _ _ _ _).get z.1
  rw [Equiv.apply_symm_apply,Equiv.apply_symm_apply,d.encode.symm.injective.eq_iff,
    he,he]

lemma reads (hθ : ∀ j, p.N * |θ j| ≤ p.n * exp (-(c.k:ℝ) * c.T))
    (hb : FitsBand c.T b) {R} (hr : Radius c R) :
    f.Reads F C f.positive b p R p.u p.mask
      (fun i => read p.n p.N (f.v _ _ i) θ y.outer (d.offset θ (f.v _ _ i))) := by
  have h := pivot_close d.jig.slot (f.pix _ b) (d.lit θ)
    (d.plain_bias false _ b) (dist_self 0).le
  refine (d.takes hθ hb hr).reads (d.jig.venue hb) hr (by norm_num)
    (h.trans ?_) d.route (fun i ↦ d.deliver ..)
  tropical [d.jig.big.start,d.jig.error_pos]

end Kite

lemma Setup.deep (h : Setup F C f) (mesh : Mesh c) : f.Deep F C where
  negative := h.negative mesh
  positive p hp := by
    obtain ⟨w, hw⟩ := h.good.paint p
    obtain ⟨y, hy⟩ := mesh
    obtain ⟨d,_⟩ := Kite.make (F := F) (C := C) (w := w) (y := y)
      (V := p.cycles) ⟨h,hw,hp,hy⟩ (.refl _)
    exact ⟨y.outer,p.mask,h.big.box_k hy.good,
      fun θ hθ _ hb _ hr ↦ ⟨_,d.reads θ hθ hb hr⟩⟩

namespace Kite
variable {M : Mission} {L : Stage M} {D m : ℕ} {T : ℝ}
variable {p : (tempo M D m T).Plan}
    {w : (Frame.tiles L D m T).Paint p} {y : YKit M.r}
variable (d : Kite L.F L.C w y (circle p.N))

def sensor : L.Sensor p.N where
  W := p.mask
  key := p.Swatches
  root := 1
  echo := d.beacon
  code t k _ _ := d.code t k
  cool := d.cool
  warm := d.warm

structure Solo : Prop where
  one : p.J = 1
  single x i : d.encode x i = x

variable {d} (h : d.Solo)

omit [Noise.Channels] in
lemma Solo.u (h : d.Solo) : p.u = (√(log p.N))⁻¹ := p.u_single h.one

include h

lemma close (b : Band) :
    dist (d.sensor.pad true d.sensor.root .low b)
      ((L.slot .low b).play (L.tag (.right _ _) (√(log p.N))⁻¹)) ≤
        (tempo M D m T).k * √(T / log p.N) := by
  rw [← h.u]
  refine (d.plain_bias true _ b).trans ?_
  change _ ≤ (tempo M D m T).k * p.error
  tropical [d.jig.big.start,(tempo M D m T).cast_k,d.jig.error_pos]

variable (d)

private def drift (_ : Kite L.F L.C w y (circle p.N)) (θ : ℝ) (i : L.pane .high b) (z : y.outer) :=
  p.N * θ * (L.dir .high b M.d i ⬝ᵥ y.offset z)

omit [Noise.Channels] in
private lemma align (θ : ℝ) (i : L.pane .high b) :
    let e := (Lab.Gate.swap d.tape d.grid).port
    (pull (d.lit (fun _ => θ) i)).trans e =
      e.trans (pull (d.sensor.turn θ b (d.drift θ) i)) := by
  let a := d.lit (fun _ => θ) i
  let g := d.sensor.turn (n := p.n) θ b (d.drift θ) i
  have he (z : d.grid.prod d.tape) : a (z.2,z.1) = ((g z).2,(g z).1) := by
    refine Prod.ext (Prod.ext rfl ?_) rfl
    apply d.encode.injective
    funext j
    let v := L.dir .high b M.d i
    let s := fun _ : Fin p.J => θ
    change d.encode (d.encode.symm (d.encode z.2.2 + Pos.literal p.N y s v z.1)) j =
      d.encode ((z.2.2 : ZMod p.N) + row p.N v (atPoint z.1.2) (s j)
        (d.offset s v z.1.1 j)) j
    rw [Equiv.apply_symm_apply,Pi.add_apply,h.single,h.single,d.offset_eq]

  intro e
  let r := (pull a).trans e
  let r' := e.trans (pull g)
  have he' : r.get = r'.get := funext he
  have hi : Function.Injective r.get := a.injective.comp (Equiv.prodComm _ _).injective
  change r = r'
  ext
  apply hi
  rw [Port.get_put,he',Port.get_put]

omit [Noise.Channels] in
private lemma probe_eq (b : Band) (θ : ℝ) :
    d.sensor.probe (n := p.n) θ b (d.drift θ) =
      (L.slot .high b).run (Lab.Gate.swap d.tape d.grid).port (d.out (fun _ ↦ θ) b) := by
  let px := L.pix .high b
  let e := (Lab.Gate.swap d.tape d.grid).port
  let x := d.sensor.pad false d.sensor.root .high b
  let z := (L.slot .high b).run (.left _ d.grid) x
  have he : (L.slot .high b).run (.right d.grid _) x = (L.slot .high b).run e z :=
    (L.slot .high b).run_trans (.left _ _) e x
  apply px.flag_ext d.jig.slot
  intro i
  rw [out, pivot, Screen.adjoin_zero]
  change (px.proj _ i).flag (px.rotate _ ((L.slot .high b).run (.right d.grid _) x)) =
    (px.proj _ i).flag ((L.slot .high b).run e (px.rotate (d.lit (fun _ ↦ θ)) z))
  erw [Beam.flag_run,he,px.proj_rotate d.jig.slot,Beam.flag_run,px.proj_rotate d.jig.slot,
    rename, rename, ← Rack.run_trans, ← Rack.run_trans, d.align h θ i]

  rfl

lemma probes :
    ∃ O : Alphabet, log (Nat.card O) ≤ exp T ∧
      ∀ (θ : ℝ), p.N * |θ| ≤ p.n * exp (-((tempo M D m T).k : ℝ) * T) →
      ∀ (b : Band), FitsBand T b →
      ∃ o : L.pane .high b → O → ℝ,
        L.Budget (tempo M D m T).k T .high b (d.sensor.probe (n := p.n) θ b o) := by
  refine ⟨y.outer, (d.jig.big.box_k d.jig.mesh.good).trans d.jig.big.kT, ?_⟩
  intro θ hθ b hb
  refine ⟨d.drift θ, ?_⟩
  rw [d.probe_eq h]
  let v := d.jig.venue hb
  exact v.budget fun _ hr ↦
    ((d.takes (θ := fun _ ↦ θ) (fun _ ↦ hθ) hb hr).run _).exact_target v hr
      (by norm_num)

end Kite

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
