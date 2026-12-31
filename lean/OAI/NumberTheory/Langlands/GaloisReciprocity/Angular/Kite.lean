module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Angular.Studio
import OAI.Analysis.Langlands.Growth.Tropical
import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps

/-!
# Positive operands
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
open Real Tiles Tiles.Stage

variable {K : Sky} {S : Static} {c : Tempo} {F : Surface K S} {C : Climate S}
  {f : Frame c K} {s : Side} {b : Band}


lemma Sounds.change {A : Alphabet} {X U : Type}
    [Finite X] [Nonempty X] [Finite U] [Nonempty U] {t : ℝ} {x : S.Flag A}
    {g k : A → U → X} (hs : Sounds C t x g) (h : ∀ a u, g a u = k a u) :
    Sounds C t x k :=
  (show g = k from funext fun a ↦ funext (h a)) ▸ hs

section
variable {A D : Alphabet} {X : Type} [Finite X] [AddCommGroup X] [Noise.Channels]

lemma hum_shear (h : C.Valid) {t : ℝ} (ht : 0 ≤ t) (n : Pos.Noise X)
    {p : Port A D} {q : Port (.ofFinite X) D} (hp : p.Apart q)
    (r : Port (.ofFinite X) D) (o : A → X)
    (hr : ∀ a, r.get a = (q.get a : X) + o (p.get a)) :
    C.tag p t + S.run r (hum C t n) = C.tag p t + S.run q (hum C t n) := by
  let g : Equiv.Perm (A.prod (.ofFinite X)) :=
    steer (B := .ofFinite X) (fun a => Equiv.addRight (o a))
  let u := (pull g).trans hp.pair
  let p' := (Port.left _ _).trans u
  let q' := (Port.right _ _).trans u
  have s (l : Port (.ofFinite X) D) := (sounds_hum n C t).run h l
  have hr' : r.get = q'.get := funext hr
  have h1 : C.tag p t = C.tag p' t := h.tag_eq_hot ht (fun _ _ ↦ Iff.rfl)
  have h2 : S.run r (hum C t n) = S.run q' (hum C t n) :=
    (s r).unique (by rw [hr']; exact s q')
  nth_rw 1 [h1]
  rw [h2]
  have hp' : p'.Apart q' := (Port.apart _ _).post u
  apply ((sounds_hum n C t).join_tag h hp' ht).unique
  refine (((sounds_hum n C t).join_tag h hp ht).out h g).change ?_
  intro a z
  exact Prod.ext rfl (add_right_comm (q.get a : X) _ _)

end

section
variable {N d J : ℕ}

lemma trace_add (x y : W N d J) : Pos.trace (x+y) = Pos.trace x + Pos.trace y := by
  ext
  simp [Pos.trace, Finset.sum_add_distrib]

lemma trace_sub (x y : W N d J) : Pos.trace (x-y) = Pos.trace x - Pos.trace y :=
  eq_sub_iff_add_eq.mpr (by rw [← trace_add,sub_add_cancel])

lemma dye_mul (k l : Fin d → (Tint N)ˣ) (x : W N d J) :
    dye (k*l) x = dye k (dye l x) := by
  funext i j
  exact mul_assoc (k i : Tint N) (l i : Tint N) (x i j)

end

variable {p : c.Plan} {w : f.Paint p} {y : YKit c.r} {V : Alphabet}

/-- Equipment for positive probes. -/
structure Kite (F : Surface K S) (C : Climate S) (w : f.Paint p) (y : YKit c.r)
    (V : Alphabet) where
  jig : Jig F C w y
  encode : V ≃ Z p.N p.J
  kit : Pos.Kit p.N c.d p.J
  noise : kit.Good c.L

abbrev Tempo.Plan.Swatches (p : c.Plan) := Fin c.d → (Tint p.N)ˣ

namespace Kite
variable (d : Kite F C w y V)

abbrev tape (_ : Kite F C w y V) := p.mask.prod V
abbrev grid (_ : Kite F C w y V) := y.frame p.n
abbrev roll := d.tape.prod d.grid

lemma make (j : Jig F C w y) (e : V ≃ Z p.N p.J) :
    ∃ d : Kite F C w y V, d.encode = e := by
  obtain ⟨P,h⟩ := j.mesh.noise j.scale.bigN j.scale.small
  exact ⟨⟨j,e,P,h⟩,rfl⟩

def bar (k : p.Swatches) : Port p.cycles d.tape where
  get x := d.encode x.2 - Pos.trace (dye k x.1)
  put x z := (x.1, d.encode.symm ((z : Z p.N p.J) + Pos.trace (dye k x.1)))
  get_put := by simp
  put_get := by simp
  put_put _ _ _ := rfl

def buzz (t : Bool) (k : p.Swatches) : S.Flag d.tape :=
  S.run (d.bar k) (hum C p.u (d.kit.z t))

def burst (t : Bool) (k : p.Swatches) : S.Flag p.mask :=
    rename (dye k).toEquiv (hum C p.u (d.kit.w t))

def code (t : Bool) (k : p.Swatches) (i : f.Pane s b) :=
    d.buzz t (k * (w.packet _ _ i).β)

def cool (_ : Kite F C w y V) := C.thermal p.mask (-(p.u+p.u))
def warm (_ : Kite F C w y V) := C.thermal p.mask p.u

variable [Noise.Channels]

lemma buzz_sounds (t k) : Sounds C p.u (d.buzz t k)
    (fun a ↦ (d.kit.z t).read ((d.bar k).get a)) :=
  (sounds_hum ..).run d.jig.climate _

lemma burst_sounds (t k) : Sounds C p.u (d.burst t k)
    (fun a ↦ (d.kit.w t).read (dye k a)) :=
  (sounds_hum ..).rename d.jig.climate _

lemma buzz_bias (t k) : dist (d.buzz t k) (C.tag (d.bar k) p.u) ≤ c.M^20*p.error := by
  rw [buzz, Climate.tag, Rack.dist_run]
  exact d.jig.hum_bias _ (d.jig.big.z_cost d.noise t)

lemma burst_bias (t k) : dist (d.burst t k) d.warm ≤ c.M^20*p.error := by
  rw [burst, warm, ← rename_thermal d.jig.climate (dye k).toEquiv,
    rename, rename, Rack.dist_run]
  exact d.jig.hum_bias _ (d.jig.big.w_cost d.noise t)


omit [Noise.Channels] in
include d in
private lemma tail {A B : Alphabet} {x : S.Flag A} (h : Inn C x)
    (l : Port B A) (hb : bulk B ≤ c.M^2 * p.width)
    (hx : dist x (C.tag l p.u) ≤ c.M^20*p.error) :
    Tail x (c.M^100) := by
  apply (h.tail d.jig.climate).mono
  refine (mul_le_mul_of_nonneg_left
    ((dist_triangle ..).trans (add_le_add_left hx _)) (by norm_num)).trans ?_
  rw [size_tag d.jig.climate]
  tropical [abs_of_pos d.jig.u_pos,p.u_eq,hb,p.width_one d.jig.big.T_one,d.jig.big.start,
    bulk_nonneg B,d.jig.err_one,d.jig.error_pos]

lemma buzz_tail (t k) : Tail (d.buzz t k) (c.M^100) :=
  d.tail (d.buzz_sounds t k).inn (d.bar k)
    (p.bulk_circle.trans_le (by tropical [p.width_one d.jig.big.T_one,d.jig.big.start]))
    (d.buzz_bias ..)

lemma burst_tail (t k) : Tail (d.burst t k) (c.M^100) :=
  d.tail (d.burst_sounds t k).inn (.refl _) d.jig.mask_bulk
    (by rw [C.tag_refl]; exact d.burst_bias ..)

omit [Noise.Channels] in
lemma cool_tail : Tail d.cool (c.M^10) :=
  d.jig.mask_thermal (by rw [abs_neg, ← two_mul, abs_of_pos (by tropical [d.jig.u_pos])])

omit [Noise.Channels] in
lemma warm_tail : Tail d.warm (c.M^10) :=
  d.jig.mask_thermal (by rw [abs_of_pos d.jig.u_pos]; tropical [d.jig.u_pos])


private def booth : Port (p.mask.prod p.mask) (p.mask.prod d.tape) where
  get x := (x.1, x.2.1)
  put x a := (a.1, a.2, x.2.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

private def balcony : Port d.tape (p.mask.prod d.tape) where
  get x := (x.1, x.2.2)
  put x a := (a.1, x.2.1, a.2)
  get_put _ _ := rfl
  put_get _ := rfl
  put_put _ _ _ := rfl

private lemma patch (P : Packet p.N c.d) (k : p.Swatches) (t : Bool) :
    S.run d.booth (C.tag P.graph p.u) + S.run d.balcony (d.buzz t k)
    + C.tag (.left _ _) (-p.u) =
    S.run (.right _ _) (d.buzz t (k*P.β)) := by
  let g := P.graph.trans d.booth
  let q := (d.bar (k*P.β)).trans (.right p.mask _)
  let r := (d.bar k).trans d.balcony
  have hp : g.Apart q := fun _ _ _ ↦ rfl
  have ho : C.tag (.left _ _) (-p.u) = C.tag g (-p.u) := by
    refine d.jig.climate.tag_eq_cold (neg_nonpos.mpr d.jig.u_pos.le) ?_
    rintro ⟨a,z⟩ ⟨b,u⟩
    rw [Port.orbit_left]
    change z = u ↔ ((b : W p.N c.d p.J) - P.paint u.1 + P.paint z.1, z) = (b, u)
    exact ⟨by rintro rfl; simp, fun e ↦ congrArg Prod.snd e⟩
  let a := hum C p.u (d.kit.z t)
  rw [ho, ← C.tag_trans, buzz,buzz, ← Rack.run_trans, ← Rack.run_trans]
  change C.tag g _ + S.run r a + _ = S.run q a
  have he : C.tag g p.u + S.run r a = C.tag g p.u + S.run q a := by
    refine hum_shear d.jig.climate d.jig.u_pos.le _ hp _ (fun z ↦ -Pos.trace (dye k z)) ?_
    intro x
    change d.encode x.2.2 - Pos.trace (dye k x.1) =
      d.encode x.2.2 - Pos.trace (dye (k*P.β) x.2.1) +
        -Pos.trace (dye k ((x.1 : W p.N c.d p.J) - dye P.β x.2.1))
    rw [map_sub,trace_sub,dye_mul]
    abel
  rw [he,peel d.jig.climate hp]

lemma circuit (t : Bool) (k : p.Swatches) :
    Circuit C w (fun i : f.Pane s b ↦ d.code t k i) := by
  refine ⟨_, .right _ _, d.booth, S.run d.balcony (d.buzz t k),
    C.tag (.left _ _) (-p.u), (Tail.run_iff _).mpr (d.buzz_tail ..), ?_,
    fun i ↦ (d.patch _ _ _).symm⟩
  apply (Tail.run_iff _).mpr
  refine (d.jig.mask_thermal ?_).mono (by tropical [d.jig.big.start])
  rw [abs_neg, abs_of_pos d.jig.u_pos]; tropical [d.jig.u_pos]

end Kite

end OAI.NumberTheory.Langlands.GaloisReciprocity.Angular
