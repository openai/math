module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Poster
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Weave
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor.Halo

/-! Change of registers when including a new marker. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Lab
open scoped Ac

variable {R : Arith} (r : Regs finiteKit.groupoid R) (X : Row R.B)
  {A B : Alphabet}

/-- Register with the drum fixed. -/
abbrev cabin (r : Regs finiteKit.groupoid R) (X : Row R.B) (A : Alphabet) : Row R.B :=
  X * r.row A

theorem sleeve_gen (g : Gate A B) :
    (sleeve r X g).bdlGen.hom = X.bdl.gen ◁ₐ (r.iso g).bdlGen.hom := by
  change R.gen.map (tMap (aid X.obj) (r.iso g).hom) = _
  rw [R.gen_map_tMap, R.gen.map_aid]
  rfl

theorem fold_gen (A B : Alphabet) :
    (fold r X A B).bdlGen.hom =
      (tAssoc X.bdl.gen (r.tile A).gen (r.tile B).gen).hom ≫ₐ
        (X.bdl.gen ◁ₐ (r.mulIso A B).bdlGen.hom) := by
  change R.gen.map ((tAssoc ..).hom ≫ₐ tMap (aid X.obj) (r.mulIso A B).hom) = _
  rw [R.gen.map_seq, R.gen_map_tAssoc_hom, R.gen_map_tMap, R.gen.map_aid]
  rfl

theorem weave_sleeve (g : Gate A B) (u : (cabin r X A).bdl.Cut) :
    r.weave X.bdl g.port u = (sleeve r X g).bdlGen.hom.push u := by
  rw [Regs.weave_gate, sleeve_gen]

theorem weave_fold (B : Alphabet) (u : (cabin r X A).bdl.Cut) :
    r.weave X.bdl (.left A B) u = (fold r X A B).bdlGen.hom.push (Sb.tensor u ⊤) := by
  rw [Regs.weave_left, fold_gen, Mor.seq_push]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! A pure marker signal in the presence of a drum. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Lab

variable {R : Arith} [LMS.CompletionTheory.{0}] {v : R.Place}
  (r : Regs finiteKit.groupoid R) (X : Row R.B)
  {A B : Alphabet}

def echo (x : v.system (r.row A)) : v.system (cabin r X A) :=
  v.system.mul 0 x

theorem echo_dist_zero (x : v.system (r.row A)) :
    dist (echo r X x) 0 = dist x 0 :=
  (congrArg _ (v.system.mul_zero_zero X (r.row A)).symm).trans
    (v.system.dist_mul_right _ _ _)

theorem route_right (A : Alphabet) (y : v.system (r.row B)) :
    route r (.right A B) y = v.system.act (r.mulIso A B) (v.system.mul 0 y) := by
  rw [route, Port.bind_right]
  let e := (Row.Iso.mulComm (r.row B) (r.row A)).trans (r.mulIso A B)
  exact (Port.sys_mk v e y).trans (by
    unfold e
    rw [v.system.act_trans, v.system.act_mulComm])

theorem echo_gate (g : Gate A B) (x : v.system (r.row A)) :
    echo r X (route r g.port x) = v.system.act (sleeve r X g) (echo r X x) := by
  rw [route_gate, echo, echo, sleeve, v.system.act_mul, v.system.act_zero]

theorem echo_pair (x : v.system (r.row A)) (y : v.system (r.row B)) :
    echo r X (v.system.act (r.mulIso A B) (v.system.mul x y)) =
      tandem v.system r X (echo r X x) y := by
  rw [echo, tandem, echo, fold, v.system.act_trans, v.system.act_mulAssoc,
    v.system.act_mul, v.system.act_zero]

theorem echo_left (B : Alphabet) (x : v.system (r.row A)) :
    echo r X (route r (.left A B) x) = tandem v.system r X (echo r X x) 0 := by
  rw [route_left, echo_pair]

theorem echo_right (A : Alphabet) (y : v.system (r.row B)) :
    echo r X (route r (.right A B) y) = tandem v.system r X 0 y := by
  rw [route_right, echo_pair, echo, v.system.mul_zero_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

/-! Echo charge padding. -/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor

open ArithmeticIntersections Arith GaloisReciprocity
open Lab

namespace Halo

variable {R : Arith} [LMS.CompletionTheory.{0}] {v : R.Place} (h : Halo v)

/-- Transport the Busemann test data through an isometry preserving zero. -/
theorem map_value {A B : Row R.B} (dim : B.dim = A.dim)
    (f : v.system A → v.system B) (hf : Isometry f) (zero : f 0 = 0)
    {u : A.bdl.Cut} {u' : B.bdl.Cut} (ray : ∀ t, h.ray B u' t = f (h.ray A u t))
    (z : v.system A) :
    h.value B u' (f z) = h.value A u z :=
  h.match_value dim (fun t => by rw [ray, ← zero, hf.dist_eq]) (by rw [← zero, hf.dist_eq])
    fun t => by rw [ray, hf.dist_eq]

variable (r : Regs finiteKit.groupoid R) (X : Row R.B)
  {A B : Alphabet}

def fee (x : v.system (r.row A)) (u : (cabin r X A).bdl.Cut) : ℝ :=
  h.value (cabin r X A) u (echo r X x)

omit [LMS.CompletionTheory] in
private theorem dim : (cabin r X B).dim = (cabin r X A).dim := by
  simp [cabin, r.dim]

theorem ray_gate (g : Gate A B) (u : (cabin r X A).bdl.Cut) (t : ℝ) :
    h.ray (cabin r X B) (r.weave X.bdl g.port u) t =
      v.system.act (sleeve r X g) (h.ray (cabin r X A) u t) := by
  rw [weave_sleeve, h.act]

theorem ray_left (B : Alphabet) (u : (cabin r X A).bdl.Cut) (t : ℝ) :
    h.ray (cabin r X (A.prod B)) (r.weave X.bdl (.left _ _) u) t =
      tandem v.system r X (h.ray (cabin r X A) u t) 0 := by
  rw [weave_fold, h.act, h.extend, tandem]

private theorem fee_gate (g : Gate A B) (x : v.system (r.row A))
    (u : (cabin r X A).bdl.Cut) :
    h.fee r X (route r g.port x) (r.weave X.bdl g.port u) = h.fee r X x u := by
  rw [fee, echo_gate]
  exact h.map_value (dim ..) _ (v.system.isometry_act _) (v.system.act_zero _)
    (h.ray_gate r X g u) _

private theorem fee_left (B : Alphabet) (x : v.system (r.row A))
    (u : (cabin r X A).bdl.Cut) :
    h.fee r X (route r (.left A B) x) (r.weave X.bdl (.left A B) u) = h.fee r X x u := by
  rw [fee, echo_left]
  refine h.map_value (dim ..) (fun z => tandem v.system r X z 0) ?_ ?_ (h.ray_left r X B u) _
  · exact (v.system.isometry_act _).comp (v.system.isometry_mul_left _ _)
  · rw [tandem, v.system.mul_zero_zero, v.system.act_zero]

theorem fee_route (p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A B) (x : v.system (r.row A))
    (u : (cabin r X A).bdl.Cut) :
    h.fee r X (route r p x) (r.weave X.bdl p u) = h.fee r X x u := by
  obtain ⟨_, g, rfl⟩ := p.exists_gate
  rw [route_trans, Regs.weave_trans, h.fee_gate, h.fee_left]

private theorem fee_split (x : v.system (r.row B)) (hx : v.system.Centered x)
    (u : (cabin r X A).bdl.Cut) :
    h.fee r X (route r (.right A B) x) (r.weave X.bdl (.left A B) u) = 0 := by
  apply h.value_zero
  intro t
  rw [h.ray_left, echo_right]
  have zero : tandem v.system r X (A := A) (B := B) 0 0 = 0 := by
    rw [tandem, v.system.mul_zero_zero, v.system.act_zero]
  rw [← zero]
  unfold tandem
  simp only [v.system.dist_act, v.system.dist_mul_right, v.system.dist_mul_left]
  exact h.cross _ _ _ x hx

theorem fee_apart {D : Alphabet} {p : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port A D} {q : _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Port B D} (e : p.Apart q)
    (x : v.system (r.row B)) (hx : v.system.Centered x) (u : (cabin r X A).bdl.Cut) :
    h.fee r X (route r q x) (r.weave X.bdl p u) = 0 := by
  calc
    _ = h.fee r X (route r ((Port.right _ _).trans e.pair) x)
        (r.weave X.bdl ((Port.left _ _).trans e.pair) u) := by
          rw [e.left_pair, e.right_pair]
    _ = _ := by rw [route_trans, Regs.weave_trans, h.fee_route, h.fee_split r X x hx]

end Halo
end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Rotor
