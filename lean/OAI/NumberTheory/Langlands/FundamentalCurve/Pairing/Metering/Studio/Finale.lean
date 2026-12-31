module

public import OAI.NumberTheory.Langlands.Studio

/-!
# Eliminating references and alignment on all powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Studio

open Analysis.Langlands

open Forms CategoryTheory HeckeLFunctions CompactlySupported

attribute [local instance low] InnerProductSpace.complexToReal

variable {k : Type} [Field k] {K : Kit k}
  (d : C_c(K.G.Pt, ℝ) →ₗ[ℝ] ℝ)

open TimeGroup Permission Patina
open scoped PTensor

variable (p : C_c(K.G.Pt, ℝ))
variable {U V : Set K.G.Z} (hU : IsOpen U) (hV : IsOpen V)
variable {P Q R : Permission K.G.Z}

local notation "pc" => pair U hU
local notation "pv" => pair V hV
local notation "bare" => single K.G.Z
local notation "S₂" => Fin 2
local notation "Fib" => K.H ⊗π[ℝ] K.H

/-! Balanced graph pieces; transport across embeddings and swap. -/

section

def raw (P : Permission K.G.Z) (q : PairIdx P.n) (t : Fib) (b : CcOn (P.perm q)) :
    Spot K P :=
  (Tens.pair q.i q.j t, P.graph _ q b)

def scene (P : Permission K.G.Z) (q : PairIdx P.n) (t : Fib) (b : CcOn (P.perm q)) :
    Spot K P :=
  raw P q t b - salary p P q.i (graphMu b.val) - salary p P q.j (graphNu b.val)

abbrev two := PairIdx.two

lemma ten_leg (f : P ⟶ Q) (a : Fin Q.n) (A : Fin P.n) (ha : f.sub.label a = ⟨A, 1⟩)
    (x : K.H) :
    K.H.pullLegs f.sub (Legs.single ℝ a x) = Legs.single ℝ A x := by
  change K.H.pullLegs _ (Legs.single ℂ a x) = Legs.single ℂ A x
  rw [K.H.pullLegs_single, ha, K.H.pull_one]
  rfl

lemma ten (f : P ⟶ Q) (a b : Fin Q.n) (A B : Fin P.n)
    (ha : f.sub.label a = ⟨A, 1⟩) (hb : f.sub.label b = ⟨B, 1⟩) (t : Fib) :
    K.H.pullTens f.sub (Tens.pair a b t) = Tens.pair A B t := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h g => simp [h, g]
  | tmul x y => rw [Tens.pair_tmul, Tens.pair_tmul, Harmonic.pullTens_mul,
      ten_leg f _ _ ha, ten_leg f _ _ hb]

lemma ten_comm {n : ℕ} (a b : Fin n) (t : Fib) :
    Tens.pair a b t = Tens.pair b a (PTensor.comm ℝ K.H K.H t) := by
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h g =>
      rw [map_add, map_add, map_add, h, g]
  | tmul x y => rw [PTensor.comm_tmul, Tens.pair_tmul, Tens.pair_tmul, PSquare.mul_comm]

variable [ContinuousConstSMul K.G.Z K.G.Pt] [K.G.DivPull]

lemma place (f : P ⟶ Q) (r : PairIdx Q.n) (q : PairIdx P.n)
    (hi : f.sub.label r.i = ⟨q.i, 1⟩) (hj : f.sub.label r.j = ⟨q.j, 1⟩)
    (t : Fib) (b : CcOn (Q.perm r)) (c : CcOn (P.perm q)) (e : c.val = b.val) :
    through K f (scene p Q r t b) = scene p P q t c := by
  rw [scene, scene, through_sub, through_sub, through_salary p _ _ _ hi,
    through_salary p _ _ _ hj, e]
  suffices through K f (raw Q r t b) = raw P q t c from by rw [this]
  refine Prod.ext (ten f _ _ _ _ hi hj _) ?_
  change K.G.divPull f (Q.graph _ r b) = P.graph _ q c
  have a := (K.G.divPull_spec f).graph_lt r b
  rw [hi, hj] at a
  obtain ⟨c', f', eq⟩ := a q.lt
  rw [f']
  exact congrArg (P.graph _ q) (Subtype.ext (by ext; simpa [e] using eq _))

lemma invert (f : P ⟶ Q) (r : PairIdx Q.n) (q : PairIdx P.n)
    (hi : f.sub.label r.i = ⟨q.j, 1⟩) (hj : f.sub.label r.j = ⟨q.i, 1⟩)
    (t : Fib) (b : CcOn (Q.perm r)) :
    ∃ c : CcOn (P.perm q), Patina.Twin b.val c.val ∧
      through K f (scene p Q r t b) = scene p P q (PTensor.comm ℝ K.H K.H t) c := by
  have a := (K.G.divPull_spec f).graph_gt r b
  rw [hi, hj] at a
  obtain ⟨c, f', eq⟩ := a q.lt
  have tw : Patina.Twin b.val c.val := fun z => by simpa using eq z
  have raw_eq : through K f (raw Q r t b) =
      raw P q (PTensor.comm ℝ K.H K.H t) c :=
    Prod.ext ((ten f _ _ _ _ hi hj _).trans (ten_comm ..)) f'
  refine ⟨c, tw, ?_⟩
  rw [scene, scene, through_sub, through_sub, through_salary p _ _ _ hi,
    through_salary p _ _ _ hj, raw_eq, tw.mu, tw.symm.mu]
  exact sub_right_comm (raw P q _ c) _ _

open Context

/-- Placement on any oriented pair. -/
def toPair {U : Set K.G.Z} (hU : IsOpen U) (P : Permission K.G.Z)
    (x y : Label P.ctx) (h : ∀ z ∈ U, P.Allowed x (z • y)) :
    P ⟶ pair U hU :=
  ⟨toFree (fun i => if i = 0 then x else y), by
    rw [respect_iff]; intro q z hz
    obtain rfl : q = two := @Subsingleton.elim (PairIdx 2) _ _ _
    exact h z hz⟩

def perch (q : PairIdx P.n) (sub : U ⊆ P.perm q) : P ⟶ pc :=
  toPair hU P ⟨q.i, 1⟩ ⟨q.j, 1⟩ fun z hz => by
    rw [allowed_lt (by exact q.lt)]
    change 1⁻¹ * (z * 1) ∈ P.perm q
    simpa using sub hz

def swap (e : ∀ z ∈ U, z⁻¹ ∈ V) : pv ⟶ pc :=
  toPair hU pv ⟨two.j, 1⟩ ⟨two.i, 1⟩ fun z hz => by
    rw [allowed_gt (by exact two.lt)]
    change (z * 1)⁻¹ * 1 ∈ V
    simpa using e z hz

lemma swap_through {t : Fib} {b : CcOn U} (hit : Hit K.H t b.val)
    (e : ∀ z ∈ U, z⁻¹ ∈ V) (e' : ∀ z ∈ V, z⁻¹ ∈ U) :
    ∃ s, ∃ c : CcOn V, Hit K.H s c.val ∧
      through K (swap hV hU e') (scene p pv two s c) = scene p pc two t b := by
  obtain ⟨c, tw, -⟩ := invert p (swap hU hV e) two two rfl rfl t b
  refine ⟨_, c, tw.hit hit, ?_⟩
  obtain ⟨b', tw', eq⟩ := invert p (swap hV hU e') two two rfl rfl (PTensor.comm ℝ K.H K.H t) c
  have : b' = b := Subtype.ext (by ext z; exact (tw' z).trans (tw.symm z).symm)
  rw [eq, PTensor.comm_comm, this]

end

/-! Eliminating references. -/

section

def focus (P : Permission K.G.Z) (j : Fin P.n) : P ⟶ bare :=
  ofLabel (P.ctx.coord j)

variable [Points k] [ContinuousConstSMul K.G.Z K.G.Pt] [K.G.DivPull]
variable {m : Metering K} {d p} (S : Studio m d p)

private lemma decant {f} (hf : f ∉ U)
    {t} {b : CcOn U} (hit : Hit K.H t b.val) :
    let x := scene p pc two t b
    x - through K (snap hU hf) x ∈ S.lit pc := by
  let y : Spot K pc := raw pc two t b - salary p pc two.i (graphMu b.val)
  let r := graphNu b.val
  change y - salary p pc two.j r - through K _ (y - salary p pc two.j r) ∈ _
  rw [through_sub, through_salary p (snap hU hf) two.j two.j (snap_1 hU hf), sub_sub_sub_cancel_right (a := y)]
  have e : y = (Tens.pair two.i two.j t, tilt K hU p b) := Prod.ext (sub_zero _) rfl
  rw [e]
  exact S.refCmp hU hf t b hit

omit [K.G.DivPull] in
private lemma slip {x y z : Spot K P} (xy : x-y ∈ S.lit P) (yz : y-z ∈ S.lit P) :
    x-z ∈ S.lit P := by
  rw [← sub_add_sub_cancel x y z]
  exact (S.lit P).add_mem xy yz

private lemma tinted {f} (hf : f ∉ U) {t} {b : CcOn U} (hit : Hit K.H t b.val) :
    ∃ r, scene p pc two t b - salary p pc two.j r ∈ S.lit pc := by
  let x := scene p pc two t b
  obtain ⟨r, hr⟩ := S.reduce (through K (peg hU hf) x)
  have h := S.transfer (focus pc two.j) hr
  rw [through_sub, through_salary p _ 0 two.j (by rfl), ← through_comp] at h
  exact ⟨_, S.slip (S.decant hU hf hit) h⟩

private lemma square {f g} (hf : f ∉ U) (hg : g ∉ U) (ne : scale f ≠ scale g)
    {t} {b : CcOn U} (hit : Hit K.H t b.val) :
    scene p pc two t b ∈ S.lit pc := by
  obtain ⟨r, hr⟩ := S.tinted hU hf hit
  let V := (·⁻¹) ⁻¹' U
  have hV : IsOpen V := hU.preimage continuous_inv
  have e : ∀ z ∈ U, z⁻¹ ∈ V := by simp [V]
  have e' : ∀ z ∈ V, z⁻¹ ∈ U := fun _ => id
  obtain ⟨s, c, gold, eq⟩ := swap_through p hU hV hit e e'
  obtain ⟨a, ha⟩ := S.tinted hV (show f⁻¹ ∉ V by simpa [V]) gold
  have h := S.transfer (swap hV hU e') ha
  rw [through_sub, through_salary p (swap hV hU e') two.j two.i (by rfl), eq] at h
  exact S.compare hU hf hg ne _ a r h hr

/-- The balanced graph piece is aligned. -/
lemma lit_scene (q : PairIdx P.n) (t) (b : CcOn (P.perm q)) (hit : Hit K.H t b.val) :
    scene p P q t b ∈ S.lit P := by
  let time (z : K.G.Z) := z.1.toAdd
  have ct : Continuous time := by unfold time; fun_prop
  obtain ⟨u, bd⟩ := (b.val.hasCompactSupport.image ct).bddAbove
  let a := u+1
  let U := P.perm q ∩ time ⁻¹' Set.Iio a
  have hU : IsOpen U := (P.isOpen q).inter (isOpen_Iio.preimage ct)
  let c : CcOn U := ⟨b.val, fun z hz => ⟨b.property hz, (bd ⟨z, hz, rfl⟩).trans_lt (lt_add_one _)⟩⟩
  let z (x : ℝ) : K.G.Z := (Multiplicative.ofAdd x, 1)
  have out {x} (hx : a ≤ x) : z x ∉ U := fun h => hx.not_gt h.2
  have ne : scale (z a) ≠ scale (z (a+1)) := (Real.exp_lt_exp.mpr (lt_add_one a)).ne
  have h := S.square hU (out le_rfl) (out (lt_add_one _).le) ne (b := c) hit
  let F := perch hU q Set.inter_subset_left
  have h' := S.transfer F h
  rwa [place p F two q rfl rfl t c b rfl] at h'

end

/-! Assembly of all powers. -/

def garnet (P : Permission K.G.Z) (i : Fin P.n) (t : PSquare ℝ K.H) (a : C_c(K.G.Pt, ℝ)) :
    Spot K P :=
  (Tens.single i t, P.unary _ i a)

lemma charge (i : Fin P.n) (t : PSquare ℝ K.H) :
    PSquare.trace (Tens.single i t) = PSquare.lift (innerSL ℝ) t := by
  have h : PSquare.trace (E := K.H) = PSquare.lift (innerSL ℝ) := by
    apply PSquare.ext
    intro x y
    rw [PSquare.lift_mul _ (fun u v => real_inner_comm v u), PSquare.trace_mul]
    rfl
  rw [← h]
  exact PSquare.trace_map_of_isometry (E := K.H) (F := Legs _ K.H)
    (Legs.single ℝ i) (Legs.isingle ℝ i).isometry _

lemma through_garnet [ContinuousConstSMul K.G.Z K.G.Pt] [K.G.DivPull]
    (i : Fin P.n) (t : PSquare ℝ K.H) (a : C_c(K.G.Pt, ℝ)) :
    through K (focus P i) (garnet bare 0 t a) = garnet P i t a := by
  change (K.H.pullTens _ _, K.G.divPull _ ((bare).unary _ 0 a)) = _
  rw [K.G.divPull_unary, show (focus P i).sub.label 0 = ⟨i, 1⟩ from rfl, K.G.turn_one]
  refine Prod.ext ?_ rfl
  change K.H.pullTens (focus P i).sub (Tens.single 0 t) = Tens.single i t
  induction t with
  | closed => exact isClosed_eq (by fun_prop) (by fun_prop)
  | add _ _ h g => simp [h, g]
  | mul x y =>
      rw [Tens.single_mul, Tens.single_mul, Harmonic.pullTens_mul]
      simp only [ten_leg (focus P i) 0 i rfl]

def due (a : P.Dvs K.G.Pt) (i : Fin P.n) : C_c(K.G.Pt, ℝ) :=
  a.1 i + ∑ q : PairIdx P.n, ((if i = q.i then graphMu (a.2 q).1 • p else 0)
        + (if i = q.j then graphNu (a.2 q).1 • p else 0))

lemma due_deg (h : d p = 1) (a : P.Dvs K.G.Pt) (i : Fin P.n) :
    d (due p a i) = (wtP K.H d P a).1 i := by
  rw [wtP_fst]
  simp [due, apply_ite d, h]

lemma decomp (t : Tens P.n K.H) (a : P.Dvs K.G.Pt) :
    ∑ i, garnet P i (Tens.proj i t) (due p a i) +
      ∑ q, scene p P q (Tens.cross q.i q.j t) (a.2 q) = (t, a) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa [garnet, scene, raw, salary, Prod.fst_sum] using Tens.decomp t
  · funext i
    simp [garnet, scene, raw, salary, Prod.snd_sum, Prod.fst_sum, Pi.single_apply]
    rw [due, Finset.sum_add_distrib]
    abel
  · funext q
    simp [garnet, scene, raw, salary, Prod.snd_sum]
    rw [Fintype.sum_eq_single q]
    · rw [Pi.single_eq_same, sub_zero (a.2 q), sub_zero (a.2 q)]
    · intro g ne
      rw [Pi.single_eq_of_ne ne.symm]
      rw [sub_zero (0 : CcOn (P.perm q)), sub_zero (0 : CcOn (P.perm q))]

variable [Points k] [ContinuousConstSMul K.G.Z K.G.Pt] [K.G.DivPull]
variable {m : Metering K} {d p} (S : Studio m d p)

include S in
lemma align : m.AlignPowers d := by
  intro P t a matchW
  change (t, a) ∈ S.lit P
  rw [← decomp p]
  refine (S.lit P).add_mem ((S.lit P).sum_mem fun i _ => ?_) ((S.lit P).sum_mem fun q _ => ?_)
  · rw [← through_garnet]
    apply S.transfer
    rw [bare_iff]
    simp only [garnet]
    rw [charge (P := bare), unary_fst, Pi.single_eq_same,
      due_deg d p S.one, ← matchW, wtT_fst]
  · apply S.lit_scene
    unfold Hit
    rw [← wtT_snd, matchW, wtP_snd]

end OAI.NumberTheory.Langlands.FundamentalCurve.Pairing.Metering.Studio
