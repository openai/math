module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Period.Paint.PaintAnalytic
public import OAI.NumberTheory.Langlands.WeightMonodromy.WChip.Palette
public import OAI.NumberTheory.Langlands.WeightMonodromy.Sight.Probe
import OAI.NumberTheory.Langlands.BiproDefs

/-!
# Generators for probe arrows

Given a drift, certain readings by a chip can be represented as
probes with analytic coefficients. This file isolates the syntactic
part of the construction: `Spray` is just the operator predicate
"finite sum of paint operators with analytic coefficients, followed
by pure letters". This is stable under letter injections on either
side (naturality), and is exactly what we need to write probes.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN Period ArithmeticGeometry.Langlands.Adic Sight Analysis.Langlands.Square MT MeasureTheory
open scoped Ac TensorProduct

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
    {p : ℕ} [Fact p.Prime] {r : ℝ} (C : WChip G p .base r)
    {I : Type} [Fintype I] (σ : SimpleFunc Xi I)
    (d : Drift p)
    {T S : Type} [AddCommGroup T] [AddCommGroup S] [Finite T] [Finite S] [PPow p T]

def Spray (f : d.T.X → Mor (G.socket.cell T) (G.socket.cell S)) : Prop :=
  ∃ (J : Type) (_ : Fintype J) (a : d.T.X → J → I → AinfC p) (v : J → S →+ T),
    (∀ j i, d.T.AinfFn (fun x => a x j i)) ∧
    ∀ x, f x = ∑ j, C.paint σ T (a x j) ≫ₐ G.socket.castMap (v j)

namespace Spray

open ArithmeticGeometry.Langlands

theorem zero : C.Spray σ d (T := T) (S := S) (fun _ => 0) :=
  ⟨Empty, inferInstance, fun _ => Empty.elim, Empty.elim, fun j => j.elim, fun _ => by simp⟩

theorem painted {a : d.T.X → I → AinfC p} (ha : ∀ i, d.T.AinfFn (fun x => a x i)) :
    C.Spray σ d (fun x => C.paint σ T (a x)) :=
  ⟨Unit, inferInstance, fun x _ => a x, fun _ => AddMonoidHom.id _, fun _ => ha, fun _ => by
    simp [G.socket.castMap_id]⟩

variable {C σ d}
    {f g : d.T.X → Mor (G.socket.cell T) (G.socket.cell S)}

theorem congr (hf : C.Spray σ d f) (h : ∀ x, f x = g x) : C.Spray σ d g :=
  funext h ▸ hf

theorem add (hf : C.Spray σ d f) (hg : C.Spray σ d g) :
    C.Spray σ d (fun x => f x + g x) := by
  obtain ⟨J, _, a, v, ha, hf⟩ := hf
  obtain ⟨K, _, b, w, hb, hg⟩ := hg
  refine ⟨J ⊕ K, inferInstance, fun x => Sum.elim (a x) (b x), Sum.elim v w, ?_, ?_⟩
  · rintro (j|k)
    · exact ha j
    · exact hb k
  · intro x; dsimp only; rw [hf, hg, Fintype.sum_sum_type]; rfl

theorem sum {L : Type*} {s : Finset L}
    (f : L → d.T.X → Mor (G.socket.cell T) (G.socket.cell S))
    (h : ∀ j ∈ s, C.Spray σ d (f j)) :
    C.Spray σ d (fun x => ∑ j ∈ s, f j x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using (zero (T := T) (S := S) C σ d)
  | @insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h _ (Finset.mem_insert_self ..)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

variable {U : Type} [Finite U] [AddCommGroup U]

theorem post (hf : C.Spray σ d f) (w : U →+ S) :
    C.Spray σ d (fun x => f x ≫ₐ G.socket.castMap w) := by
  obtain ⟨J, j, a, v, ha, hf⟩ := hf
  exact ⟨J, j, a, fun j => (v j).comp w, ha, fun x => by
    simp only [hf, Mor.sum_seq, Mor.seq_assoc, Socket.castMap_comp]⟩

theorem pre [PPow p U] (hf : C.Spray σ d f) (w : T →+ U) :
    C.Spray σ d (fun x => G.socket.castMap w ≫ₐ f x) := by
  obtain ⟨J, j, a, v, ha, hf⟩ := hf
  exact ⟨J, j, a, fun j => w.comp (v j), ha, fun x => by
    simp only [hf, Mor.seq_sum, Socket.castMap_comp, ← Mor.seq_assoc, paint_natural]⟩

variable (C σ)
    {E H : Type} [Field E] [NumberField E] [Group H] [TopologicalSpace H]
    {k : ℕ} (s : Sheet E H k) (n : ℕ) [PPow p (Word s.K n)]

theorem palette (ha : s.ell = p) {f : d.T.X → Paint p s} (hf : Paint.Analytic d.T f) :
    C.Spray σ d (fun x => C.palette s n (f x)) := by
  have congr' (f g : Paint p s) (e : Paint.adic f = Paint.adic g) :
      C.palette s n f = C.palette s n g := by rw [palette_adic _ _ _ ha, palette_adic _ _ _ ha, e]
  suffices h : ∀ g, Paint.TensorAnalytic d.T g →
      C.Spray σ d (fun x => C.palette s n (Paint.pair 0 (g x))) from
    (h _ hf.adic).congr fun x => congr' _ _ (Paint.adic_pair ..)
  intro g hg
  induction hg with
  | @add x y _ _ hx hy =>
    refine (hx.add hy).congr fun i => ?_
    rw [← map_add]
    exact congr' _ _ (by simp)
  | @tmul a b hb =>
    have h := painted (T := Word s.K n) C σ d (a := fun x _ => b x) (fun _ => hb)
    refine (h.post (DistribSMul.toAddMonoidHom (Word s.K n) a)).congr fun x => ?_
    rw [← C.palette_ofO s n, paint_const,
      ← palette_scalar _ _ _ ha, ← Mor.mul_def, ← map_mul]
    exact congr' _ _ (by simp [Algebra.TensorProduct.tmul_mul_tmul])

end Spray

variable {Ω : Type} [AddCommGroup Ω] [Finite Ω]

/-- The desired page operator is represented by a probe, over the
whole family given by the drift. -/
def Probed (C : ∀ r, WChip G p .base r)
    (f : d.T.X → Mor (G.socket.cell Ω) (G.socket.cell Ω)) : Prop :=
  ∃ (k : Probe Ω d) (e : Ω ≃+ k.T × k.S), k.page = e.toEquiv ∧ ∀ x,
    f x = G.socket.castMap e.symm ≫ₐ k.matrix (C _) x ≫ₐ G.socket.castMap e

variable {d σ}

namespace Fan

/-- Page grouped into T (pivot block) and S (rest). -/
abbrev Fold (Ω T S : Type) [AddCommGroup Ω] [AddCommGroup T] [AddCommGroup S] :=
  Ω ≃+ T × S

variable (e : Fold Ω T S)

def left : Ω →+ T := (AddMonoidHom.fst T S).comp e

def right : Ω →+ S := (AddMonoidHom.snd T S).comp e

def inject : T →+ Ω := e.symm.toAddMonoidHom.comp (AddMonoidHom.inl T S)

/-- Projection from the page, section given by the graph column. -/
def op (f : Mor (G.socket.cell T) (G.socket.cell S)) :
    Mor (G.socket.cell Ω) (G.socket.cell Ω) :=
  G.socket.castMap (inject e) ≫ₐ
    (G.socket.castMap (left e) + (f ≫ₐ G.socket.castMap (right e)))

omit [PPow p T] in
theorem idem (f : Mor (G.socket.cell T) (G.socket.cell S)) :
    IsIdempotentElem (op e f) := by
  have h : (left e).comp (inject e) = AddMonoidHom.id T := by ext; simp [left, inject]
  have g : (right e).comp (inject e) = 0 := by ext; simp [right, inject]
  rw [IsIdempotentElem, op, Mor.mul_def, Mor.seq_assoc]
  conv_lhs => enter [2]; rw [← Mor.seq_assoc, Mor.add_seq, Mor.seq_assoc f,
    ← G.socket.castMap_comp, ← G.socket.castMap_comp, h, g,
    G.socket.castMap_id, map_zero, Mor.seq_zero, add_zero, Mor.aid_seq]

end Fan

open Fan

theorem Spray.probed {C : ∀ r, WChip G p .base r} (e : Fold Ω T S)
    {f : d.T.X → Mor (G.socket.cell T) (G.socket.cell S)}
    (h : (C r).Spray σ d f) :
    Probed d C (fun x => op e (f x)) := by
  obtain ⟨J, _, a, v, ha, h⟩ := h
  let k : Probe Ω d := {
    T := T
    S := S
    page := e.toEquiv
    I := I
    J := J
    level := r
    stripe := σ
    coeff := a
    v := v
    analytic := ha }
  refine ⟨k, e, rfl, fun x => ?_⟩
  have h : f x = k.arrow (C _) x := h x
  simp only [h, op, Probe.matrix, left, right, inject,
    Socket.castMap_comp, Mor.seq_assoc, Mor.add_seq]
  rfl

end OAI.NumberTheory.Langlands.WeightMonodromy.WChip

namespace OAI.NumberTheory.Langlands.WeightMonodromy.WChip

open EN Period ArithmeticGeometry.Langlands.Adic Sight Analysis.Langlands.Square MT MeasureTheory
open scoped Ac TensorProduct

/-! ## Block probes -/

variable {Ω T J K : Type} [AddCommGroup Ω] [AddCommGroup T]

/-- A family of J distinguished (pivot) axes and K more outlets,
all with the same letter type. -/
structure Rotor (Ω T J K : Type) [AddCommGroup Ω] [AddCommGroup T] where
  get : J → Ω →+ T
  put : J → T →+ Ω
  out : K → Ω →+ T
  diag (j x) : get j (put j x) = x
  off {j l} (h : j ≠ l) (x) : get j (put l x) = 0
  zero (k j x) : out k (put j x) = 0

namespace Rotor

variable (h : Rotor Ω T J K)

def read : Ω →+ (J → T) where
  toFun x j := h.get j x
  map_zero' := funext fun _ => map_zero _
  map_add' _ _ := funext fun _ => map_add _ _ _

variable [Fintype J]

def write : (J → T) →+ Ω :=
  ∑ j, (h.put j).comp (Pi.evalAddMonoidHom _ j)

theorem write_apply (y) : h.write y = ∑ j, h.put j (y j) :=
  AddMonoidHom.finsetSum_apply ..

@[simp]
theorem read_write (y) : h.read (h.write y) = y := by
  funext j
  rw [write_apply]
  change h.get j _ = _
  rw [map_sum, Finset.sum_eq_single j _ (by simp), h.diag]
  exact fun l _ ne => h.off ne.symm _

def rest : Ω →+ h.read.ker where
  toFun x := ⟨x - h.write (h.read x), show h.read _ = 0 by simp⟩
  map_zero' := Subtype.ext (show (0 : Ω) - _ = 0 by simp)
  map_add' x y := Subtype.ext (by
    change (x + y) - _ = (x - _) + (y - _)
    rw [map_add, map_add, add_sub_add_comm])

def fold : Fan.Fold Ω (J → T) h.read.ker where
  toFun x := (h.read x, h.rest x)
  map_add' := by simp
  invFun x := h.write x.1 + x.2.val
  left_inv x := add_sub_cancel _ _
  right_inv
    | (x, ⟨y, hy⟩) => by
      have e : h.read (h.write x + y) = x := by
        rw [map_add, read_write, show h.read y = 0 from hy, add_zero]
      refine Prod.ext e (Subtype.ext ?_)
      change (h.write x + y) - _ = y
      rw [e]
      exact add_sub_cancel_left _ _

def other (k : K) : h.read.ker →+ T := (h.out k).comp h.read.ker.subtype

theorem get_fold (j) :
    (Pi.evalAddMonoidHom _ j).comp (Fan.left h.fold) = h.get j := rfl

theorem out_fold (k) :
    (h.other k).comp (Fan.right h.fold) = h.out k := by
  ext x
  change h.out k (x - h.write (h.read x)) = _
  simp [write_apply, h.zero]

theorem inject_fold : Fan.inject h.fold = h.write :=
  AddMonoidHom.ext fun _ => add_zero _

theorem put_single [DecidableEq J] (j) : h.write.comp (AddMonoidHom.single _ j) = h.put j := by
  ext
  rw [AddMonoidHom.comp_apply, write_apply, Finset.sum_eq_single j] <;> simp +contextual

variable [Env] {G : Geo finiteKit} [Control G] [Split G]
  [Finite Ω] [Finite T] [Fintype K]

/-- Page operator for the column graph. -/
def sail (f : K → J → Mor (G.socket.cell T) (G.socket.cell T)) :
    Mor (G.socket.cell Ω) (G.socket.cell Ω) :=
  (∑ j, G.socket.castMap (h.put j) ≫ₐ G.socket.castMap (h.get j)) +
    ∑ j, ∑ k,
      G.socket.castMap (h.put j) ≫ₐ f k j ≫ₐ G.socket.castMap (h.out k)

def fan [DecidableEq J] (f : K → J → Mor (G.socket.cell T) (G.socket.cell T)) :
    Mor (G.socket.cell (J → T)) (G.socket.cell h.read.ker) :=
  ∑ j, ∑ k,
    G.socket.castMap (AddMonoidHom.single _ j) ≫ₐ f k j ≫ₐ G.socket.castMap (h.other k)

theorem sail_eq [DecidableEq J] (f : K → J → Mor (G.socket.cell T) (G.socket.cell T)) :
    h.sail f = Fan.op h.fold (h.fan f) := by
  rw [Fan.op, Mor.seq_add, h.inject_fold, sail]
  congr 1
  · conv_rhs => rw [write, map_sum, Mor.sum_seq]
    simp only [Socket.castMap_comp, Mor.seq_assoc]
    simp only [← Socket.castMap_comp, h.get_fold]
  · simp only [fan, Mor.sum_seq, Mor.seq_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [Mor.seq_assoc, Mor.seq_assoc, ← G.socket.castMap_comp, h.out_fold,
      ← Mor.seq_assoc (G.socket.castMap h.write), ← G.socket.castMap_comp, h.put_single]

theorem idem_sail (f : K → J → Mor (G.socket.cell T) (G.socket.cell T)) :
    IsIdempotentElem (h.sail f) := by
  classical
  rw [sail_eq]
  exact Fan.idem ..

variable {p : ℕ} [Fact p.Prime] {r : ℝ} {C : ∀ r, WChip G p .base r}
    {I : Type} [Fintype I] {σ : SimpleFunc Xi I} {d : Drift p}

theorem probed_sail [PPow p T] (f : d.T.X → K → J → Mor (G.socket.cell T) (G.socket.cell T))
    (hf : ∀ k j, (C r).Spray σ d (fun x => f x k j)) :
    Probed d C (fun x => h.sail (f x)) := by
  classical
  simp only [sail_eq]
  apply Spray.probed (r := r) (σ := σ)
  unfold fan
  exact Spray.sum _ fun j _ => Spray.sum _ fun k _ => ((hf k j).post _).pre _

end Rotor
end OAI.NumberTheory.Langlands.WeightMonodromy.WChip
