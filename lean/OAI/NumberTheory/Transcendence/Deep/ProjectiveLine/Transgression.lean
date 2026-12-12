module

public import OAI.NumberTheory.Transcendence.Deep.ProjectiveLine.GmBetti
public import OAI.NumberTheory.Transcendence.Geo.An.Arrow

/-! # Jump across a deck transformation

A device for transporting a monodromy calculation across cochain
comparisons. Suppose `f` and `t` are cochain endomorphisms satisfying
`t ∘ f = f`; think pullbacks by a power map and a deck transformation.
A class `α` of degree one which becomes trivial under `f` can have a jump
`γ` in degree zero under `t`. This relation is preserved by maps and
reflected by quasi-isomorphisms. In Betti cohomology, we spell out the
consequence on a loop admitting a lift.

Applied later to Kummer and the Betti comparison; the calculation uses
just a natural zigzag (the comparison need not yet be an isomorphism).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable {X : Cx} {Y : Cx}

def HasJump (f t : X ⟶ₖ X) (α : X.H 1) (γ : X.H 0) : Prop :=
  ∃ a b, X.Cycle a ∧ X.cl a = α ∧
    X.d (i := 0) (j := 1) rfl b = f.f 1 a ∧
    X.Cycle (t.f 0 b - b) ∧ X.cl (t.f 0 b - b) = γ

variable {f t : X ⟶ₖ X} {f' t' : Y ⟶ₖ Y}
variable {α : X.H 1} {γ : X.H 0}

lemma HasJump.map (h : HasJump f t α γ) (u : X ⟶ₖ Y)
    (hf : f'.comp u = u.comp f) (ht : t'.comp u = u.comp t) :
    HasJump f' t' (u.H 1 α) (u.H 0 γ) := by
  obtain ⟨a, b, ha, rfl, e, hb, rfl⟩ := h
  refine ⟨u.f 1 a, u.f 0 b, ha.map u, (u.H_cl ha).symm, ?_, ?_⟩
  · rw [u.comm, e]
    exact congrArg (fun v : X ⟶ₖ Y => v.f 1 a) hf.symm
  · have et : t'.f 0 (u.f 0 b) = u.f 0 (t.f 0 b) :=
      congrArg (fun v : X ⟶ₖ Y => v.f 0 b) ht
    rw [et, ← map_sub]
    exact ⟨hb.map u, (u.H_cl hb).symm⟩

lemma HasJump.trivial (h : HasJump f t α γ) : f.H 1 α = 0 := by
  obtain ⟨a, b, ha, rfl, e, _⟩ := h
  rw [f.H_cl ha, ← e, cl_d]

lemma exists_hasJump (w : t.comp f = f) (h : f.H 1 α = 0) :
    ∃ γ, HasJump f t α γ := by
  obtain ⟨a, ha, rfl⟩ := cl_surj α
  rw [f.H_cl ha, cl_eq_zero (ha.map f)] at h
  obtain ⟨b, hb⟩ := h.exists_d_eq (i := 0) rfl
  refine ⟨_, a, b, ha, rfl, hb, ?_, rfl⟩
  rw [cycle_iff (j := 1) rfl, map_sub, t.comm, hb, sub_eq_zero]
  exact congrArg (fun v => v.f 1 a) w

lemma HasJump.add (h : HasJump f t α γ) (β : X.H 0) :
    HasJump f t α (γ + (t.H 0 β - β)) := by
  obtain ⟨a, b, ha, rfl, e, hb, rfl⟩ := h
  obtain ⟨c, hc, rfl⟩ := cl_surj β
  refine ⟨a, b + c, ha, rfl, ?_, ?_⟩
  · rw [map_add, hc.d_zero, add_zero, e]
  · rw [map_add, add_sub_add_comm, t.H_cl hc, ← cl_sub (hc.map t) hc,
      ← cl_add hb ((hc.map t).sub hc)]
    exact ⟨hb.add ((hc.map t).sub hc), rfl⟩

lemma HasJump.diff {γ' : X.H 0} (h : HasJump f t α γ) (h' : HasJump f t α γ')
    (w : t.comp f = f) :
    ∃ β, γ - γ' = t.H 0 β - β := by
  obtain ⟨a, b, ha, rfl, e, hb, rfl⟩ := h
  obtain ⟨a', b', ha', hcl, e', hb', rfl⟩ := h'
  obtain ⟨c, hc⟩ := ((cl_eq_cl ha ha').mp hcl.symm).exists_d_eq (i := 0) rfl
  have hcy : X.Cycle (b - b' - f.f 0 c) := by
    rw [cycle_iff (j := 1) rfl, map_sub, map_sub, e, e', f.comm, hc, map_sub, sub_self]
  have wt : t.f 0 (f.f 0 c) = f.f 0 c :=
    congrArg (fun v => v.f 0 c) w
  refine ⟨X.cl (b - b' - f.f 0 c), ?_⟩
  rw [t.H_cl hcy, ← cl_sub hb hb', ← cl_sub (hcy.map t) hcy,
    map_sub, wt, sub_sub_sub_cancel_right, map_sub, sub_sub_sub_comm]

lemma hasJump_map_iff (u : X ⟶ₖ Y) (hu : u.Qiso)
    (hf : f'.comp u = u.comp f) (ht : t'.comp u = u.comp t)
    (w : t.comp f = f) (w' : t'.comp f' = f') :
    HasJump f' t' (u.H 1 α) (u.H 0 γ) ↔ HasJump f t α γ := by
  refine ⟨fun h => ?_, fun h => h.map u hf ht⟩
  have e : f.H 1 α = 0 := by
    apply (hu 1).1
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, ← hf, Hom.comp_H,
      AddMonoidHom.comp_apply, h.trivial, map_zero]
  obtain ⟨δ, hδ⟩ := exists_hasJump w e
  obtain ⟨b, hb⟩ := h.diff (hδ.map u hf ht) w'
  obtain ⟨c, rfl⟩ := (hu 0).2 b
  have : γ = δ + (t.H 0 c - c) := by
    rw [← sub_eq_iff_eq_add']
    apply (hu 0).1
    rw [map_sub, map_sub, hb, ← AddMonoidHom.comp_apply, ← Hom.comp_H,
      ht, Hom.comp_H, AddMonoidHom.comp_apply]
  rw [this]
  exact hδ.add c

end OAI.NumberTheory.Transcendence.Cx

namespace OAI.NumberTheory.Transcendence.Betti

variable {X A : Type} [TopologicalSpace X] [AddCommGroup A]
variable {x y : X}

lemma loopValue_of_jump (f t : C(X, X))
    {α : cohom A X 1} {γ : cohom A X 0}
    (h : Cx.HasJump (pull A f) (pull A t) α γ)
    (p : Path x x) (q : Path y (t y)) (e : ∀ r, f (q r) = p r) :
    loopValue p α = value y γ := by
  obtain ⟨a, b, ha, rfl, hb, hc, rfl⟩ := h
  rw [loopValue_cl p ha, value_cl y hc, map_sub, Pi.sub_apply, evalZero_pull,
    ← pathEval_d q b, hb, pathEval_pull,
    pathEval_congr (p := q.map f.continuous) (q := p) e]

end OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.Gm

open CategoryTheory OAI.NumberTheory.Transcendence
open OAI.NumberTheory.Transcendence.Betti

universe u

section
variable {R : Type u} [CommRing R]

/-- Power map on `Gm`. -/
def powerMap (R : Type u) [CommRing R] (n : ℕ) : Gm R ⟶ Gm R :=
  ofCoord (coord R ^ n)

/-- Scaling map on `Gm`. -/
def scaleMap (a : Rˣ) : Gm R ⟶ Gm R :=
  ofCoord ((Gm R).π.unitMap (Sp.globalUnit a) * coord R)

lemma powerMap_coord (R : Type u) [CommRing R] (n : ℕ) :
    (powerMap R n).hom.unitMap (coord R) = coord R ^ n :=
  ofCoord_coord ..

lemma scaleMap_coord (a : Rˣ) :
    (scaleMap a).hom.unitMap (coord R) =
      (Gm R).π.unitMap (Sp.globalUnit a) * coord R :=
  ofCoord_coord ..

lemma scaleMap_powerMap (a : Rˣ) (n : ℕ) (ha : a ^ n = 1) :
    scaleMap a ≫ powerMap R n = powerMap R n := by
  apply sft_ext
  rw [SFT.comp_hom, Scheme.Hom.comp_unitMap, powerMap_coord, map_pow,
    scaleMap_coord, mul_pow, ← map_pow, ← map_pow, ha, map_one, map_one, one_mul]

variable {B : Type u} [CommRing B] {s : (Sp R).pt B}

lemma ptEquiv_powerMap (n : ℕ) (x : (Gm R).pt s) :
    ptEquiv s ((powerMap R n).pt x) = ptEquiv s x ^ n := by
  rw [ptEquiv_pt, powerMap_coord, map_pow, ptEquiv_apply]

lemma ptEquiv_scaleMap (a : Rˣ) (x : (Gm R).pt s) :
    ptEquiv s ((scaleMap a).pt x) =
      Units.map s.toRingHom.toMonoidHom a * ptEquiv s x := by
  rw [ptEquiv_pt, scaleMap_coord, map_mul, ← Scheme.pt.evalUnit_pt,
    x.property, Scheme.pt.evalUnit_globalUnit, ptEquiv_apply]

end

lemma bettiEquiv_of_jump {R : Type} [CommRing R] {s : (Sp R).pt ℂ}
    {A : Type} [AddCommGroup A]
    (n : ℕ) (hn : n ≠ 0) (a : Rˣ)
    (ha : s.toRingHom a = Complex.exp (2 * Real.pi * Complex.I / n))
    {α : cohom A ((Gm R).pt s) 1} {γ : A}
    (h : Cx.HasJump
      (pull A ((powerMap R n).an s)) (pull A ((scaleMap a).an s))
      α (constClass _ γ)) :
    bettiEquiv s α = γ := by
  obtain ⟨q, hq⟩ := exists_lift_loop ((powerMap R n).an s) n hn
    (ptEquiv_powerMap n) ((scaleMap a).an s (onePt s)) (by
      rw [SFT.Hom.an_apply, ptEquiv_scaleMap, ptEquiv_onePt, mul_one]
      exact ha)
  calc
    _ = value (onePt s) (constClass _ γ) :=
      loopValue_of_jump _ _ h (loop s) q hq
    _ = _ := value_constClass ..

end AlgebraicGeometry.Gm
