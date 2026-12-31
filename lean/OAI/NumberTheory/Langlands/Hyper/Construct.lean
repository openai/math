module

public import OAI.NumberTheory.Langlands.Hyper.Coeff
public import Mathlib.LinearAlgebra.Prod

/-!
# Product, shift, mapping fiber
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Hyper

open CategoryTheory

variable {k : Type} [Field k] {C : Type 1} [SmallCategory C]

namespace Grade

variable {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  (g : Grade k V) (h : Grade k W)

def prod : Grade k (V × W) where
  scale t := (g.scale t).prodMap (h.scale t)
  spanning := by
    rintro P homog add ⟨x,y⟩
    rw [show (x,y) = (x,0)+(0,y) by simp]
    apply add
    · induction x using g.induction with
      | homog i x hx =>
        refine homog i _ fun t => ?_
        exact Prod.ext (hx t) (h.homog_zero i t)
      | add _ _ hx hy => simpa using add _ _ hx hy
    · induction y using h.induction with
      | homog i y hy =>
        refine homog i _ fun t => ?_
        exact Prod.ext (g.homog_zero i t) (hy t)
      | add _ _ hx hy => simpa using add _ _ hx hy

lemma prod_scale (t : kˣ) (x : V × W) :
    (g.prod h).scale t x = (g.scale t x.1, h.scale t x.2) := rfl

def raise (m : ℤ) : Grade k V where
  scale t := (t : k)^m • g.scale t
  spanning _ homog add x := g.induction x (fun i y hy =>
    homog (m+i) y (fun t => by
      change (t:k)^m • g.scale t y = _
      rw [hy t, zpow_add₀ t.ne_zero, mul_smul])) add


lemma raise_scale (m : ℤ) (t : kˣ) (x : V) :
    (g.raise m).scale t x = (t:k)^m • g.scale t x := rfl

variable {g h}

lemma Degree.raise {f : V →ₗ[k] W} {n : ℤ} (hf : g.Degree h n f) (m : ℤ) :
    (g.raise m).Degree (h.raise m) n f :=
  fun _ _ => by rw [raise_scale, hf, raise_scale, map_smul, smul_comm]

end Grade

abbrev Sys.prod (P Q : Sys k C) : Sys k C where
  obj X := P.obj X × Q.obj X
  res u := (P.res u).prodMap (Q.res u)
  res_id X := by ext; all_goals simp
  res_comp f g _ := Prod.ext (P.res_comp f g _) (Q.res_comp f g _)

variable {U V W : Coeff k C} {m : ℤ}

namespace Coeff

variable (V W)

abbrev prod : Coeff k C where
  toSys := V.toSys.prod W.toSys
  dg X :=
    { (V.dg X).prod (W.dg X).toGrade with
      d := (V.dg X).d.prodMap (W.dg X).d
      degree_d := fun _ _ => Prod.ext ((V.dg X).degree_d ..) ((W.dg X).degree_d ..)
      dd := fun _ => Prod.ext ((V.dg X).dd _) ((W.dg X).dd _) }
  degree_res u _ _ := Prod.ext (V.degree_res u ..) (W.degree_res u ..)
  d_res u _ := Prod.ext (V.d_res u _) (W.d_res u _)

def fst : Cycle (V.prod W) V 0 :=
  .mk (fun _ => .fst ..) (fun _ _ => rfl)
    (fun _ => Grade.degree_zero_iff.mpr fun _ _ => rfl) (fun _ _ => rfl)

def snd : Cycle (V.prod W) W 0 :=
  .mk (fun _ => .snd ..) (fun _ _ => rfl)
    (fun _ => Grade.degree_zero_iff.mpr fun _ _ => rfl) (fun _ _ => rfl)

/-- Regrade (raise degrees) without changing differential. -/
abbrev raise (m : ℤ) : Coeff k C where
  toSys := V.toSys
  dg X :=
    { (V.dg X).raise m with
      d := (V.dg X).d
      degree_d := (V.dg X).degree_d.raise m
      dd := (V.dg X).dd }
  degree_res u := (V.degree_res u).raise m
  d_res := V.d_res

def up (m : ℤ) : Cycle V (V.raise m) m :=
  .mk (fun _ => .id) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)

def down (m : ℤ) : Cycle (V.raise m) V (-m) :=
  .mk (fun _ => .id) (fun _ _ => rfl) (fun X t x => by
    change _ = _ • ((t:k)^m • (V.dg X).scale t x)
    rw [zpow_neg, inv_smul_smul₀ (zpow_ne_zero _ t.ne_zero)]; rfl)
    (fun _ _ => rfl)

end Coeff

namespace Cycle

def prod (f : Cycle U V m) (g : Cycle U W m) : Cycle U (V.prod W) m :=
  mk (fun X => (f.app X).prod (g.app X))
    (fun u _ => Prod.ext (f.natural u _) (g.natural u _))
    (fun _ _ _ => Prod.ext (f.degree ..) (g.degree ..))
    (fun _ _ => Prod.ext (f.comm ..) (g.comm ..))

variable (f : Cycle V W 0)

def fiberD (X : C) : V.obj X × W.obj X →ₗ[k] V.obj X × W.obj X :=
  ((V.dg X).d ∘ₗ LinearMap.fst ..).prod
    (f.app X ∘ₗ LinearMap.fst .. - (W.dg X).d ∘ₗ LinearMap.snd ..)

lemma fiberD_eq (X : C) (x) :
    f.fiberD X x = ((V.dg X).d x.1, f.app X x.1 - (W.dg X).d x.2) := rfl

/-- Mapping fiber, on `V ⊕ (W raised by 1)`. -/
abbrev fiber : Coeff k C where
  toSys := V.toSys.prod W.toSys
  dg X :=
    { (V.dg X).prod ((W.dg X).raise 1) with
      d := f.fiberD X
      degree_d := fun t x => by
        rw [fiberD_eq, fiberD_eq, Grade.prod_scale, Grade.prod_scale]
        refine Prod.ext ((V.dg X).degree_d t x.1) ?_
        simp only [Prod.smul_snd, map_sub, smul_sub]
        rw [((W.dg X).degree_d.raise 1) t, Grade.raise_scale _ _ t (f.app X _),
          (f.degree X).eq]
      dd := fun x => by
        rw [fiberD_eq, fiberD_eq]
        simp [f.comm] }
  degree_res u := (V.prod (W.raise 1)).degree_res u
  d_res u x := by
    refine Prod.ext (V.d_res u x.1) ?_
    change f.app _ (V.res u x.1) - (W.dg _).d (W.res u x.2) = W.res u (_ - _)
    rw [map_sub, W.d_res, ← f.natural]
    rfl

lemma fiber_d (X : C) (x) :
    (f.fiber.dg X).d x = ((V.dg X).d x.1, f.app X x.1 - (W.dg X).d x.2) := rfl

def fiberFst : Cycle f.fiber V 0 :=
  mk (fun _ => .fst ..) (fun _ _ => rfl)
    (fun _ => Grade.degree_zero_iff.mpr fun _ _ => rfl) (fun _ _ => rfl)

lemma fiber_snd : IsCochain f.fiber W (-1) (fun _ => LinearMap.snd ..) where
  natural _ _ := rfl
  degree X t x := (W.down 1).degree X t x.2

lemma fiber_cochain {g h} (hg : IsCochain U V m g) (hh : IsCochain U W (m-1) h) :
    IsCochain U f.fiber m (fun X => (g X).prod (h X)) where
  natural u _ := Prod.ext (hg.natural u _) (hh.natural u _)
  degree X t x := by
    have h' : IsCochain U (W.raise 1) m h := by
      have e : IsCochain U (W.raise 1) (1 + (m-1)) h := (W.up 1).cochain.comp hh
      rw [show 1 + (m-1) = m by omega] at e
      exact e
    exact Prod.ext (hg.degree X t x) (h'.degree X t x)

end Cycle

end OAI.NumberTheory.Langlands.Hyper
