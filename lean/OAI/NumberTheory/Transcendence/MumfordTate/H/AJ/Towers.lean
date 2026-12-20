module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Holim

/-!
# Sequences of complexes

Bookkeeping for the edge calculation. Also some general lemmas:
a map onto invariants for the relative bottom group of a sequence
of complexes; a lemma on its usage for the edge.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge

open Function Cx

universe u

structure Tower where
  obj : ℕ → Cx.{u}
  down (n : ℕ) : obj (n+1) ⟶ₖ obj n

namespace Tower

variable (A : Tower)

abbrev lim : Cx := holim A.down

def π (n) : A.lim ⟶ₖ A.obj n := holim.π A.down n

variable {A} {B : Tower} {C : Tower} {i : ℤ}

/-- Test injectivity with finite projections. -/
lemma H_ext (h : ∀ n, Finite ((A.obj n).H (i-1))) {x y : A.lim.H i}
    (e : ∀ n, (A.π n).H i x = (A.π n).H i y) : x = y :=
  holim.H_ext A.down (holim.stable_of_finite _) e

lemma compat (x : A.lim.H i) (n) :
    (A.down n).H i ((A.π (n+1)).H i x) = (A.π n).H i x :=
  holim.π_compat A.down x n

lemma exists_pi (x : ∀ n, (A.obj n).H i)
    (h : ∀ n, (A.down n).H i (x (n+1)) = x n) :
    ∃ y : A.lim.H i, ∀ n, (A.π n).H i y = x n := by
  obtain ⟨y,e⟩ := holim.surjective_hPi A.down i ⟨x,h⟩
  exact ⟨y, congrFun (congrArg Subtype.val e)⟩

@[ext] structure Hom (A : Tower) (B : Tower) where
  app (n : ℕ) : A.obj n ⟶ₖ B.obj n
  comm (n : ℕ) : (B.down n).comp (app (n+1)) = (app n).comp (A.down n)

namespace Hom

def id (A : Tower) : A.Hom A :=
  ⟨fun _ => .id _, fun _ => rfl⟩

def comp (g : B.Hom C) (f : A.Hom B) : A.Hom C :=
  ⟨fun n => (g.app n).comp (f.app n), fun n => by
    rw [← Cx.Hom.comp_assoc, g.comm, Cx.Hom.comp_assoc, f.comm, Cx.Hom.comp_assoc]⟩

variable (f : A.Hom B)

def lim : A.lim ⟶ₖ B.lim :=
  holim.map A.down B.down f.app f.comm

lemma id_lim : (id A).lim = .id _ := rfl

lemma comp_lim (g : B.Hom C) :
    (g.comp f).lim = g.lim.comp f.lim := rfl

lemma π_lim (n) : (B.π n).comp f.lim = (f.app n).comp (A.π n) := rfl

lemma π_lim_H (x : A.lim.H i) (n) :
    (B.π n).H i (f.lim.H i x) = (f.app n).H i ((A.π n).H i x) :=
  holim.π_map_H ..

/-! ### Relative groups -/

/-- Sequence of mapping fibres. -/
abbrev fibers : Tower where
  obj n := fiber (f.app n)
  down n := fiber.map _ _ (f.comm n).symm

/-- Relative continuous complex. -/
abbrev rel := fiber f.lim

def relπ (n) : f.rel ⟶ₖ fiber (f.app n) :=
  fiber.map _ _ (π_lim f n).symm

section

open Cx.fiber (fst snd)

/-- Interchange with a minus sign in the bottom right corner. -/
def swap : f.rel ⟶ₖ f.fibers.lim := by
  unfold fibers rel Tower.lim holim
  exact {
    f _ := {
      toFun := fun x => fiber.mk
        (pi.mk fun n => fiber.mk (pi.eval n (fst (fst x))) (pi.eval n (fst (snd x))))
        (pi.mk fun n => fiber.mk (pi.eval n (snd (fst x))) (-pi.eval n (snd (snd x))))
      map_zero' := by ext <;> simp
      map_add' := by intros; ext <;> simp; exact add_comm ..
    }
    comm := by
      intro i j e x
      ext <;> simp [lim, holim.map] <;> simp [holim.diff]
      rw [← sub_sub]
      exact sub_right_comm ..
  }

lemma swap_bijective (j) : Bijective (swap f |>.f j) := by
  refine bijective_iff_has_inverse.mpr
    ⟨fun x => fiber.mk
      (fiber.mk (pi.mk fun n => fst (pi.eval n (fst x))) (pi.mk fun n => fst (pi.eval n (snd x))))
      (fiber.mk (pi.mk fun n => snd (pi.eval n (fst x))) (pi.mk fun n => -snd (pi.eval n (snd x)))),
      fun x => ?_, fun x => ?_⟩
  · exact fiber.ext rfl (fiber.ext rfl (pi.ext fun _ => neg_neg _))
  · exact fiber.ext rfl (pi.ext fun _ => fiber.ext rfl (neg_neg _))

lemma qiso_swap : f.swap.Qiso := Cx.Hom.qiso_of_bijective _ f.swap_bijective

lemma π_swap (n) : (f.fibers.π n).comp f.swap = f.relπ n := rfl

lemma π_swap_H (x : f.rel.H i) (n) :
    (f.fibers.π n).H i (f.swap.H i x) = (f.relπ n).H i x := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, π_swap]

end

lemma rel_ext (h : ∀ n, Finite ((fiber (f.app n)).H (i-1))) {x y : f.rel.H i}
    (e : ∀ n, (f.relπ n).H i x = (f.relπ n).H i y) : x = y := by
  refine (f.qiso_swap i).injective (H_ext h fun n => ?_)
  rw [π_swap_H, π_swap_H, e]

lemma rel_compat (x : f.rel.H i) (n) :
    (f.fibers.down n).H i ((f.relπ (n+1)).H i x) = (f.relπ n).H i x := by
  rw [← π_swap_H, ← π_swap_H]
  exact compat _ _

lemma exists_rel (x : ∀ n, (fiber (f.app n)).H i)
    (h : ∀ n, (f.fibers.down n).H i (x (n+1)) = x n) :
    ∃ y : f.rel.H i, ∀ n, (f.relπ n).H i y = x n := by
  obtain ⟨z,e⟩ := exists_pi (A := f.fibers) x h
  obtain ⟨y,rfl⟩ := (f.qiso_swap i).surjective z
  exact ⟨y, fun n => (f.π_swap_H _ _).symm.trans (e n)⟩

end Hom

variable {D : Tower}

/-- A square over morphisms of sequences. -/
@[ext] structure Square (f : A.Hom B) (g : C.Hom D) where
  left : A.Hom C
  right : B.Hom D
  comm (n : ℕ) : (g.app n).comp (left.app n) = (right.app n).comp (f.app n)

namespace Square

variable {f : A.Hom B} {g : C.Hom D} (s : Square f g)

lemma comm_lim : g.lim.comp s.left.lim = s.right.lim.comp f.lim :=
  congrArg Hom.lim (show g.comp s.left = s.right.comp f from Hom.ext (funext s.comm))

def fiberMap (n) : fiber (f.app n) ⟶ₖ fiber (g.app n) :=
  fiber.map _ _ (s.comm n)

def relMap : f.rel ⟶ₖ g.rel :=
  fiber.map _ _ s.comm_lim

lemma down_fiberMap (n) :
    (g.fibers.down n).comp (s.fiberMap (n+1)) = (s.fiberMap n).comp (f.fibers.down n) := by
  ext i x
  · exact congrArg (fun u => u.f _ (fiber.fst x)) (s.left.comm n)
  · exact congrArg (fun u => u.f _ (fiber.snd x)) (s.right.comm n)

lemma down_fiberMap_H (n) (x : (fiber (f.app (n+1))).H i) :
    (g.fibers.down n).H i ((s.fiberMap (n+1)).H i x) =
      (s.fiberMap n).H i ((f.fibers.down n).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, down_fiberMap, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply]

lemma relπ_relMap (n) :
    (g.relπ n).comp s.relMap = (s.fiberMap n).comp (f.relπ n) := rfl

lemma relπ_relMap_H (x : f.rel.H i) (n) :
    (g.relπ n).H i (s.relMap.H i x) = (s.fiberMap n).H i ((f.relπ n).H i x) := by
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, relπ_relMap, Cx.Hom.comp_H,
    AddMonoidHom.comp_apply]

lemma rel_injective (h : ∀ n, Finite ((fiber (f.app n)).H (i-1)))
    (hi : ∀ n, Injective ((s.fiberMap n).H i)) : Injective (s.relMap.H i) := by
  intro x y hxy
  refine f.rel_ext h fun n => hi n ?_
  rw [← relπ_relMap_H, ← relπ_relMap_H, hxy]

lemma rel_descend (h : ∀ n, Finite ((fiber (g.app n)).H (i-1)))
    (hi : ∀ n, Injective ((s.fiberMap n).H i))
    (y : g.rel.H i) (hy : ∀ n, (g.relπ n).H i y ∈ Set.range ((s.fiberMap n).H i)) :
    ∃ x : f.rel.H i, s.relMap.H i x = y := by
  let x := fun n => (hy n).choose
  have e (n) : (s.fiberMap n).H i (x n) = (g.relπ n).H i y := (hy n).choose_spec
  obtain ⟨z,w⟩ := f.exists_rel x (fun n => hi n (by
    rw [← down_fiberMap_H, e, e, g.rel_compat]))
  exact ⟨z, g.rel_ext h fun n => by rw [relπ_relMap_H, w, e]⟩

end Square

end Tower

/-! ### Comparing first obstructions with lifted classes

In the application all the complexes here are *continuous* ones.
The top row (f) models arithmetic restriction, the bottom row (g)
the corresponding geometric restriction. On bottom there's G-action.
-/

section
variable {A : Cx} {B : Cx} {X : Cx} {Y : Cx} {i j : ℤ}
    {f : A ⟶ₖ B} {g : X ⟶ₖ Y} {a : A ⟶ₖ X} {b : B ⟶ₖ Y}

/-- With a prescribed representative of the first component, we can
choose a second component recovering the relative class. -/
lemma choose_pair (q : (fiber f).H j) (z : A.E j) (hz : A.Cycle z)
    (e : (fiber.π f).H j q = A.cl z) :
    ∃ x, (fiber f).Cycle x ∧ (fiber f).cl x = q ∧ fiber.fst x = z := by
  obtain ⟨r,hr,rfl⟩ := cl_surj q
  rw [Hom.H_cl _ hr] at e
  obtain ⟨t,ht⟩ := (cl_eq_cl (hr.map (fiber.π f)) hz).mp e
  refine ⟨r - (fiber f).d (by omega) (fiber.mk t 0), hr.sub (cycle_d ..), ?_, ?_⟩
  · rw [cl_sub hr (cycle_d ..), cl_d, sub_zero]
  · rw [map_sub, fiber.fst_d, fiber.fst_mk, ht, fiber.π_f, sub_sub_cancel]

lemma cycle_edge (s : X ⟶ₖ X) (hs : s.comp a = a)
    (e : i+1=j) {z : A.E j} {t : X.E i} (ht : X.d e t = a.f j z) :
    X.Cycle (s.f i t - t) := by
  have h : s.f j (a.f j z) = a.f j z := congrArg (fun v => v.f _ z) hs
  rw [cycle_iff e, map_sub, Hom.comm, ht, h, sub_self]

/-- For an upstairs relative class q, express the edge of its
ordinary image using a lift of downstairs relative class. Sign
convention s(t)−t for primitive t. -/
theorem lift_edge (w : g.comp a = b.comp f) (e : i+1=j)
    (q : (fiber f).H j) (z : A.E j) (hz : A.Cycle z)
    (hq : (fiber.π f).H j q = A.cl z)
    (t : X.E i) (ht : X.d e t = a.f j z) :
    ∃ u : Y.H i,
      fiber.δ g e u = (fiber.map a b w).H j q ∧
      ∀ (s : X ⟶ₖ X) (r : Y ⟶ₖ Y), g.comp s = r.comp g →
        s.comp a = a → r.comp b = b →
        g.H i (X.cl (s.f i t - t)) = r.H i u - u := by
  obtain rfl : i = j-1 := by omega
  obtain ⟨x,hx,rfl,rfl⟩ := choose_pair q z hz hq
  let v := g.f _ t - b.f _ (fiber.snd x)
  have hv : Y.Cycle v := by
    rw [cycle_iff e]
    dsimp only [v]
    rw [map_sub, Hom.comm, ht, Hom.comm, ← ((fiber.cycle_iff x).mp hx).2]
    exact sub_eq_zero.mpr (congrArg (fun m => m.f _ (fiber.fst x)) w)
  refine ⟨Y.cl v, ?_, fun s r hw hs hr => ?_⟩
  · rw [fiber.δ_cl e hv, Hom.H_cl _ hx]
    have key :
        (fiber.map a b w).f j x - (fiber g).d e (fiber.mk t 0) =
        fiber.mk 0 (-Y.reindex rfl v) := by
      ext
      · simp [ht]
      · simp [v]
    rw [← key, cl_sub (hx.map _) (cycle_d ..), cl_d, sub_zero]
  · rw [Hom.H_cl _ (cycle_edge s hs e ht), Hom.H_cl _ hv,
      ← cl_sub (hv.map r) hv]
    refine congrArg Y.cl ?_
    have hw' : g.f _ (s.f _ t) = r.f _ (g.f _ t) :=
      congrArg (fun m => m.f _ t) hw
    have hr' : r.f _ (b.f _ (fiber.snd x)) = b.f _ (fiber.snd x) :=
      congrArg (fun m => m.f _ (fiber.snd x)) hr
    dsimp only [v]
    rw [map_sub, map_sub, hw', hr', sub_sub_sub_cancel_right]

variable {G : Type*}

/-- The first obstruction as a predicate on possible cocycles
(all representatives allowed). -/
def Edges (a : A ⟶ₖ X) (s : G → (X ⟶ₖ X))
    (e : i+1=j) (x : A.H j) (c : G → X.H i) : Prop :=
  ∃ z : A.E j, A.Cycle z ∧ A.cl z = x ∧
    ∃ t : X.E i, X.d e t = a.f j z ∧
      ∀ σ, c σ = X.cl ((s σ).f i t - t)

namespace Edges

variable {s : G → (X ⟶ₖ X)} {x : A.H j} {e : i+1=j}
    {c : G → X.H i}

lemma exists_iff :
    (∃ c, Edges a s e x c) ↔ a.H j x = 0 := by
  constructor
  · rintro ⟨_,z,hz,rfl,t,ht,-⟩
    rw [Hom.H_cl _ hz, ← ht, cl_d]
  · intro h
    obtain ⟨z,hz,rfl⟩ := cl_surj x
    rw [Hom.H_cl _ hz, cl_eq_zero (hz.map a)] at h
    obtain ⟨t,ht⟩ := h.exists_d_eq e
    exact ⟨_, z, hz, rfl, t, ht, fun _ => rfl⟩

variable (hs : ∀ σ, (s σ).comp a = a)

include hs

/-- We can fix any representative. -/
lemma at_class (h : Edges a s e x c) (z : A.E j) (hz : A.Cycle z) (hx : A.cl z = x) :
    ∃ t : X.E i, X.d e t = a.f j z ∧
      ∀ σ, c σ = X.cl ((s σ).f i t - t) := by
  obtain ⟨z',hz',rfl,t,ht,hc⟩ := h
  obtain ⟨r,hr⟩ := ((cl_eq_cl hz hz').mp hx).exists_d_eq e
  refine ⟨t + a.f i r, ?_, fun σ => ?_⟩
  · rw [map_add, ht, Hom.comm, hr, map_sub, add_sub_cancel]
  · have k : (s σ).f i (a.f i r) = a.f i r :=
      congrArg (fun m => m.f i r) (hs σ)
    rw [map_add, k, add_sub_add_right_eq_sub, hc]

/-- The solutions form exactly one class mod coboundaries. -/
lemma iff_of (h : Edges a s e x c) (c' : G → X.H i) :
    Edges a s e x c' ↔ ∃ u, ∀ σ, c' σ - c σ = (s σ).H i u - u := by
  obtain ⟨z,hz,rfl,t,ht,hc⟩ := h
  constructor
  · intro h'
    obtain ⟨t',ht',hc'⟩ := h'.at_class hs z hz rfl
    have hy : X.Cycle (t'-t) := by
      rw [cycle_iff e, map_sub, ht, ht', sub_self]
    refine ⟨X.cl (t'-t), fun σ => ?_⟩
    rw [hc', hc,
      ← cl_sub (cycle_edge _ (hs σ) _ ht') (cycle_edge _ (hs σ) _ ht),
      Hom.H_cl _ hy, ← cl_sub (hy.map _) hy, map_sub]
    exact congrArg _ (sub_sub_sub_comm ..)
  · rintro ⟨u,hu⟩
    obtain ⟨y,hy,rfl⟩ := cl_surj u
    refine ⟨z,hz,rfl,t+y,by rw [map_add, hy.d_zero e, add_zero, ht],fun σ => ?_⟩
    rw [(sub_eq_iff_eq_add'.mp (hu σ)), hc, Hom.H_cl _ hy,
      ← cl_sub (hy.map _) hy, ← cl_add (cycle_edge _ (hs σ) _ ht) ((hy.map _).sub hy),
      map_add]
    exact congrArg _ (sub_add_sub_comm ..)

lemma cocycle [Mul G] (h : Edges a s e x c)
    (hm : ∀ σ τ, s (σ * τ) = (s σ).comp (s τ)) (σ τ) :
    c (σ * τ) = c σ + (s σ).H i (c τ) := by
  obtain ⟨z,hz,rfl,t,ht,hc⟩ := h
  have hy (ρ) := cycle_edge _ (hs ρ) _ ht
  rw [hc, hc, hc, Hom.H_cl _ (hy τ), add_comm,
    ← cl_add ((hy τ).map _) (hy σ), map_sub, sub_add_sub_cancel, hm]
  rfl

lemma add (h : Edges a s e x c) {x' c'} (h' : Edges a s e x' c') :
    Edges a s e (x + x') (fun σ => c σ + c' σ) := by
  obtain ⟨z,hz,rfl,t,ht,hc⟩ := h
  obtain ⟨z',hz',rfl,t',ht',hc'⟩ := h'
  refine ⟨z+z', hz.add hz', cl_add hz hz', t+t', by rw [map_add, map_add, ht, ht'],fun σ => ?_⟩
  beta_reduce
  rw [hc, hc', ← cl_add (cycle_edge _ (hs σ) _ ht) (cycle_edge _ (hs σ) _ ht'), map_add]
  exact congrArg _ (sub_add_sub_comm ..)

lemma map {r : G → (Y ⟶ₖ Y)} (h : Edges a s e x c)
    (w : b.comp f = g.comp a)
    (eq : ∀ σ, (r σ).comp g = g.comp (s σ)) :
    Edges b r e (f.H j x) (fun σ => g.H i (c σ)) := by
  obtain ⟨z,hz,rfl,t,ht,hc⟩ := h
  refine ⟨_, hz.map f, (Hom.H_cl _ hz).symm, g.f i t, ?_, fun σ => ?_⟩
  · rw [Hom.comm, ht]
    exact congrArg (fun m => m.f _ z) w.symm
  · beta_reduce
    rw [hc, Hom.H_cl _ (cycle_edge _ (hs σ) _ ht), map_sub]
    exact congrArg (fun m => Y.cl (m.f i t - g.f i t)) (eq σ).symm

end Edges
end

variable {G : Type*} {i j : ℤ}

namespace Tower

variable {P : Tower} {Q : Tower}
    (a : P.Hom Q) (s : G → Q.Hom Q)

/-- Simultaneous coboundary. -/
lemma uniform
    (fin : ∀ n, Finite ((Q.obj n).H i))
    (fin' : ∀ n, Finite ((Q.obj n).H (i-1)))
    (d : G → Q.lim.H i)
    (h : ∀ n, ∃ u : (Q.obj n).H i,
      ∀ σ, (Q.π n).H i (d σ) = ((s σ).app n).H i u - u) :
    ∃ u : Q.lim.H i, ∀ σ, d σ = (s σ).lim.H i u - u := by
  let Z := fun n => {u : (Q.obj n).H i //
    ∀ σ, (Q.π n).H i (d σ) = ((s σ).app n).H i u - u}
  have ne (n) : Nonempty (Z n) := by obtain ⟨u,hu⟩ := h n; exact ⟨⟨u,hu⟩⟩
  let t (n) (x : Z (n+1)) : Z n := ⟨(Q.down n).H i x.val, fun σ => by
    rw [← compat (d σ) n, x.property σ, map_sub,
      ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
      (s σ).comm, Cx.Hom.comp_H, AddMonoidHom.comp_apply]⟩
  obtain ⟨v,hv⟩ := (holim.ml_of_finite t).solution
  obtain ⟨u,hu⟩ := exists_pi (fun n => (v n).val)
    (fun n => congrArg Subtype.val (hv n))
  exact ⟨u, fun σ => H_ext fin' fun n => by
    rw [map_sub, (s σ).π_lim_H, hu]
    exact (v n).property σ⟩

variable (hs : ∀ σ, (s σ).comp a = a) (e : i+1=j)
    (x : P.lim.H j)

include hs

lemma lim_fixed (σ) : (s σ).lim.comp a.lim = a.lim :=
  congrArg Hom.lim (hs σ)

lemma app_fixed (n σ) :
    ((s σ).app n).comp (a.app n) = a.app n :=
  congrArg (fun u => u.app n) (hs σ)

lemma edges_level {c} (h : Edges a.lim (fun σ => (s σ).lim) e x c) (n) :
    Edges (a.app n) (fun σ => (s σ).app n) e
      ((P.π n).H j x) (fun σ => (Q.π n).H i (c σ)) :=
  h.map (lim_fixed a s hs) (a.π_lim n).symm (fun σ => ((s σ).π_lim n).symm)

/-- Taking the edge of the continuous cohomology class agrees
with taking the finite-level edges and interpolating. -/
theorem edges_iff
    (fin : ∀ n, Finite ((Q.obj n).H i))
    (fin' : ∀ n, Finite ((Q.obj n).H (i-1)))
    (c : G → Q.lim.H i) :
    Edges a.lim (fun σ => (s σ).lim) e x c ↔
      ∀ n, Edges (a.app n) (fun σ => (s σ).app n) e
        ((P.π n).H j x) (fun σ => (Q.π n).H i (c σ)) := by
  refine ⟨edges_level a s hs e x, fun h => ?_⟩
  have fin'' : ∀ n, Finite ((Q.obj n).H (j-1)) :=
    (show i = j-1 by omega) ▸ fin
  obtain ⟨c',h'⟩ : ∃ c', Edges a.lim (fun σ => (s σ).lim) e x c' := by
    refine Edges.exists_iff.mpr (H_ext fin'' fun n => ?_)
    rw [map_zero, a.π_lim_H]
    exact Edges.exists_iff.mp ⟨_, h n⟩
  refine (h'.iff_of (lim_fixed a s hs) _).mpr
    (uniform s fin fin' (fun σ => c σ - c' σ) fun n => ?_)
  obtain ⟨v,hv⟩ := ((edges_level a s hs e x h' n).iff_of
    (app_fixed a s hs n) _).mp (h n)
  exact ⟨v, fun σ => (map_sub ..).trans (hv σ)⟩

end Tower

/-! ### Assembling descent and obstruction -/

/-- Isomorphism onto invariants. -/
structure Fixed {M : Type*} {N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) (s : G → (N →+ N)) : Prop where
  inj : Injective f
  invariant (x σ) : s σ (f x) = f x
  lift (y : N) : (∀ σ, s σ y = y) → y ∈ Set.range f

namespace Tower.Square

variable {A : Tower} {B : Tower} {X : Tower} {Y : Tower}
    {f : A.Hom B} {g : X.Hom Y} (r : Square f g)
    (s : G → Square g g)

/-- If fixedness holds levelwise, then also on continuous
cohomology (previous degree finite). -/
theorem fixed_rel
    (fa : ∀ n, Finite ((fiber (f.app n)).H (j-1)))
    (fx : ∀ n, Finite ((fiber (g.app n)).H (j-1)))
    (h : ∀ n, Fixed ((r.fiberMap n).H j) (fun σ => ((s σ).fiberMap n).H j)) :
    Fixed (r.relMap.H j) (fun σ => (s σ).relMap.H j) where
  inj := r.rel_injective fa fun n => (h n).inj
  invariant x σ := by
    refine g.rel_ext fx fun n => ?_
    rw [relπ_relMap_H, relπ_relMap_H]
    exact (h n).invariant _ _
  lift y hy := by
    refine r.rel_descend fx (fun n => (h n).inj) y fun n => (h n).lift _ fun σ => ?_
    exact ((s σ).relπ_relMap_H y n).symm.trans (congrArg _ (hy σ))

lemma descend_residue
    (h : Fixed (r.relMap.H j) (fun σ => (s σ).relMap.H j))
    (e : i+1=j)
    (u : Y.lim.H i)
    (hu : ∀ σ, (s σ).right.lim.H i u - u ∈ Set.range (g.lim.H i)) :
    ∃ x, r.relMap.H j x = fiber.δ g.lim e u := by
  refine h.lift _ fun σ => ?_
  rw [relMap, ← fiber.naturality, ← sub_eq_zero, ← map_sub]
  exact ((fiber.les _).right e _).mpr (hu σ)

lemma edges_exist (e : i+1=j)
    (x : f.rel.H j) (u : Y.lim.H i)
    (hu : r.relMap.H j x = fiber.δ g.lim e u) :
    ∃ c, Edges r.left.lim (fun σ => (s σ).left.lim) e
      ((fiber.π f.lim).H j x) c := by
  refine Edges.exists_iff.mpr ?_
  rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    ← fiber.π_map _ _ r.comm_lim,
    Cx.Hom.comp_H, AddMonoidHom.comp_apply]
  exact ((fiber.les _).left e _).mpr ⟨u,hu.symm⟩

lemma edges_residue
    (hl : ∀ σ, (s σ).left.comp r.left = r.left)
    (hr : ∀ σ, (s σ).right.comp r.right = r.right)
    (e : i+1=j)
    (x : f.rel.H j)
    (c : G → X.lim.H i)
    (hc : Edges r.left.lim (fun σ => (s σ).left.lim) e
      ((fiber.π f.lim).H j x) c) :
    ∃ u, fiber.δ g.lim e u = r.relMap.H j x ∧
      ∀ σ, g.lim.H i (c σ) = (s σ).right.lim.H i u - u := by
  obtain ⟨z,hz,hx,t,ht,hc⟩ := hc
  obtain ⟨u,hu,h⟩ := lift_edge r.comm_lim e x z hz hx.symm t ht
  refine ⟨u,hu,fun σ => ?_⟩
  rw [hc]
  exact h _ _ (s σ).comm_lim
    (congrArg Hom.lim (hl σ)) (congrArg Hom.lim (hr σ))

end Tower.Square

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ.Edge
