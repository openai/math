module

public import OAI.NumberTheory.Transcendence.Geo.Cx.BackTowerExact
public import OAI.NumberTheory.Transcendence.Geo.Cx.ColimitDies

/-!
# Towers and dying classes

`Tower.edge_dies`: in a direct system of cochain towers with higher columns
out of range (in cohomology), if all diagonal classes in positive columns
die, so does any total class restricting to zero at column 0.
This supports induction via Čech descent under directed colimits.

`HDies.tot` and `IsHColim.tot`: vanishing resp. colimits for total complexes,
uniformly bounded below.

Also `Tower.Hom.qiso_augFiber`: descent for a fiber given
descent for both source and target.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

namespace Tower

variable {X : ℕ → Cx} {Y : ℕ → Cx} {T : Tower X} {U : Tower Y} {n : ℤ} {p : ℕ}

theorem InFil.map_tot {x : T.tot.E n} (h : InFil p x) (f : T.Hom U) :
    InFil p (f.tot.f n x) :=
  fun q l => by rw [Hom.eval_tot, h q l, map_zero]

/-- Class supported in columns p and above. -/
def InFilH (p : ℕ) (x : T.tot.H n) : Prop :=
  ∃ a, T.tot.Cycle a ∧ InFil p a ∧ T.tot.cl a = x

namespace InFilH

theorem map {x : T.tot.H n} (h : InFilH p x) (f : T.Hom U) :
    InFilH p (f.tot.H n x) := by
  obtain ⟨a, c, e, rfl⟩ := h
  exact ⟨_, c.map _, e.map_tot _, (f.tot.H_cl c).symm⟩

theorem clear {a : T.tot.E n} (e : InFil p a) (c : T.tot.Cycle a)
    (b : (X p).Bdry (eval p a)) : InFilH (p+1) (T.tot.cl a) := by
  obtain ⟨z, -, h⟩ := e.clear b (sub_add_cancel n 1)
  refine ⟨_, c.sub (cycle_d ..), h, ?_⟩
  rw [cl_sub c (cycle_d ..), cl_d, sub_zero]

theorem one {x : T.tot.H n} (hx : T.π.H n x = 0) : InFilH 1 x := by
  obtain ⟨a, c, rfl⟩ := cl_surj x
  rw [Cx.Hom.H_cl _ c, cl_eq_zero (c.map _), π_f_apply, bdry_reindex] at hx
  exact clear inFil_bot c hx

theorem eq_zero {x : T.tot.H n} (hx : InFilH (p+1) x)
    (bound : ∀ q > p, Subsingleton ((X q).H (vdeg n q))) : x = 0 := by
  obtain ⟨a, c, e, rfl⟩ := hx
  obtain ⟨z, -, h⟩ := e.primitive c
    (fun q h => T.exact_H_subsingleton q (bound _ (by omega))) (sub_add_cancel n 1)
  exact (cl_eq_zero c).mpr ⟨z, h⟩

end InFilH

end Tower

open scoped Tower

variable {I : Type*} [Preorder I]

section

variable {X : I → ℕ → Cx} {T : ∀ i, Tower (X i)} {n : ℤ}
variable (step : ∀ ⦃i j : I⦄, i ≤ j → (T i).Hom (T j))
variable (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), step (h.trans e) = (step e).comp (step h))

namespace Tower

theorem InFilH.clear_eventually {p : ℕ} {i : I} {x : (T i).tot.H n}
    (hx : InFilH p x) (die : HDies (fun _ _ h => (step h).app p) (vdeg n p)) :
    ∃ (j : I) (h : i ≤ j), InFilH (p+1) ((step h).tot.H n x) := by
  obtain ⟨a, c, e, rfl⟩ := hx
  obtain ⟨j, h, b⟩ := HDies.iff_cycle.mp die i _ (e.cycle c)
  refine ⟨j, h, ?_⟩
  rw [Cx.Hom.H_cl _ c]
  exact clear (e.map_tot _) (c.map _) b

/-- The diagonal is eventually out of range in column cohomology,
uniformly through a family of towers. -/
def HTail {I : Type*} (X : I → ℕ → Cx) (n : ℤ) : Prop :=
  ∃ p : ℕ, ∀ i q, p < q → Subsingleton ((X i q).H (vdeg n q))

omit [Preorder I] in
theorem HTail.of_h {b : ℤ} (h : ∀ i q m, m < b → Subsingleton ((X i q).H m)) :
    HTail X n :=
  ⟨(n-b).toNat, fun i q _ => h i q _ (by vomega)⟩

omit [Preorder I] in
theorem HTail.of_isGE {b : ℤ} (h : ∀ i q, (X i q).IsGE b) : HTail X n :=
  of_h (b := b) (fun i q m hm => by have := h i q m hm; infer_instance)

include trans

theorem edge_dies (tail : HTail X n)
    (die : ∀ p, HDies (fun _ _ h => (step h).app (p+1)) (vdeg n (p+1)))
    {i} {x : (T i).tot.H n} (hx : (T i).π.H n x = 0) :
    ∃ (j : I) (h : i ≤ j), (step h).tot.H n x = 0 := by
  obtain ⟨p, bound⟩ := tail
  have filt : ∀ q, ∃ (j : I) (h : i ≤ j), InFilH (q+1) ((step h).tot.H n x) := by
    intro q
    induction q with
    | zero => exact ⟨i, le_rfl, (InFilH.one hx).map _⟩
    | succ q ih =>
      obtain ⟨j, h, e⟩ := ih
      obtain ⟨k, l, s⟩ := e.clear_eventually step (die q)
      exact ⟨k, h.trans l, by rw [trans h l, Hom.tot_comp, Cx.Hom.comp_H]; exact s⟩
  obtain ⟨j, h, e⟩ := filt p
  exact ⟨j, h, e.eq_zero (bound j)⟩

theorem aug_dies (tail : HTail X n)
    (die : ∀ p, HDies (fun _ _ h => (step h).app (p+1)) (vdeg n (p+1)))
    {Z : I → Cx} (s : Stepping Z)
    (a : ∀ i, Z i ⟶ₖ X i 0) (w : ∀ i, ((T i).d 0).comp (a i) = 0)
    (comm : ∀ {i j} (h : i ≤ j), (a j).comp (s h) = ((step h).app 0).comp (a i))
    (qiso : ∀ i, ((T i).aug (a i) (w i)).Qiso)
    {i} {x : (Z i).H n} (hx : (a i).H n x = 0) :
    ∃ (j : I) (h : i ≤ j), (s h).H n x = 0 := by
  have e : (T i).π.H n (((T i).aug (a i) (w i)).H n x) = 0 := by
    rw [← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H, π_aug, hx]
  obtain ⟨j, h, d⟩ := edge_dies step trans tail die e
  refine ⟨j, h, (qiso j n).injective ?_⟩
  rw [map_zero, ← AddMonoidHom.comp_apply, ← Cx.Hom.comp_H,
    map_aug (a i) (w i) _ (w j) _ _ (comm h), Cx.Hom.comp_H, AddMonoidHom.comp_apply, d]

end Tower

include trans in
theorem HDies.tot (tail : Tower.HTail X n)
    (die : ∀ p, HDies (fun _ _ h => (step h).app p) (Tower.vdeg n p)) :
    HDies (fun _ _ h => (step h).tot) n := by
  intro i x
  have base := die 0
  rw [show Tower.vdeg n 0 = n by vomega] at base
  obtain ⟨j, h, e⟩ := base i ((T i).π.H n x)
  have d : (T j).π.H n ((step h).tot.H n x) = 0 := by
    rw [← AddMonoidHom.comp_apply, ← Hom.comp_H, Tower.π_tot, Hom.comp_H]
    exact e
  obtain ⟨k, l, d⟩ := Tower.edge_dies step trans tail (fun _ => die _) d
  exact ⟨k, h.trans l, by dsimp only; rw [trans h l, Tower.Hom.tot_comp, Hom.comp_H]; exact d⟩

end

namespace Tower.Hom

variable {X : ℕ → Cx} {Y : ℕ → Cx} {X' : ℕ → Cx} {Y' : ℕ → Cx}
variable {T : Tower X} {U : Tower Y} {T' : Tower X'} {U' : Tower Y'}
variable {f : T.Hom U} {g : T'.Hom U'}

section

variable {A : Cx} {B : Cx} {s : A ⟶ₖ B}
variable (a : A ⟶ₖ X 0) (b : B ⟶ₖ Y 0)
variable (wa : (T.d 0).comp a = 0) (wb : (U.d 0).comp b = 0)
variable (w : (f.app 0).comp a = b.comp s)

include wa wb

theorem fiber_d_zero_comp :
    (f.fiber.d 0).comp (Cx.fiber.map _ _ w) = 0 := by
  ext i x
  · simpa using Cx.Hom.congr_f wa (Cx.fiber.fst x)
  · simpa using Cx.Hom.congr_f wb (Cx.fiber.snd x)

open CategoryTheory in
theorem totFiber_aug :
    f.totFiber.hom.comp (Cx.fiber.map _ _ (map_aug a wa b wb f s w.symm).symm) =
      f.fiber.aug _ (fiber_d_zero_comp a b wa wb w) := by
  ext i x p <;> cases p <;> simp

theorem qiso_augFiber (ha : (T.aug a wa).Qiso) (hb : (U.aug b wb).Qiso) :
    (f.fiber.aug _ (fiber_d_zero_comp a b wa wb w)).Qiso := by
  rw [← totFiber_aug a b wa wb w]
  exact (iso_qiso _).comp (Cx.fiber.qiso_map _ ha hb)

end

theorem fiberMap_comp {X'' : ℕ → Cx} {Y'' : ℕ → Cx} {T'' : Tower X''} {U'' : Tower Y''}
    {h : T''.Hom U''}
    (a : T.Hom T') (b : U.Hom U') (w : g.comp a = b.comp f)
    (c : T'.Hom T'') (d : U'.Hom U'') (v : h.comp c = d.comp g) :
    (fiberMap v).comp (fiberMap w) =
      fiberMap (l := c.comp a) (r := d.comp b) (by
        rw [← comp_assoc, v, comp_assoc, w, ← comp_assoc]) := rfl

theorem fiberMap_congr {a a' : T.Hom T'} {b b' : U.Hom U'}
    {w : g.comp a = b.comp f} {w' : g.comp a' = b'.comp f}
    (ha : a = a') (hb : b = b') :
    fiberMap w = fiberMap w' := by subst ha hb; rfl

end Tower.Hom

namespace IsHColim

open Tower

variable [IsDirectedOrder I] [Nonempty I] {X : I → ℕ → Cx} {Y : ℕ → Cx}
variable {T : ∀ i, Tower (X i)} {U : Tower Y}
variable (step : ∀ ⦃i j : I⦄, i ≤ j → (T i).Hom (T j))
variable (ι : ∀ i, (T i).Hom U)
variable (col : ∀ p, IsHColim (fun _ _ h => (step h).app p) (fun i => (ι i).app p))
include col

omit [IsDirectedOrder I] [Nonempty I] in
private theorem tot_tail (tail : ∀ n, HTail X n) (n) :
    HTail (fun i p => fiber ((ι i).app p)) n := by
  obtain ⟨p, h⟩ := tail n
  obtain ⟨q, l⟩ := tail (n-1)
  refine ⟨max p q, ?_⟩
  intro i r hr
  let f := (ι i).app r
  have zero (x : (fiber f).H (vdeg n r)) : x = 0 := by
    obtain ⟨y, rfl⟩ := ((fiber.les f).left (by vomega : vdeg (n-1) r + 1 = vdeg n r) x).mp
      ((h i r (by omega)).elim ..)
    obtain ⟨j, y, rfl⟩ := (col r _).surj y
    rw [(l j r (by omega)).elim y 0]; simp
  exact ⟨fun x y => (zero x).trans (zero y).symm⟩

/-- Products in totalization present no problem provided each diagonal
is eventually zero in column cohomology, uniformly in the system. -/
theorem tot
    (refl : ∀ i, step (le_refl i) = .id _)
    (trans : ∀ {i j k} (h : i ≤ j) (e : j ≤ k), step (h.trans e) = (step e).comp (step h))
    (comm : ∀ {i j} (h : i ≤ j), (ι j).comp (step h) = ι i)
    (tail : ∀ n, HTail X n) :
    IsHColim (fun _ _ h => (step h).tot) (fun i => (ι i).tot) := by
  refine (iff_fiberDies (f := fun _ _ h => (step h).tot) (ι := fun i => (ι i).tot)
    (fun i => congrArg Tower.Hom.tot (refl i))
    (fun h e => congrArg Tower.Hom.tot (trans h e))
    (fun h => congrArg Tower.Hom.tot (comm h))).mpr ?_
  intro n
  let t {i j} (h : i ≤ j) : (ι i).fiber.Hom (ι j).fiber :=
    Tower.Hom.fiberMap (l := step h) (r := .id _) (comm h)
  refine HDies.of_injective (fun i => (ι i).totFiber.hom)
    (g := fun _ _ h => (t h).tot)
    (fun h => (Tower.Hom.totFiber_naturality (l := step h) (r := .id _) (comm h)).symm)
    (fun _ => (iso_qiso _ _).injective) ?_
  refine HDies.tot (@t) ?_ (tot_tail step ι col tail n) ?_
  · intro i j k h e
    unfold t
    erw [Tower.Hom.fiberMap_comp]
    exact Tower.Hom.fiberMap_congr (trans h e) rfl
  · intro p
    exact (col p).fiberDies
      (fun h e => congrArg (fun f => f.app p) (trans h e))
      (fun h => congrArg (fun f => f.app p) (comm h)) _

end IsHColim
end OAI.NumberTheory.Transcendence.Cx
