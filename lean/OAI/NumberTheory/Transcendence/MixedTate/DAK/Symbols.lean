module

public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Words
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Geometric
public import OAI.NumberTheory.Transcendence.MixedTate.DAK.Skeletal

/-!
# The symbol maps out of cubes

In top degree, the action on the reduced summand is multiplication
by n factorial. This depends on geometry via antisymmetry.
-/

noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.MixedTate.DAK
open KTheory.Stable Words Space

@[expose] public section

@[implicit_reducible] def Cube (n : ℕ) : RingSpace where
  obj R := Fin n → Rˣ
  map f := ↾fun x => Units.map f.hom.toMonoidHom ∘ x
  map_id _ := rfl
  map_comp _ _ := rfl

end

namespace Cube

variable {n : ℕ} {R : CommRingCat.{0}} {F : RingProbe}

variable {d : ℤ}

open Cx

@[expose] public section

def coord (i : Fin n) : Cube n ⟶ DAK.torus :=
  hom (fun _ x => x i) (by intros; rfl)

def mk {X : RingSpace} (f : Fin n → (X ⟶ DAK.torus)) : X ⟶ Cube n :=
  hom (fun _ x i => (f i).app _ x) (fun _ _ g x => funext fun i => (f i).naturality_apply g x)

lemma ext {X : RingSpace} {f g : X ⟶ Cube n} (h : ∀ i, f ≫ coord i = g ≫ coord i) : f = g :=
  Space.ext fun R x => funext fun i => Space.congr (h i) R x

def reset (i : Fin n) : Cube n ⟶ Cube n :=
  mk (fun k => if k = i then torus.one _ else coord k)

lemma reset_apply (i) (x : (Cube n).obj R) (k) :
    (reset i).app R x k = if k = i then (1 : Rˣ) else x k := by
  change (if k = i then torus.one _ else coord k).app R x = _
  split <;> rfl

lemma reset_congr {i : Fin n} (x : (Cube n).obj R) (h : x i = 1) : (reset i).app R x = x := by
  funext k; rw [reset_apply]; split <;> grind

lemma reset_idem (i : Fin n) : reset i ≫ reset i = reset i :=
  Space.ext fun _ x => reset_congr ((reset i).app _ x) (by simp [reset_apply])

lemma reset_comm (i j : Fin n) : reset i ≫ reset j = reset j ≫ reset i := by
  refine Space.ext fun R x => funext fun k => ?_
  change (reset j).app _ ((reset i).app _ x) k = (reset i).app _ ((reset j).app _ x) k
  simp only [reset_apply]; split_ifs <;> rfl

def swap (i j : Fin n) : Cube n ⟶ Cube n :=
  mk (fun k => if k = i then coord j else if k = j then coord i else coord k)

lemma swap_apply (i j) (x : (Cube n).obj R) (k) :
    (swap i j).app R x k = if k = i then x j else if k = j then x i else x k := by
  change (if k = i then coord j else if k = j then coord i else coord k).app R x = _
  split_ifs <;> rfl

abbrev Q (n : ℕ) := qfree (Cube n) (-n)

def crossed (F : RingProbe) (n : ℕ) (i : ℤ) : Submodule ℚ (F.H (Q n) i) where
  carrier := {x | ∀ a, F.push (reset a) _ _ x = 0}
  zero_mem' _ := map_zero _
  add_mem' hx hy a := by rw [map_add, hx a, hy a, add_zero]
  smul_mem' r x hx a := by rw [map_rat_smul, hx a, smul_zero]

lemma mem_crossed (x : F.H (Q n) d) :
    x ∈ crossed F n d ↔ ∀ a, F.push (reset a) (-n) d x = 0 := Iff.rfl

lemma swap_neg (G : Geometric F) {i j : Fin n} (ne : i ≠ j) {x : F.H (Q n) d}
    (hx : x ∈ crossed F n d) : F.push (swap i j) _ d x = -x := by
  let H : Cube n ×ₚ DAK.torus ×ₚ DAK.torus ⟶ Cube n :=
    mk (fun k => if k = i then p2 _ _ ≫ p1 _ _
      else if k = j then p2 _ _ ≫ p2 _ _
      else p1 _ _ ≫ coord k)
  let f (c e : Cube n ⟶ DAK.torus) := pair (𝟙 _) (pair c e) ≫ H
  have eq (c e k) :
      f c e ≫ coord k = if k = i then c else if k = j then e else coord k := by
    have eq : H ≫ coord k = _ := show _ = (if k = i then _ else if k = j then _ else _) from rfl
    dsimp only [f]; rw [Category.assoc, eq]; split_ifs <;> rfl
  have v : f (coord i) (coord j) = 𝟙 _ := by
    refine ext fun k => ?_
    rw [eq]; split_ifs <;> subst_vars <;> rfl
  have w : f (coord j) (coord i) = swap i j := ext (fun k => eq _ _ k)
  have skip {a b : Fin n} (h : b ≠ a) : reset a ≫ coord b = coord b :=
    show (if b = a then torus.one _ else coord b) = _ from ite_eq_right h
  have kill (a : Fin n) (h : a = i ∨ a = j) (c e : Cube n ⟶ DAK.torus)
      (hc : reset a ≫ c = c) (he : reset a ≫ e = e) :
      F.push (f c e) _ d x = 0 := by
    have g : reset a ≫ f c e = f c e := by
      refine ext fun k => ?_
      rw [Category.assoc, eq]; split_ifs with hi hj
      · exact hc
      · exact he
      · exact skip (by rcases h with rfl|rfl <;> assumption)
    rw [← g, ← F.push_push, (mem_crossed x).mp hx, map_zero]
  rw [← w]
  refine Eq.trans (G.anti H _ _ _ _ _
    (kill i (.inl rfl) _ _ rfl rfl)
    (kill j (.inr rfl) _ _ (skip ne) rfl)
    (kill i (.inl rfl) _ _ (skip ne.symm) rfl)
    (kill j (.inr rfl) _ _ rfl (skip ne))
    (kill i (.inl rfl) _ _ rfl (skip ne.symm))) ?_
  change -F.push (f _ _) _ _ x = _
  rw [v, F.push_id]; rfl

/-! ## Identifying graded piece -/

abbrev Gr (n : ℕ) := grade UnitsChains.{0} (-n)

def toGr (n : ℕ) : Q n ⟶ Gr n :=
  qfree.desc (fun _ x => single.mk _ (vec x))
    (fun _ _ => by rfl)
    (fun _ _ f x => (congrArg (single.mk _) (vec_map (Units.map f.hom.toMonoidHom) x)).symm)

lemma toGr_gen (x : (Cube n).obj R) :
    ((toGr n).app R).f _ (qfree.gen _ _ x) = single.mk _ (vec x) :=
  qfree.desc_gen ..

lemma gr_ext {P : Cx} [P.Scalar ℚ] {f g : (Gr n).obj R ⟶ P}
    (h : ∀ x, f.f (-n) (single.mk _ (vec x)) = g.f (-n) (single.mk _ (vec x))) : f = g := by
  refine single.desc_ext fun c => ?_
  induction c using vec_induction with
  | zero => simp
  | add c d ih jh => rw [map_add, map_add, map_add, ih, jh]
  | smul q c ih => rw [map_rat_smul, map_rat_smul, map_rat_smul, ih]
  | vec => exact h _

instance toGr_iso (n : ℕ) : IsIso (toGr n) := by
  suffices ∀ R, IsIso ((toGr n).app R) from NatIso.isIso_of_isIso_app _
  intro R
  let g : (Gr n).obj R ⟶ (Q n).obj R :=
    single.desc (vecLift (qfree.gen (Cube n) (-n))) (by intros; rfl)
  have g_vec (x) : g.f (-n) (single.mk _ (vec x)) = qfree.gen _ _ x :=
    by
      unfold g
      erw [single.desc_f (n := -(n : ℤ)), AddMonoidHom.comp_apply, single.val_mk (-n : ℤ)]
      exact vecLift_vec (qfree.gen (Cube n) (-n)) x
  refine ⟨g, qcell.ext ?_, gr_ext ?_⟩
  · intro x
    change g.f _ (((toGr n).app R).f _ (qfree.gen (Cube n) _ x)) = _
    rw [toGr_gen, g_vec]; rfl
  · intro x
    change ((toGr n).app R).f _ (g.f _ _) = _
    rw [g_vec, toGr_gen]; rfl

/-! ## Symbol map -/

/-- Symbol cycles, as a morphism of presheaves. -/
def σ (n : ℕ) : Q n ⟶ UnitsChains :=
  qfree.desc (fun _ x => symbol x) (fun _ x => cycle_symbol x)
    (fun _ _ f x => (symbol_map (Units.map f.hom.toMonoidHom) x).symm)

lemma σ_gen (x : (Cube n).obj R) :
    ((σ n).app R).f _ (qfree.gen _ _ x) = symbol x :=
  qfree.desc_gen ..

lemma σ_reset (i : Fin n) : qfree.map (reset i) _ ≫ σ n = 0 := by
  refine qfree.ext fun R x => ?_
  rw [NatTrans.comp_app, comp_f, AddMonoidHom.comp_apply, qfree.map_gen, σ_gen]
  exact symbol_eq_zero _ i (by simp [reset_apply])

def cut (n : ℕ) : Q n ⟶ cutF UnitsChains (-n) :=
  cutF.lift (σ n) (fun _ => single.isGE)

lemma cut_σ (n : ℕ) : cut n ≫ cutF.incl _ _ = σ n := rfl

abbrev graded (n : ℕ) : Q n ⟶ Gr n := cut n ≫ cutF.proj _ _

lemma graded_gen (x : (Cube n).obj R) :
    ((graded n).app R).f _ (qfree.gen _ _ x) = single.mk _ (symbol x) := by
  apply single.ext
  exact (Cx.cut.val_proj (((cut n).app R).f _ (qfree.gen (Cube n) _ x))).trans (σ_gen x)

end

/-! ## Word operations -/

/-- Expression in elementary operators on n-tuples, to express the shuffle.
We need the expression itself in order to act on suffixes of tuples (via `shift`).
The action on presheaves is `eval`, with `act` giving graded interpretation
and `weight` giving scalar on the reduced summand in probe homology. -/
inductive Op (n : ℕ) where
| id
| clear (i : Fin n)
| switch (i j : Fin n) (h : i ≠ j)
| sub (s t : Op n)
| comp (s t : Op n)

namespace Op

def weight : Op n → ℤ
  | .id => 1
  | .clear _ => 0
  | .switch .. => -1
  | .sub s t => s.weight - t.weight
  | .comp s t => t.weight * s.weight

def shift : Op n → Op (n+1)
  | .id => .id
  | .clear i => .clear i.succ
  | .switch i j h => .switch i.succ j.succ (by simpa)
  | .sub s t => .sub s.shift t.shift
  | .comp s t => .comp s.shift t.shift

lemma weight_shift (s : Op n) : s.shift.weight = s.weight := by
  induction s <;> simp [shift, weight, *]

def eval : Op n → (Q n ⟶ Q n)
  | .id => 𝟙 _
  | .clear i => qfree.map (reset i) _
  | .switch i j _ => qfree.map (swap i j) _
  | .sub s t => s.eval - t.eval
  | .comp s t => s.eval ≫ t.eval

lemma weight_eval (G : Geometric F) (s : Op n) {x} (hx : x ∈ crossed F n d) :
    F.map s.eval d x = s.weight • x := by
  induction s with
  | id => simp [weight, eval]
  | clear i => rw [weight, zero_smul]; exact (mem_crossed _).mp hx i
  | switch i j h => rw [weight, neg_one_smul]; exact swap_neg G h hx
  | sub => simp [eval, weight, sub_smul, *]
  | comp s t ih jh => rw [eval, F.map_comp_apply, ih, map_zsmul, jh, weight, mul_comm, mul_smul]

end Op

def project (n : ℕ) (R : CommRingCat.{0}) : ((Q n).obj R).E (-n) →+ layer Rˣ n :=
  single.val.comp (((toGr n).app R).f _)

lemma project_gen (x : (Cube n).obj R) :
    project n R (qcell.gen _ x) = vec x := by
  change single.val (((toGr n).app R).f _ (qfree.gen (Cube n) _ x)) = _
  rw [toGr_gen]; rfl

namespace Op

def permute (f : Cube n ⟶ Cube n) : layer Rˣ n →+ layer Rˣ n :=
  vecLift fun x => vec (f.app R x)

def act : Op n → (layer Rˣ n →+ layer Rˣ n)
  | .id => .id _
  | .clear i => permute (reset i)
  | .switch i j _ => permute (swap i j)
  | .sub s t => s.act - t.act
  | .comp s t => t.act.comp s.act

lemma project_permute (f : Cube n ⟶ Cube n) (c) :
    project n R (((qfree.map f _).app R).f _ c) = permute f (project n R c) := by
  induction c using qcell.induction with
  | zero => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | smul _ _ ih => rw [map_rat_smul, map_rat_smul, map_rat_smul, map_rat_smul, ih]
  | gen x =>
    rw [project_gen, permute, vecLift_vec]
    change project n R ((qcell.map _ _).f _ _) = _
    rw [qcell.map_gen, project_gen]

lemma project_eval (s : Op n) (c) :
    project n R ((s.eval.app R).f _ c) = s.act (project n R c) := by
  induction s generalizing c with
  | id => rfl
  | clear => exact project_permute _ _
  | switch => exact project_permute _ _
  | sub s t ih jh =>
    change project _ _ ((s.eval.app R).f _ c - (t.eval.app R).f _ c) = _
    rw [map_sub, ih, jh]; rfl
  | comp s t ih jh =>
    change project _ _ ((t.eval.app R).f _ ((s.eval.app R).f _ c)) = _
    rw [jh, ih]; rfl

lemma permute_front (f : Cube (n+1) ⟶ Cube (n+1)) (g : Cube n ⟶ Cube n) (a b : Rˣ)
    (h : ∀ x, f.app R (addFront a x) = addFront b (g.app R x))
    (c : layer Rˣ n) : permute f (front a c) = front b (permute g c) := by
  induction c using vec_induction with
  | zero => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | smul _ _ ih => simp only [map_rat_smul, ih]
  | vec => rw [front_vec, permute, vecLift_vec, permute, vecLift_vec, front_vec, h]

lemma act_shift (s : Op n) (a : Rˣ) (c : layer Rˣ n) :
    s.shift.act (front a c) = front a (s.act c) := by
  induction s generalizing c with
  | id => rfl
  | clear =>
    exact permute_front _ _ _ _ (fun x => funext (Fin.cases
      (by simp [reset_apply, addFront, (Fin.succ_ne_zero _).symm])
      (fun k => by simp [reset_apply, addFront]))) c
  | switch =>
    exact permute_front _ _ _ _ (fun x => funext (Fin.cases
      (by simp [swap_apply, addFront, (Fin.succ_ne_zero _).symm])
      (fun k => by simp [swap_apply, addFront]))) c
  | sub s t ih jh => simp [shift, act, ih, jh]
  | comp s t ih jh => simp [shift, act, ih, jh]

/-! ## Factorizing the shuffle -/

def flip (n : ℕ) : Op (n+2) := .switch 0 (Fin.succ 0) (Fin.succ_ne_zero _).symm

lemma flip_front (a b : Rˣ) (x : (Cube n).obj R) :
    (flip n).act (vec (addFront a (addFront b x))) = vec (addFront b (addFront a x)) := by
  rw [flip, act, permute, vecLift_vec]
  refine congrArg vec (funext (Fin.cases ?_ (Fin.cases ?_ ?_)))
  · simp [swap_apply, addFront]
  · simp [swap_apply, addFront]
  · intro i; simp [swap_apply, addFront]
    exact fun h => ((Fin.succ_ne_zero i) (Fin.succ_injective _ h)).elim

def ins : (n : ℕ) → Op (n+1)
  | 0 => .id
  | n+1 => .sub .id (.comp (flip n) (ins n).shift)

lemma weight_ins (n : ℕ) : (ins n).weight = n+1 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ins, flip, weight, weight_shift, ih]; omega

lemma ins_vec (a : Rˣ) (x : Fin n → Rˣ) :
    (ins n).act (vec (addFront a x)) = edgeMul a (vec x) := by
  induction n with
  | zero => rw [edgeMul_zero]; rfl
  | succ n ih =>
    obtain ⟨b, y, rfl⟩ : ∃ b y, x = addFront b y :=
      ⟨x 0, fun i => x i.succ, (Fin.cons_self_tail x).symm⟩
    rw [ins, act, act, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, act,
      AddMonoidHom.comp_apply, flip_front, edgeMul_succ]
    rw [← ih, ← act_shift, front_vec]

lemma ins_front (a : Rˣ) (c : layer Rˣ n) :
    (ins n).act (front a c) = edgeMul a c := by
  induction c using vec_induction with
  | zero => simp
  | add _ _ ih jh => simp only [map_add, ih, jh]
  | smul _ _ ih => simp only [map_rat_smul, ih]
  | vec => rw [front_vec, ins_vec]

def sym : (n : ℕ) → Op n
  | 0 => .id
  | n+1 => .comp (.sub .id (.clear 0)) (.comp (sym n).shift (ins n))

lemma weight_sym (n : ℕ) : (sym n).weight = n.factorial := by
  induction n <;> simp [sym, weight, weight_ins, weight_shift, Nat.factorial, *]

lemma sym_vec (x : Fin n → Rˣ) : (sym n).act (vec x) = symbol x := by
  induction n with
  | zero => exact vec_zero x
  | succ n ih =>
    obtain ⟨a, y, rfl⟩ : ∃ a y, x = addFront a y :=
      ⟨x 0, fun i => x i.succ, (Fin.cons_self_tail x).symm⟩
    have h : (reset 0).app R (addFront a y) = addFront 1 y :=
      funext (Fin.cases (by simp [reset_apply, addFront])
        (fun k => by simp [reset_apply, addFront]))
    simp only [sym, act, AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, AddMonoidHom.id_apply,
      permute, vecLift_vec, h, map_sub, symbol_addFront]
    rw [← front_vec, ← front_vec, act_shift, act_shift, ins_front, ins_front, ih]

end Op

lemma graded_eq (n : ℕ) : graded n = (Op.sym n).eval ≫ toGr n := by
  refine qfree.ext fun R x => ?_
  rw [graded_gen]
  apply single.ext
  symm
  change project n R (((Op.sym n).eval.app R).f _ (qcell.gen _ x)) = symbol x
  rw [Op.project_eval, project_gen, Op.sym_vec]

@[expose] public section

/-- Factorial action on the crossed part. -/
theorem graded_crossed (G : Geometric F) {x} (hx : x ∈ crossed F n d) :
    F.map (graded n) d x = (n.factorial : ℚ) • F.map (toGr n) d x := by
  rw [graded_eq, F.map_comp_apply, Op.weight_eval G _ hx, Op.weight_sym, map_zsmul,
    Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul]

end

end Cube
end OAI.NumberTheory.Transcendence.MixedTate.DAK
