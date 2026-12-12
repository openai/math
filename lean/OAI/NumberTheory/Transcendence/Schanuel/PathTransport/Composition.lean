module

public import OAI.NumberTheory.Transcendence.Schanuel.Pairing.Polynomial
public import OAI.Analysis.BlockShear
public import OAI.Combinatorics.DirectedWalk
public import OAI.Analysis.PermutationMatrix

/-!
# Composition of polynomial matrices

Cost bounds imply that the doubled construction can be realized even when the input
polynomial matrices are singular.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel.PathTransport

open Polynomial Matrix Calibration OAI.Analysis.BlockShear OAI.Combinatorics Filter
open scoped Kronecker

abbrev Raw (X : Rack) := ∀ n b, Matrix (X n b) (X n b) (Polynomial ℂ)

variable {p : Plan}

/-- Like `Pairing.Usable`, but without inverse. -/
def Affordable (w : Waist p) (X : Rack) (a : Raw X) : Prop :=
  ∃ d : ℕ → ℕ → ℕ, ∃ c : ℕ → ℕ → ℝ,
    p.Bounded (fun n b => p.t n b * w.S n * d n b) ∧ p.Cheap c ∧
    ∀ᶠ n in p.U, ∀ᶠ b in cloud, MatrixHeight.MeanPolyBound (p.μ n) (d n b) (c n b) (a n b)

namespace Affordable

variable {w : Waist p} {X : Rack}

theorem free {a : Raw X} (h : ∀ n b, MatrixHeight.MeanPolyBound (p.μ n) 0 0 (a n b)) :
    Affordable w X a :=
  ⟨fun _ _ => 0, fun _ _ => 0, by simpa using Plan.Bounded.const (p := p) 0, .const _,
    .of_forall fun n => .of_forall (h n)⟩

theorem one : Affordable w X (fun _ _ => 1) := free fun _ _ => .one

theorem mul {a a' : Raw X} (h : Affordable w X a) (h' : Affordable w X a') :
    Affordable w X (fun n b => a n b * a' n b) := by
  obtain ⟨d,c,hd,hc,he⟩ := h
  obtain ⟨d',c',hd',hc',he'⟩ := h'
  refine ⟨fun n b => d n b + d' n b, _, by simpa only [Nat.cast_add, mul_add] using hd.add hd',
    hc.add hc', ?_⟩
  filter_upwards [he, he'] with n hn hn'
  filter_upwards [hn, hn'] with b hb hb' using hb.mul hb'

theorem prod {J : Type*} {a : J → Raw X} (l : List J) (h : ∀ j ∈ l, Affordable w X (a j)) :
    Affordable w X (fun n b => (l.map fun j => a j n b).prod) := by
  induction l with
  | nil => exact one
  | cons x l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (h x List.mem_cons_self).mul (ih fun j hj => h j (List.mem_cons_of_mem x hj))

end Affordable

section
open MatrixHeight

variable {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β] {μ : Places.Law}

theorem paid_single (i : α) (j : β) :
    MeanPolyBound μ 0 0 (single i j 1) := by
  have e : single i j (1 : Polynomial ℂ) =
      submatrix 1 (fun a => (a, j)) (fun b => (i, b)) := by
    ext a b : 2
    simp [single, Matrix.one_apply, @eq_comm _ i]
  rw [e]
  exact MeanPolyBound.one.submatrix (Prod.mk_left_injective _) (Prod.mk_right_injective _)

theorem paid_lower {d c} {A : Matrix α α (Polynomial ℂ)}
    (h : MeanPolyBound μ d c A) :
    MeanPolyBound μ d (1+c) (lower A) := by
  rw [lower_single]
  simpa using (MeanPolyBound.one.mono (Nat.zero_le _) le_rfl).add
    ((paid_single (1 : Fin 2) (0 : Fin 2)).kronecker h)

theorem paid_quarterTurn : MeanPolyBound μ 0 1 (quarterTurn α (Polynomial ℂ)) := by
  have e : !![(0 : Polynomial ℂ), -1; 1, 0] =
      single 1 0 1 - single 0 1 1 := by
    ext i j : 2
    fin_cases i <;> fin_cases j <;> simp [single]
  rw [quarterTurn_kronecker, e]
  have h := (paid_single (μ := μ) (1 : Fin 2) (0 : Fin 2)).sub (paid_single 0 1)
  simpa using h.kronecker (MeanPolyBound.one (κ := α))

end

abbrev doubles (X : Rack) : Rack := Rack.prod (fun _ => Presentation.Reg.mkOf fun _ => Fin 2) X

variable {w : Waist p} {X Y : Rack}

theorem usable_quarterUnit :
    Pairing.Usable w (doubles X) (fun n b => quarterTurnUnit (X n b) (Polynomial ℂ)) :=
  ⟨fun _ _ => 0, fun _ _ => 1, by simpa using Plan.Bounded.const (p := p) 0, .const _,
    .of_forall fun _ => .of_forall fun _ => ⟨paid_quarterTurn, paid_quarterTurn.neg⟩⟩

namespace Affordable

theorem usable_lowerUnit {a : Raw X} (h : Affordable w X a) :
    Pairing.Usable w (doubles X) (fun n b => lowerUnit (a n b)) :=
  let ⟨d,_,hd,hc,he⟩ := h
  ⟨d, _, hd, (Plan.Cheap.const 1).add hc,
    he.mono fun _ hn => hn.mono fun _ hb => ⟨paid_lower hb, paid_lower hb.neg⟩⟩

theorem usable_shearStep {a : Raw X} (h : Affordable w X a) :
    Pairing.Usable w (doubles X) (fun n b => shearStep (a n b)) :=
  h.usable_lowerUnit.mul usable_quarterUnit

theorem usable_blockDilation {a : Raw (X.prod Y)} (h : Affordable w (X.prod Y) a) :
    Pairing.Usable w ((doubles X).prod Y) (fun n b => blockDilation (a n b)) := by
  have s := h.usable_shearStep
  exact ((s.mul s).mul s).reindex (Y := (doubles X).prod Y)
    (fun _ _ => (Equiv.prodAssoc _ _ _).symm)

end Affordable

/-! ## Conjugated execution -/

variable {N J : Type*}

/-- Intertwining along a walk. -/
theorem walk_prod {s t : J → N} {l : List J} {x y} (h : IsDirectedWalk s t l x y)
    {M} [Monoid M] (p : N → M) {a b : J → M}
    (he : ∀ j ∈ l, b j * p (s j) = p (t j) * a j) :
    (l.map b).prod * p x = p y * (l.map a).prod := by
  induction l generalizing y with
  | nil => rw [IsDirectedWalk.iff_nil.mp h]; simp
  | cons j l ih =>
    obtain ⟨rfl,g⟩ := IsDirectedWalk.iff_cons.mp h
    simp only [List.map_cons, List.prod_cons, _root_.mul_assoc]
    rw [ih g (fun _ hj => he _ (List.mem_cons_of_mem _ hj)), ← _root_.mul_assoc,
      he _ List.mem_cons_self, _root_.mul_assoc]

variable {m n : Type*}

/-- Covariance of an edge from a site with twist t to another with twist u. -/
def Covariant (σ : Places.Arch) (u t : Equiv.Perm n)
    (A B : Matrix (m × n) (m × n) (Polynomial ℂ)) : Prop :=
  reindex (Equiv.prodCongr (.refl _) u) (Equiv.prodCongr (.refl _) t)
    (A.map (Polynomial.map σ.toAlgHom.toRingHom)) = B

variable [DecidableEq m] [DecidableEq n] [Fintype m] [Fintype n]

variable {σ : Places.Arch}

theorem Covariant.eval {u t : Equiv.Perm n}
    {A B : Matrix (m × n) (m × n) (Polynomial ℂ)} (h : Covariant σ u t A B) (z : ℂ) :
    B.map (Polynomial.eval z) * (1 ⊗ₖ t.pmat ℂ) =
      (1 ⊗ₖ u.pmat ℂ) * MatrixHeight.run σ z A := by
  have e : B.map (Polynomial.eval z) =
      reindex (Equiv.prodCongr (.refl _) u) (Equiv.prodCongr (.refl _) t) (MatrixHeight.run σ z A) := by
    rw [← h]
    ext i j
    exact (eval₂_eq_eval_map σ.toAlgHom.toRingHom).symm
  rw [e, Equiv.reindex_pmat, ← Equiv.pmat_refl,
    ← Equiv.pmat_prodCongr, ← Equiv.pmat_prodCongr,
    Matrix.mul_assoc, Equiv.pmat_symm_mul, Matrix.mul_one]

theorem Covariant.perm (u e : Equiv.Perm n) (h : Commute u e) :
    let A : Matrix (m × n) (m × n) (Polynomial ℂ) := 1 ⊗ₖ e.pmat _
    Covariant σ u u A A := by
  dsimp only [Covariant]
  rw [← Equiv.pmat_refl, ← Equiv.pmat_prodCongr,
    show Polynomial.map σ.toAlgHom.toRingHom =
      Polynomial.mapRingHom σ.toAlgHom.toRingHom by rfl,
    Equiv.pmat_map, Equiv.reindex_pmat]
  have c : Commute (Equiv.prodCongr (.refl m) u) (Equiv.prodCongr (.refl m) e) :=
    Equiv.ext fun x => Prod.ext rfl (DFunLike.congr_fun h x.2)
  rw [← Equiv.pmat_mul_perm, c.eq, Equiv.pmat_mul_perm, Matrix.mul_assoc,
    Equiv.pmat_mul_symm, Matrix.mul_one]

theorem run_blockDilation {s t : J → N} {l : List J} {o} (h : IsDirectedWalk s t l o o)
    (tw : N → Equiv.Perm n) (a b : J → Matrix (m × n) (m × n) (Polynomial ℂ))
    (he : ∀ j ∈ l, Covariant σ (tw (t j)) (tw (s j)) (a j) (b j)) (z : ℂ) :
    MatrixHeight.run σ z (blockDilation (l.map a).prod).val =
      (1 ⊗ₖ (tw o)⁻¹.pmat ℂ) *
       (blockDilation (l.map fun j => (b j).map (Polynomial.eval z)).prod).val *
       (1 ⊗ₖ (tw o).pmat ℂ) := by
  have eq : (l.map a).prod.map (eval₂RingHom σ.toAlgHom.toRingHom z) =
      (l.map fun j => MatrixHeight.run σ z (a j)).prod := by
    have e := map_list_prod (eval₂RingHom σ.toAlgHom.toRingHom z).mapMatrix (l.map a)
    rw [List.map_map] at e
    exact e
  have inv : (tw o)⁻¹.pmat ℂ * (tw o).pmat ℂ = 1 := Equiv.pmat_symm_mul _
  rw [MatrixHeight.run, blockDilation_map, eq, Matrix.mul_assoc,
    blockDilation_intertwine (B := (l.map fun j => MatrixHeight.run σ z (a j)).prod),
    ← Matrix.mul_assoc, ← mul_kronecker_mul, inv, Matrix.one_mul,
    one_kronecker_one, Matrix.one_mul]
  exact walk_prod h (fun x => 1 ⊗ₖ (tw x).pmat ℂ)
    (fun j hj => (he j hj).eval z)

end OAI.NumberTheory.Transcendence.Schanuel.PathTransport
