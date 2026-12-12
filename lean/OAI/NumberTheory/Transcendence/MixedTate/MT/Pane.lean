module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Subquotient
public import OAI.NumberTheory.Transcendence.Groups.RSys.TateDefs
public import OAI.NumberTheory.Transcendence.Groups.RSys.FullOn
public import OAI.NumberTheory.Transcendence.Groups.RSys.ChevalleyDefs
import OAI.NumberTheory.Transcendence.Groups.RSys.Tate
import OAI.NumberTheory.Transcendence.Groups.RSys.Pairing

/-! # Recognizing stabilization in systems

The effective systems motivate a class of systems with good closure
properties and flags by Tate powers; call such a class a pane.
Its stabilization consists of systems becoming effective after twisting.
We show this is exactly the generated tensor category (in particular
it contains duals). And if subspaces are already detected on restricting
slots on the effective systems, then on this category the groups are
also unchanged on restricting slots.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open Groups Matrix RSys
open Function (Injective Surjective Bijective Exact)
open scoped Kronecker

variable {K : IntermediateField ℚ ℂ} {I J : Type*}
variable {a b c : Type} [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
  [DecidableEq c] [Fintype c]
variable {A : RSys K I a} {B : RSys K I b} {C : RSys K I c}

private theorem sq {f : Matrix b a ℂ} {g : Matrix c a ℂ}
    (hf : A.IsHom B f) (hg : A.IsHom C g) (surj : Surjective g.mulVec)
    (h : f.mulVecLin.ker ≤ g.mulVecLin.ker) : C.Subquotient B := by
  obtain ⟨_, _, _, _, hp, epi, hi, mono, rfl⟩ := hf.exists_factor
  obtain ⟨_, d, rfl⟩ := hp.desc epi hg ((mat_le_ker_mul ..).trans h)
  exact .of_mono_epi hi mono d (msurj_of_mul surj)

/-- If coker(A→B) is a line L, then L⊗B-dual is a subquotient of 1 plus B⊗A-dual.
A tensor descent calculation avoids exterior powers. -/
private theorem dual_sub {L : RSys K I Unit} {i : Matrix b a ℂ} {p : Matrix Unit b ℂ}
    (hi : A.IsHom B i) (hp : B.IsHom L p) (epi : Surjective p.mulVec)
    (hex : Exact i.mulVec p.mulVec) :
    (L.tens B.dual).Subquotient ((B.tens A.dual).sum (unit K I)) := by
  let u : Matrix b b ℂ := 1
  let tr := pairingRow u
  have ht : (B.tens B.dual).IsHom (unit K I) tr :=
    (pairingRow_isHom ..).mpr (by rw [lineTwist_unit]; exact isHom_id _)
  -- maps from B⊗B^∨. Show p⊗1 kills ker( (1⊗i^∨, trace) ).
  refine sq ((B.isHom_id.tens hi.dual).fromRows ht)
    (hp.tens B.dual.isHom_id) (msurj_kronecker epi msurj_one) ?_
  intro z h
  change (fromRows (u ⊗ₖ iᵀ) tr) *ᵥ z = 0 at h
  rw [fromRows_mulVec] at h
  have row (j : b) : ∃ r, pᵀ *ᵥ r = (fun k => z (j, k)) := by
    rw [← Set.mem_range]
    apply ((mat_exact_transpose.mpr hex) _).mp
    funext l
    have := congrFun h (.inl (j, l))
    simpa [mulVec, dotProduct, u, Fintype.sum_prod_type, one_apply, ite_mul] using this
  choose r e using row
  let w j := r j ()
  have zw : vecTensor w (p ()) = z := by
    funext ⟨j, k⟩
    simpa [mulVec, dotProduct, w, mul_comm] using congrFun (e j) k
  have hw : p *ᵥ w = 0 := by
    funext ⟨⟩
    have ht0 : (tr *ᵥ z) () = 0 := congrFun h (.inr ())
    rw [← zw, pairingRow_apply, show u=1 from rfl, one_mulVec, dotProduct_comm] at ht0
    exact ht0
  change (p ⊗ₖ u) *ᵥ z = 0
  rw [← zw, kronecker_mulVec_vecTensor, hw, map_zero]
  rfl

/-- Effective class closed under positive operations and subquotients.
All nonzero systems have a Tate quotient. -/
structure Pane (E : Pred K I) (t : RSys K I Unit) : Prop where
  one : E (unit K I)
  line : E t
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : E A → E B → E (A.sum B)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : E A → E B → E (A.tens B)
  sub ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : E B → A.Subquotient B → E A
  top ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    E A → Nonempty a → ∃ (w : ℤ) (p : Matrix Unit a ℂ),
      A.IsHom (t.linePow w) p ∧ Surjective p.mulVec

/-- Stabilization of a class of systems. -/
def Clear (E : Pred K I) (t : RSys K I Unit) : Pred K I :=
  fun _ _ _ X => ∃ n : ℕ, E (X.tateTwist t n)

variable {E : Pred K I} {t : RSys K I Unit}

theorem Clear.of (h : E A) : Clear E t A := ⟨0, by simpa⟩

namespace Pane

variable (h : Pane E t)
include h

theorem twist (p : E A) (n : ℕ) : E (A.tateTwist t n) := by
  induction n with
  | zero => simpa
  | succ n ih =>
    rw [Nat.cast_succ, tateTwist_add, tateTwist_one, lineTwist_eq_tens]
    exact h.sub (h.tens ih h.line) (reindex_subquotient ..)

theorem clear : Pane (Clear E t) t where
  one := .of h.one
  line := .of h.line
  sum := by
    rintro _ _ _ _ _ _ A B ⟨n, p⟩ ⟨m, q⟩
    refine ⟨n+m, ?_⟩
    rw [Nat.cast_add, ← sum_tateTwist, tateTwist_add, add_comm, tateTwist_add]
    exact h.sum (h.twist p _) (h.twist q _)
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨n, p⟩ ⟨m, q⟩
    exact ⟨n+m, by rw [Nat.cast_add, ← tens_tateTwist]; exact h.tens p q⟩
  sub := by
    rintro _ _ _ _ _ _ _ _ ⟨n, p⟩ q
    exact ⟨n, h.sub p (q.tateTwist t _)⟩
  top := by
    rintro _ _ _ _ ⟨n, p⟩ ne
    obtain ⟨w, f, hf, s⟩ := h.top p ne
    refine ⟨w-n, f, ?_, s⟩
    rw [← tateTwist_isHom _ _ t (n:ℤ)]
    conv in tateTwist (t.linePow _) _ _ => rw [tateTwist, ← linePow_add, sub_add_cancel]
    exact hf

theorem shift (p : Clear E t A) (i : ℤ) : Clear E t (A.tateTwist t i) := by
  obtain ⟨n, p⟩ := p
  refine ⟨n+(-i).toNat, ?_⟩
  rw [← tateTwist_add, show i+↑(n+(-i).toNat) = ↑n + i.toNat by omega, tateTwist_add]
  exact h.twist p _

private theorem dual (n : ℕ) (p : Clear E t A) (e : Fintype.card a = n) : Clear E t A.dual := by
  induction n using Nat.strong_induction_on generalizing a with
  | h n ih =>
    rcases isEmpty_or_nonempty a with _|ne
    · rwa [show A.dual=A from RSys.ext (by ext j; exact isEmptyElim j)
        (funext fun _ => by ext j; exact isEmptyElim j)]
    obtain ⟨w, f, hf, s⟩ := h.clear.top p ne
    obtain ⟨d, X, i, hi, m, u⟩ := hf.exists_kernel
    have lt : Fintype.card d < n := by
      have l := f.mulVecLin.finrank_range_add_finrank_ker
      rw [(mat_range_eq_top _).mpr s, mat_exact_iff.mp u,
        LinearMap.finrank_range_of_inj (f := i.mulVecLin) m] at l
      simp at l
      omega
    have q := h.clear.sub p (.of_mono hi m)
    have r := h.clear.sub (h.clear.sum (h.clear.tens p (ih _ lt q rfl)) h.clear.one)
      (dual_sub hi hf s u)
    have a : Clear E t (A.dual.tateTwist t w) := by
      rw [tateTwist, lineTwist_eq_tens, ← reindex_prodComm]
      exact h.clear.sub (h.clear.sub r (reindex_subquotient ..)) (reindex_subquotient ..)
    simpa using h.shift a (-w)

theorem closed : (Clear E t).TensorClosed where
  unit := h.clear.one
  sum := h.clear.sum
  tens := h.clear.tens
  subquotient := h.clear.sub
  dual _ _ _ _ p := h.dual _ p rfl

theorem generate : E.Generate = Clear E t := by
  refine le_antisymm (Pred.generate_le (fun _ _ _ _ => Clear.of) h.closed) ?_
  rintro _ _ _ _ ⟨n, p⟩
  simpa using E.tensorClosed_generate.tateTwist (.of p) (.of h.line) (-(n : ℤ))

end Pane

/-- Subsystems detected on restriction. -/
def Detects (E : Pred K I) (r : J → I) : Prop :=
  ∀ ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄, E A →
    ∀ ⦃U⦄, (A.restrict K r).IsSub U → A.IsSub U

variable {r : J → I}

theorem Detects.clear (d : Detects E r) : Detects (Clear E t) r := by
  rintro _ _ _ A ⟨n, p⟩ U hu
  rw [← tateTwist_isSub _ t (n : ℤ)]
  exact d p (hu.tateTwist (t.restrict K r) n)

theorem Detects.fullOn [Chevalley] (d : Detects E r) (c : E.TensorClosed) : E.FullOn r := by
  intro a _ _ A ha
  let H := A.restrict K r
  obtain ⟨e, v, q, _, hv⟩ := Chevalley.line ℚ _ H.zClosed_group H.definedOver_group
  have m : (H.eval e).IsSub (ℂ ∙ v) := by
    refine isSub_iff_gen.mpr ⟨q.definedOver_span, ?_⟩
    intro i x hx
    obtain ⟨l, rfl⟩ := Submodule.mem_span_singleton.mp hx
    rw [mulVec_smul, eval_gen]
    exact Submodule.smul_mem _ _ ((hv _).mp (H.gen_mem_group i))
  have s := d (c.eval ha e) m
  rw [fullOn_iff]
  intro i
  exact (hv _).mpr (s.stable i (Submodule.mem_span_singleton_self v))

theorem Pane.fullOn [Chevalley] (h : Pane E t) (d : Detects E r) : E.Generate.FullOn r := by
  rw [h.generate]
  exact d.clear.fullOn h.closed

def IsoHull (E : Pred K I) : Pred K I :=
  fun _ _ _ A => ∃ (b : FI) (B : RSys K I b), E B ∧ B.Isomorphic A

theorem IsoHull.mk (p : E B) (e : B.Isomorphic A) : IsoHull E A := ⟨.of _, _, p, e⟩

theorem IsoHull.iso (p : IsoHull E B) (e : B.Isomorphic A) : IsoHull E A := by
  obtain ⟨_, _, q, r⟩ := p
  exact .mk q (r.trans e)

theorem IsoHull.generate (E : Pred K I) : (IsoHull E).Generate = E.Generate := by
  apply le_antisymm
  · refine Pred.generate_le ?_ E.tensorClosed_generate
    rintro _ _ _ _ ⟨_, _, q, r⟩
    exact .subquotient (.of q) r.symm.subquotient
  · exact Pred.generate_le (fun _ _ _ _ p => .of (.mk p (.refl _))) (IsoHull E).tensorClosed_generate

theorem Detects.isoHull (d : Detects E r) : Detects (IsoHull E) r := by
  rintro _ _ _ _ ⟨_, _, q, _, i, _, epi⟩ _ u
  exact (i.isSub_comap_iff epi).mp (d q (u.comap (i.restrict le_rfl r)))

/-- More direct criterion on a generating level. -/
structure PaneKit (E : Pred K I) (t : RSys K I Unit) (r : J → I) : Prop where
  one : IsoHull E (unit K I)
  line : IsoHull E t
  sum ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : E A → E B → IsoHull E (A.sum B)
  tens ⦃a b : Type⦄ [DecidableEq a] [Fintype a] [DecidableEq b] [Fintype b]
    ⦃A : RSys K I a⦄ ⦃B : RSys K I b⦄ : E A → E B → IsoHull E (A.tens B)
  top ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    E A → Nonempty a → ∃ (w : ℤ) (p : Matrix Unit a ℂ),
      A.IsHom (t.linePow w) p ∧ Surjective p.mulVec
  lift ⦃a : Type⦄ [DecidableEq a] [Fintype a] ⦃A : RSys K I a⦄ :
    E A → ∀ ⦃U⦄, (A.restrict K r).IsSub U →
    ∃ (s q : FI) (S : RSys K I s) (Q : RSys K I q)
      (i : Matrix a s ℂ) (p : Matrix q a ℂ),
      E S ∧ E Q ∧ S.IsHom A i ∧ A.IsHom Q p ∧ Injective i.mulVec ∧
      Surjective p.mulVec ∧ Exact i.mulVec p.mulVec ∧ i.mulVecLin.range = U

namespace PaneKit

variable (h : PaneKit E t r)
include h

theorem detects : Detects E r := by
  intro _ _ _ _ a _ u
  obtain ⟨_, _, _, _, _, _, _, _, i, _, _, _, _, rfl⟩ := h.lift a u
  exact i.range

theorem epi (ha : E A) {f : Matrix b a ℂ} (hf : A.IsHom B f) (s : Surjective f.mulVec) :
    IsoHull E B := by
  obtain ⟨_, _, _, _, _, _, _, p, _, j, _, e, x, z⟩ := h.lift ha (hf.ker.restrict le_rfl r)
  have v := (mat_exact_iff.mp x).trans z
  exact .mk p (isomorphic_iff_subquotient.mpr ⟨sq hf j e v.ge, sq j hf s v.le⟩)

theorem sub (ha : E A) (s : B.Subquotient A) : IsoHull E B := by
  obtain ⟨_, _, f, p, hf, m, hp, e⟩ := s
  obtain ⟨_, _, _, _, _, _, q, _, j, _, _, _, _, z⟩ := h.lift ha (hf.range.restrict le_rfl r)
  obtain ⟨g, hg, rfl⟩ := hf.lift m j z.le
  refine h.epi q (hp.comp hg) (msurj_mul e ?_)
  intro v
  obtain ⟨w, a⟩ := z.ge (show f *ᵥ v ∈ f.mulVecLin.range from ⟨v, rfl⟩)
  exact ⟨w, m ((mulVec_mulVec ..).trans a)⟩

theorem pane : Pane (IsoHull E) t where
  one := h.one
  line := h.line
  sum := by
    rintro _ _ _ _ _ _ _ _ ⟨_, _, a, i⟩ ⟨_, _, b, j⟩
    exact (h.sum a b).iso (i.sum j)
  tens := by
    rintro _ _ _ _ _ _ _ _ ⟨_, _, a, i⟩ ⟨_, _, b, j⟩
    exact (h.tens a b).iso (i.tens j)
  sub := by
    rintro _ _ _ _ _ _ _ _ ⟨_, _, a, i⟩ u
    exact h.sub a (u.trans i.symm.subquotient)
  top := by
    rintro _ _ _ _ ⟨_, _, a, i⟩ ne
    obtain ⟨w, _, f, s⟩ := h.top a (Fintype.card_pos_iff.mp (i.card_eq.symm ▸ Fintype.card_pos))
    obtain ⟨_, g, _, e⟩ := i.symm
    exact ⟨w, _, f.comp g, msurj_mul s e⟩

theorem fullOn [Chevalley] : E.Generate.FullOn r := by
  rw [← IsoHull.generate]
  exact h.pane.fullOn h.detects.isoHull

theorem generate : E.Generate = Clear (IsoHull E) t :=
  (IsoHull.generate E).symm.trans h.pane.generate

theorem contains_line : E.Generate t := by rw [h.generate]; exact .of h.line

end PaneKit

end OAI.NumberTheory.Transcendence.MixedTate.MT
