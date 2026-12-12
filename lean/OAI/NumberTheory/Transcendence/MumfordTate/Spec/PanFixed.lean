module

public import OAI.NumberTheory.Transcendence.MumfordTate.Spec.FromPan
public import OAI.NumberTheory.Transcendence.Groups.RSys.Invariants
import OAI.NumberTheory.Transcendence.Exponential.Siegel.Form
import OAI.NumberTheory.Transcendence.Groups.RationalPoint

/-! Persistent Hodge vectors and finiteness of orbit. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
open Groups Curves Matrix
open scoped ComplexOrder

variable {r : ℕ} {f : MvPolynomial (Fin r) ℂ} {a : DOpen f} {V : View f a}
variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
variable {X : V.Pan n} {Y : V.Pan m} {w u : ℤ} {B : Matrix n n ℂ} {D : Matrix m m ℂ}

/-- Rational Hodge vector at a branch. -/
def Holds (X : V.Pan n) (b : Route a) : (n → ℂ) → Prop :=
  (frame X b.2).IsInvariant

def Lasts (X : V.Pan n) (v : n → ℂ) : Prop :=
  ∀ b, Holds X b v

variable {b : Route a} {v : n → ℂ}


lemma holds_iff :
    Holds X b v ↔ IsRationalPoint ℚ v ∧ ∀ t, (X.T (.hod _ b.2 t)).val *ᵥ v = v := by
  rw [Holds, RSys.isInvariant_iff, and_iff_right (isRationalPoint_top _)]
  rfl

lemma Holds.coords (h : Holds X b v) (i : n) : ∃ q : ℚ, ↑q = v i :=
  isRationalPoint_iff.mp (isRationalPoint_pi_iff.mp (holds_iff.mp h).1 i)

lemma Holds.map (h : Holds X b v) {F} (g : X.IsHom Y F) : Holds Y b (F *ᵥ v) :=
  RSys.IsInvariant.map h (g.restrict le_rfl (.hod _ b.2))

lemma Lasts.map (h : Lasts X v) {F} (g : X.IsHom Y F) : Lasts Y (F *ᵥ v) :=
  fun b => (h b).map g

lemma lasts_zero (X : V.Pan n) : Lasts X 0 :=
  fun _ => holds_iff.mpr ⟨by intro σ _; simp, fun _ => mulVec_zero _⟩

lemma Lasts.add (h : Lasts X v) {v'} (k : Lasts X v') : Lasts X (v + v') := by
  intro b
  obtain ⟨hr,hf⟩ := holds_iff.mp (h b)
  obtain ⟨kr,kf⟩ := holds_iff.mp (k b)
  exact holds_iff.mpr ⟨hr.add kr, fun t => by rw [mulVec_add, hf, kf]⟩

lemma Holds.weight (h : Holds X b v) (s : PureFor X w B) (hv : v ≠ 0) : w = 0 :=
  (s.pure _ b.2).eq_of_act hv (by intro z; rw [(holds_iff.mp h).2]; simp)


noncomputable abbrev rootRoute (a : DOpen f) : Route a := ⟨a, .refl _⟩

lemma PureFor.turn (s : PureFor X w B) (h : Lasts X v) (p) (δ) :
    Lasts X ((wheel X p δ).val *ᵥ v) :=
  fun b => RSys.IsInvariant.map (h ⟨_, δ.trans b.2⟩) (s.wheel_hom p δ b.2)

open Exponential.Siegel

omit [DecidableEq n] in
lemma finite_int_level {H : Matrix n n ℂ} (h : H.PosDef) (c : ℝ) (d : ℂ) (hd : d ≠ 0) :
    {x : n → ℂ | (star x ⬝ᵥ H *ᵥ x).re = c ∧ ∀ i, ∃ k : ℤ, ↑k = d * x i}.Finite := by
  obtain ⟨r, hr, hq⟩ := quad_lower_bound (isCompact_singleton (x := ()))
    (fun _ v => (star v ⬝ᵥ H *ᵥ v).re)
    (by unfold Function.uncurry; fun_prop)
    (fun _ _ _ hx => (Complex.pos_iff.mp (h.dotProduct_mulVec_pos hx)).1)
    (by
      intro _ _ a v
      rw [← IsScalarTower.algebraMap_smul ℂ a v,
        star_smul, smul_dotProduct, mulVec_smul, dotProduct_smul]
      simp [sq, mul_assoc])
  let b := ‖d‖ * Real.sqrt (c/r)
  refine (Set.Finite.pi' (fun _ => (finite_int_bound b).image
    (fun k : ℤ => d⁻¹ * k))).subset ?_

  rintro x ⟨hx,h⟩ i
  obtain ⟨k,hk⟩ := h i
  refine ⟨k, ?_, by beta_reduce; rw [hk, inv_mul_cancel_left₀ hd]⟩
  change ‖(k : ℝ)‖ ≤ _
  rw [Real.norm_eq_abs, ← Complex.norm_intCast, hk, norm_mul]
  exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm x i).trans <|
    Real.le_sqrt_of_sq_le ((le_div_iff₀' hr).mpr ((hq () rfl x).trans_eq hx))) (norm_nonneg _)


lemma PureFor.finite_turn (s : PureFor X w B) (h : Lasts X v) (p) :
    (Set.range (fun δ => (wheel X p δ).val *ᵥ v)).Finite := by
  let r := rootRoute a
  choose q hq using (h r).coords
  obtain ⟨d,hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) q
  choose k hk using hd
  have ke i : (k i : ℂ) = d.val * v i := by
    simpa [hq,zsmul_eq_mul] using congrArg (Rat.cast (K := ℂ)) (hk i)
  refine (finite_int_level (s.polarization _ r.2).posDef
    (star v ⬝ᵥ B *ᵥ v).re (d.val : ℂ)
    (by exact_mod_cast nonZeroDivisors.ne_zero d.property)).subset ?_
  rintro _ ⟨δ, rfl⟩
  beta_reduce
  constructor
  · rw [RSys.restrict_T, ← mulVec_mulVec, (holds_iff.mp (s.turn h p δ r)).2, star_mulVec,
      ← dotProduct_mulVec, (s.wheel_rat p δ).conjTranspose_eq]
    simp only [mulVec_mulVec, ← Matrix.mul_assoc, wheel, s.loop_isom]
  · intro i
    choose M hM using s.wheel_int p δ i
    exact ⟨M ⬝ᵥ k, by simp [mulVec, dotProduct, hM, ke, Finset.mul_sum,
      mul_left_comm (d.val : ℂ)]⟩


structure Tracks (X : V.Pan n) (v : n → ℂ) : Prop where
  lasts : Lasts X v
  turn p δ : Lasts X ((wheel X p δ).val *ᵥ v)
  finite p : (Set.range (fun δ => (wheel X p δ).val *ᵥ v)).Finite

lemma PureFor.tracks (s : PureFor X w B) (h : Lasts X v) : Tracks X v :=
  ⟨h, s.turn h, s.finite_turn h⟩

lemma Tracks.zero (X : V.Pan n) : Tracks X 0 :=
  ⟨lasts_zero X, fun _ _ => by rw [mulVec_zero]; exact lasts_zero X,
    fun _ => (Set.finite_singleton 0).subset (Set.range_subset_iff.mpr fun _ => mulVec_zero _)⟩

lemma Tracks.add (h : Tracks X v) {v'} (h' : Tracks X v') : Tracks X (v + v') := by
  refine ⟨h.lasts.add h'.lasts, fun _ _ => ?_, fun p => ?_⟩
  · rw [mulVec_add]
    exact (h.turn _ _).add (h'.turn _ _)
  · refine (((h.finite p).prod (h'.finite p)).image (fun x => x.1 + x.2)).subset ?_
    rintro _ ⟨δ,rfl⟩
    exact ⟨(_, _), ⟨⟨δ,rfl⟩,⟨δ,rfl⟩⟩, (mulVec_add ..).symm⟩

lemma Tracks.map (h : Tracks X v) {F} (g : X.IsHom Y F) : Tracks Y (F *ᵥ v) := by
  refine ⟨h.lasts.map g, fun p δ => ?_, fun p => ?_⟩
  · rw [mulVec_mulVec, wheel, ← g.comm, ← mulVec_mulVec]
    exact (h.turn p δ).map g
  · refine ((h.finite p).image F.mulVec).subset ?_

    rintro _ ⟨δ,rfl⟩
    exact ⟨_, ⟨δ,rfl⟩, by simp only [wheel, mulVec_mulVec, g.comm]⟩


/-- If Hodge for the sample routes, then tracks. -/
def Covers (X : V.Pan n) (S : Set (Route a)) : Prop :=
  ∀ v, (∀ b ∈ S, Holds X b v) → Tracks X v

variable {S : Set (Route a)}

lemma Covers.empty [IsEmpty n] : Covers X S :=
  fun v _ => by rw [Subsingleton.elim v 0]; exact Tracks.zero X

lemma Covers.sum (h : Covers X S) (k : Covers Y S) : Covers (X.sum Y) S := by
  intro v hv
  rw [← one_mulVec v, ← matInl_mul_matFst_add, add_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec]
  exact ((h _ fun _ hb => (hv _ hb).map (X.isHom_matFst Y)).map (X.isHom_matInl Y)).add
    ((k _ fun _ hb => (hv _ hb).map (X.isHom_matSnd Y)).map (X.isHom_matInr Y))


lemma Covers.iso (h : Covers Y S) (i : X.Isomorphic Y) : Covers X S := by
  intro v hv
  obtain ⟨F,g,b⟩ := i
  obtain ⟨G,g',e,_⟩ := g.exists_inverse b
  rw [← one_mulVec v, ← e, ← mulVec_mulVec]
  exact (h _ fun _ hb => (hv _ hb).map g).map g'

end OAI.NumberTheory.Transcendence.MumfordTate.Spec.View
