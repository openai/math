module

public import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.Layer
import OAI.NumberTheory.Transcendence.PeriodBounds.TensorArrays.GeneratorLimits
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Shear

/-!
# Fixed-price totals

Compatibility with reindexing, GL, flags and changes of
equation basis — more generally, exact invariance when only
the rows change with the same solution relation.
We work with any *one* coherent tagging throughout such identities.

Adapted from Schanuel.Presentation.Lattice, Schanuel.Presentation.TotalVolume, Schanuel.Presentation.Shear,
PadicSchanuel.Lattices and TensorArrays.Round (see sources for further credits).
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open OAI.NumberTheory.Transcendence.Schanuel.Presentation OAI.NumberTheory.Transcendence.Schanuel.Presentation.Sail TensorArrays Matrix
open scoped Classical

namespace Wheel

variable (o : Wheel) {X Y : Type} [Fintype X] [Fintype Y]

section

variable [Hot]

lemma tally_pp (g : Gen X) : o.tally g.pp = o.total g := by
  cases o using Wheel.split
  · exact Totals.pp _ g
  · exact ValuedVolumeLaws.pp _ g

lemma tally_empty [IsEmpty X] (p : PP X) : o.tally p = 0 := by
  cases o using Wheel.split
  · exact Totals.empty _ p
  · exact ValuedVolumeLaws.empty _ p

lemma tally_reindex (p : PP X) (e : X ≃ Y) :
    o.tally (p.reindex e) = o.tally p := by
  cases o using Wheel.split
  · exact Totals.reindex ..
  · exact ValuedVolumeLaws.reindex ..

variable [DecidableEq X]

lemma tally_push (p : PP X) (M : Matrix X X ℂ) (h : Surj M) :
    o.tally (p.push M h) = o.tally p + o.t * Real.log (o.v M.det) := by
  cases o using Wheel.split
  · exact Totals.gl ..
  · exact ValuedVolumeLaws.gl ..

lemma tally_fiber (p : PP (X ⊕ Y)) :
    o.tally (p.push _ (Surj.fst X Y)) + o.tally p.fiber = o.tally p := by
  cases o using Wheel.split
  · exact Totals.fiber ..
  · exact ValuedVolumeLaws.fiber ..

end

omit [Fintype X] in
private lemma left_surj {U : Type} [Fintype U] (M : Matrix X Y ℂ)
    (A : Matrix Y U ℂ) (h : Surj (M * A)) : Surj M := by
  intro x
  obtain ⟨v,rfl⟩ := h x
  exact ⟨_, mulVec_mulVec ..⟩

private lemma factor [DecidableEq X] (p q : PP X) {E} (h : p.Action q 1 E) :
    ∃ (L : Matrix q.K p.K ℂ) (R : Matrix X p.K ℂ),
      q.gen.mat * E = fromBlocks L 0 R 1 * p.gen.mat ∧
      (show Matrix q.K q.portLayout.port ℂ from q.cond.mat) * E =
        L * (show Matrix p.K p.portLayout.port ℂ from p.cond.mat) := by
  obtain ⟨C,e⟩ := correction p q h
  let L := C.submatrix Sum.inl id
  let R := C.submatrix Sum.inr id
  refine ⟨L,R, ?_, ?_⟩
  · rw [e, blocks p]
    apply ext_of_mulVec_single
    intro v
    rw [add_mulVec, carry, fromRows_mulVec, zero_mulVec, ← mulVec_mulVec,
      ← mulVec_mulVec, fromRows_mulVec, fromBlocks_mulVec, zero_mulVec, one_mulVec]
    ext (i|i)
    · simp; rfl
    · rw [Pi.add_apply, add_comm]
      rfl
  · ext i j
    have := congrArg (fun M => M (.inl i) j) e
    simpa [carry] using! this

/-- Determinant of a map between frames of equal size (after choosing
an identification of the output rows). -/
private lemma total_change [DecidableEq X] (g : Gen X) (A : Matrix Y g.portLayout.port ℂ)
    (h : Surj A) (e : X ≃ Y) (M : Matrix Y X ℂ) (eqn : A = M * g.mat) :
    o.total ⟨g.portLayout,A,h⟩ = o.total g + o.t * Real.log (o.v (M.submatrix e id).det) := by
  subst A
  rw [← total_reindex _ _ e]
  exact total_push _ g _ ((left_surj _ _ h).rows e.injective)

variable {U V : Type} [Fintype U] [Fintype V]
    {m : PortLayout} {A : Matrix (U ⊕ X) m.port ℂ} {B : Matrix (V ⊕ X) m.port ℂ}

lemma tally_equation (ha : Surj A) (hb : Surj B)
    (h : ∀ v x, A *ᵥ v = PP.pad _ x ↔ B *ᵥ v = PP.pad _ x) :
    o.tally ⟨U, ⟨m,A,ha⟩⟩ = o.tally ⟨V, ⟨m,B,hb⟩⟩ := by
  let p : PP X := ⟨U, ⟨m,A,ha⟩⟩
  let q : PP X := ⟨V, ⟨m,B,hb⟩⟩
  have pq : p.Action q 1 (1 : Matrix m.port m.port ℂ) :=
    fun _ _ w => by rw [one_mulVec, one_mulVec]; exact (h ..).mp w
  have qp : q.Action p 1 (1 : Matrix m.port m.port ℂ) :=
    fun _ _ w => by rw [one_mulVec, one_mulVec]; exact (h ..).mpr w
  obtain ⟨L,R,k,l⟩ := factor p q pq
  obtain ⟨L',_,_,l'⟩ := factor q p qp
  rw [Matrix.mul_one] at k l l'
  dsimp only at l l'
  have f := left_surj L _ (l ▸ q.cond.surj)
  have g := left_surj L' _ (l' ▸ p.cond.surj)
  let e := Fintype.equivOfCardEq (le_antisymm g.card_le f.card_le)
  let d := (L.submatrix e id).det
  have w : o.total q.cond = o.total p.cond + o.t * Real.log (o.v d) :=
    total_change o p.cond _ q.cond.surj e L l
  have z : o.total q.gen = o.total p.gen + o.t * Real.log (o.v d) := by
    have z' := total_change o p.gen _ q.gen.surj (e.sumCongr (.refl _)) _ k
    have eq : (fromBlocks L 0 R (1 : Matrix X X ℂ)).submatrix (e.sumCongr (.refl _)) id =
        fromBlocks (L.submatrix e id) 0 R 1 := by
      ext (_|_) (_|_) <;> rfl
    rw [eq, det_fromBlocks_zero₁₂, det_one, mul_one] at z'
    exact z'
  change o.tally p = o.tally q
  rw [tally,tally,w,z,add_sub_add_right_eq_sub]

end Wheel

namespace TensorArrays.Tablet

variable {X Y : Type} [Fintype X] [Fintype Y] (o : Wheel)

lemma weight_congr {p q : Tablet X} (hc : p.clay = q.clay)
    (he : HEq p.Sol q.Sol) {a b} (hab : HEq a b) :
    p.weight o a = q.weight o b := by
  obtain ⟨c,k,M,h⟩ := p
  obtain ⟨_,l,N,g⟩ := q
  cases hc
  cases hab
  let p : Tablet X := ⟨c,k,M,h⟩
  let q : Tablet X := ⟨c,l,N,g⟩
  have eq : p.Sol = q.Sol := eq_of_heq he
  refine Wheel.tally_equation o (m := a.portLayout) (p.pack a).gen.surj (q.pack a).gen.surj
    (fun v x => ?_)
  change (p.pack a).Sol v x ↔ (q.pack a).Sol v x
  rw [pack_sol, pack_sol, eq]

variable [Hot]

lemma weight_head (p : Tablet (X ⊕ Y)) [DecidableEq X] (a) :
    p.head.weight o a + p.fiber.weight o a = p.weight o a := by
  unfold weight head; rw [push_pack, fiber_pack]
  exact o.tally_fiber _

lemma weight_reindex (p : Tablet X) (e : X ≃ Y) (a) :
    (p.reindex e).weight o a = p.weight o a :=
  o.tally_reindex (p.pack a) e

lemma weight_push (p : Tablet X) [DecidableEq X] (M : Matrix X X ℂ) (h : Surj M) (a) :
    (p.push M h).weight o a = p.weight o a + o.t * Real.log (o.v M.det) := by
  unfold weight; rw [push_pack, Wheel.tally_push]

lemma weight_scale (p : Tablet X) [DecidableEq X] (c hc a) :
    (p.scale c hc).weight o a =
      p.weight o a + (o.t * Real.log (o.v c)) * Fintype.card X := by
  unfold scale; rw [weight_push, det_smul, det_one, mul_one, map_pow, Real.log_pow]
  ring

variable [DecidableEq X] (p : Tablet X)

lemma weight_layer (a : p.clay.Ink) {s t : Finset X} (h : Disjoint s t) :
    (p.proj s).weight o a + (p.layer h).weight o a =
      (p.proj (s ∪ t)).weight o a := by
  have eq : (p.proj s).weight o a = (p.splitProj h).head.weight o a := by
    refine weight_congr o (p := p.proj s) (q := (p.splitProj h).head)
      rfl (heq_of_eq (funext fun v => funext fun y => propext ?_)) .rfl
    rw [sol_proj, sol_head]
    simp only [sol_splitProj]
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨Sum.elim (fun i => x i) (fun i => x i), ⟨x,hx,rfl,rfl⟩, rfl⟩
    · rintro ⟨w,⟨x,hx,e,-⟩,rfl⟩
      exact ⟨_,hx,e⟩
  rw [eq]
  exact (weight_head o (p.splitProj h) a).trans (weight_reindex o _ _ _)

lemma weight_univ (a : p.clay.Ink) :
    (p.proj Finset.univ).weight o a = p.weight o a := by
  let e : X ≃ ↥(Finset.univ : Finset X) :=
    (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm
  rw [← p.weight_reindex o e]
  refine weight_congr o (p := p.proj Finset.univ) (q := p.reindex e)
    rfl (heq_of_eq (funext fun v => funext fun y => propext ?_)) .rfl
  rw [sol_proj, sol_reindex]
  exact ⟨by rintro ⟨x,h,rfl⟩; exact h, fun h => ⟨_,h,rfl⟩⟩

lemma weight_flag (a : p.clay.Ink) (s : ℕ → Finset X) (hs : Monotone s)
    (h : s 0 = ∅) {n} (g : s n = Finset.univ) :
    ∑ i ∈ Finset.range n, (p.layer (s := s i) (t := s (i+1) \ s i)
      Finset.disjoint_sdiff).weight o a = p.weight o a := by
  let f i := (p.proj (s i)).weight o a
  have f0 : f 0 = 0 := by
    dsimp only [f]; rw [h]
    exact Wheel.tally_empty ..
  have fn : f n = p.weight o a := by dsimp only [f]; rw [g, weight_univ]
  rw [← fn, ← sub_zero (f n), ← f0, ← Finset.sum_range_sub]
  refine Finset.sum_congr rfl fun i _ => eq_sub_iff_add_eq'.mpr ?_
  dsimp only [f]
  rw [weight_layer, Finset.union_sdiff_of_subset (hs (Nat.le_succ i))]

end TensorArrays.Tablet

namespace TensorArrays.Tablet

variable [Hot] (o : Wheel)

lemma weight_frame (c : Clay) (a : c.Ink) :
    (frame c).weight o a = o.total (a.stack c.g) := by
  rw [weight, frame_pack, Wheel.tally_pp]

lemma weight_single {X : Type} [Fintype X] (g : Gen X) (a : (Clay.once g).Ink) :
    (single g).weight o a = o.total g := by
  let c := Clay.once g
  let e := Clay.onceE g
  have eq : (single g).weight o a = ((frame c).reindex e).weight o a := by
    refine weight_congr o (p := single g) (q := (frame c).reindex e)
      rfl (heq_of_eq (funext fun v => funext fun x => propext ?_)) .rfl
    rw [sol_single, sol_reindex, sol_frame]
    exact ⟨by rintro rfl; rfl, by rintro rfl; rfl⟩
  rw [eq, weight_reindex, weight_frame, ← o.total_reindex _ e.symm]
  exact o.total_pad (a.ink ()) (a.loc ()) (a.injective ())
    (a.stack_ink c.g ()) (fun x _ h => a.stack_zero c.g () x h)

end TensorArrays.Tablet
end OAI.NumberTheory.Transcendence.PeriodBounds
