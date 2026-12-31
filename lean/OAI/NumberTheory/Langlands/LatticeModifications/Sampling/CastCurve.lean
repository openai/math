module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cast.Radiate
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ShellLaw
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Tape
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.ZoomLimit
import OAI.AlgebraicGeometry.Langlands.ClassicalAffinoidPoints
import OAI.AlgebraicGeometry.Langlands.Berk.CurvePSH

/-! # Dial trajectories over curves -/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open Polynomial in
lemma InRoot.pull {K : Type} [NontriviallyNormedField K] {d}
    {A : Type} [CommRing A] [Algebra K A] (g : InRoot d K) (y : Vec d A) (t : A) :
    ∃ a : A, ∀ z : A →ₐ[K] K, z a = g.val ⟨z ∘ y,z t⟩ := by
  refine ⟨(g.map (MvPolynomial.aeval y).toRingHom).eval t, fun z => ?_⟩
  rw [val, fiber]
  show z.toRingHom _ = _
  have e : z.toRingHom.comp (MvPolynomial.aeval y).toRingHom = MvPolynomial.eval (z ∘ y) := by
    ext <;> simp
  rw [← eval_map_apply, map_map,e]
  rfl


namespace Cast

open AlgebraicGeometry.Langlands

open AG Space Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level] {σ : Type}
    {Y : Deck O σ} {D : Setting R} {r : Reading D O}
    {F : FieldOver R.toGround} {C : Scene S F}
    {s₀ : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)} {P : Y.Spar}
    {d : ℕ} {H : Hasse s₀ d} {B : Set (Face H)} {N : Cone d}
    {ct : Y.Activation r C}
    {X : Type} [MulAction R.JAll X] {W : World C σ X}
    {ℓ : D.Stone} {m : ℝ} {u : X → ℝ}
open Shape MulOpposite Filter _root_.Topology
open scoped Ultra

variable {l : Lantern H} {t : unitBall F.K}
variable {c : Foil l F} {b q : ℝ} (a : Cast c W ct b)
    {z : World.Dial S F σ} {p' : World.Display C σ X}
    {v : Vec d F.K} {n : Node d F.K}

section
variable {A : Type} [NormedCommRing A] [NormedAlgebra F.K A]
  [IsUltrametricDist A] [CompleteSpace A] [Affinoid F.K A] [Nontrivial A]
  (y : Vec d A) (t : A)
  (h : ∀ z : A →ₐ[F.K] F.K, c.deck.Has ⟨z ∘ y,z t⟩)
include h

omit [Nontrivial A] in
private lemma pull_coord (i) :
    ∃ x : Ban F.K A, ∀ z, Ban.eval z x = a.dial ⟨z ∘ y,z t⟩ i := by
  obtain ⟨g,k,T⟩ := a.shines.rat a.τ i
  obtain ⟨u,p⟩ := g.pull y t
  obtain ⟨r,m⟩ := k.pull y t
  have unit : IsUnit r :=
    (Affinoid.isUnit_iff F.K r).mpr fun z => (m z).trans_ne (T _ (h z)).1
  obtain ⟨v,hv⟩ := isUnit_iff_exists_inv.mp unit
  let b := (Lantern.finger a.τ i : F.K)
  refine ⟨Ban.of F.K A (algebraMap F.K A b * (u * v)^l.relay.q), fun z => ?_⟩
  have zv : z v = (z r)⁻¹ := eq_inv_of_mul_eq_one_left (by rw [mul_comm,← map_mul,hv,map_one])
  rw [Ban.eval_of,map_mul,map_pow,map_mul,zv,m,p,← div_eq_mul_inv,z.commutes]
  exact (T _ (h z)).2.symm

private lemma pull :
    ∃ d : F.FlatVec (World.Index S σ) A,
      (∀ i, ‖d i‖ < 1) ∧ (∀ i, ‖d (.inr i)‖ < ‖a.τ i‖) ∧
      ∀ z, d.atPt z = a.dial ⟨z ∘ y,z t⟩ := by
  obtain ⟨_,p,u,hb⟩ := a.shines.dial_small a.still
  choose x hx using a.pull_coord y t h
  have fn : ∀ i : World.Index S σ, (Lantern.finger a.τ i : unitBall F.K) ≠ 0
    | .inl _ => one_ne_zero
    | .inr i => a.nz i
  have b i : ‖x i‖ < ‖(Lantern.finger a.τ i : unitBall F.K)‖ := by
    refine lt_of_le_of_lt ?_ (mul_lt_of_lt_one_right (norm_pos_iff.mpr (fn i)) u)
    refine (Ban.norm_le_iff (mul_nonneg (norm_nonneg _) p.le)).mpr fun z => ?_
    rw [hx]
    exact hb _ _ (h z) i
  have l i : ‖x i‖ < 1 :=
    (b i).trans_le (Lantern.finger a.τ i : unitBall F.K).property
  exact ⟨fun i => ⟨_, (l i).le⟩,l,fun i => b (.inr i),
    fun z => funext fun i => Subtype.ext (hx i z)⟩

end

lemma probe {cr : Y.Crest ct} {V} (tape : W.Tape cr s₀ Z V ℓ m u)
    {g : R.JAll} (e : op g • ℓ ∈ l.root.event r)
    (hn : c.deck.Has n) {x : X} {t} (ht : b ≤ t)
    (hx : W.near t (g • a.seat n) x) (C : ℝ) :
    ∃ f : Node d F.K → X, f n = x ∧
      (∀ m, c.deck.Has m → W.near t (g • a.seat m) (f m)) ∧
      c.deck.Curve (fun m => u (f m) - C) := by
  obtain ⟨x,rfl⟩ := (MulAction.toPerm g).surjective x
  change W.near _ _ (g • x) at hx
  have hx' : W.near t (a.seat n) x := by simpa using a.valid.smul hx g⁻¹
  obtain ⟨p,hp,rfl,v⟩ := a.path hn ht hx'
  let s n := p.site (a.dial n)
  refine ⟨fun n => g • s n, rfl, fun n hn => a.valid.smul (v n hn).1 _, ?_,?_⟩
  · obtain ⟨B,h⟩ := tape.loc.below
    refine ⟨max (C-B) (m-C),fun n _ => abs_sub_le_iff.mpr ?_⟩
    exact ⟨le_max_of_le_right (sub_le_sub (tape.loc.above _) le_rfl),
           le_max_of_le_left (sub_le_sub le_rfl (h (Set.mem_range_self _)))⟩
  intro A _ _ _ _ _ _ y z k curve
  obtain ⟨d,i,j,q⟩ := a.pull y z k
  obtain ⟨ok,arc,w,still,m⟩ := hp.lift d i j

  simp only [q] at ok m
  have test : W.Test ct s₀ (op g • ℓ) arc w (fun x => s ⟨x ∘ y,x z⟩) := by
    refine ⟨curve,still,⟨l.root,H.sub _ l.endPt,fun x => ?_⟩,ok,fun x => ?_⟩
    · rw [(m x).1,(m x).2]
      exact ((v _ (k x)).2 _ e).root
    · rw [(m x).1,(m x).2]
      exact hp.has (a.good (k x))
  intro j hj
  simp_rw [neg_sub']
  exact (tape.flat g test j hj).add_harm (.const _)

end Cast
end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
