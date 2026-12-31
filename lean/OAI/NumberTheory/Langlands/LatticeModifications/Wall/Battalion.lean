module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.SoundDzero
public import OAI.NumberTheory.Langlands.WallPolicy
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Bunker.Site

/-!
# Horizontal relations on a bunker

With Dzero soundness, a homogeneous (even arbitrary) polynomial
in horizontal operators giving a Dzero line relation at one stage
is a desk relation eventually. Used at a summit.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Tangent Filter Lab

variable {R : Roster} {S : Shape R} {σ : Type}

def Bunker.battalion (B : Bunker S)
    (L : ∀ i, (σ → ℝ) →ₗ[ℝ] EPicR (B.M i).special.gd) :
    Counter.Battalion S σ where
  I := B.I
  q i := ⟨_,B.M i,L i⟩
  moves := B.moves

lemma Bunker.Policy.rich {B : Bunker S} (p : B.Policy)
    {L : ∀ i, (σ → ℝ) →ₗ[ℝ] EPicR (B.M i).special.gd}
    (h : ∀ i, ((B.battalion L).q i).Healthy)
    (e : ∀ ⦃i j f⦄, f ∈ B.moves i j → ∀ x, L j x = EPicR.pull f.map (L i x)) :
    (B.battalion L).Rich where
  sees i := (p.day i).sees
  nice a := ⟨(p.transfer a).toOK,e a⟩
  id := p.id
  comp := p.comp
  healthy := h
  floor i := ⟨(p.day i).chart,(p.day i).airy,(p.day i).tiled,(p.day i).flat⟩
  tiny := p.tiny
  meets := p.split

def Counter.hMark (Q : Counter S σ) :
    SymmetricAlgebra ℝ (σ → ℝ) →ₐ[ℝ] Q.Symbol :=
  SymmetricAlgebra.lift (Q.mark.comp Q.hor)

lemma Counter.hMark_ι (Q : Counter S σ) (x) :
    Q.hMark (SymmetricAlgebra.ι ℝ _ x) = Q.mark (Q.hor x) := by
  unfold hMark
  simp

variable [Finite σ]

lemma Counter.Battalion.Move.poly_hMark {b : Counter.Battalion S σ} [b.Rich] {i j}
    (f : b.Move i j) (x) :
    f.poly ((b.q i).sign ((b.q i).hMark x)) = (b.q j).sign ((b.q j).hMark x) := by
  suffices (f.poly.restrictScalars ℝ).comp ((b.q i).sign.comp (b.q i).hMark) =
      (b.q j).sign.comp (b.q j).hMark by
    exact DFunLike.congr_fun this x
  refine SymmetricAlgebra.algHom_ext (LinearMap.ext fun y => ?_)
  change f.hom.poly ((b.q i).sign ((b.q i).hMark (SymmetricAlgebra.ι ℝ _ y))) =
    (b.q j).sign ((b.q j).hMark (SymmetricAlgebra.ι ℝ _ y))
  rw [hMark_ι,hMark_ι,sign_mark,sign_mark,Desk.Hom.poly_deriv]
  change (b.q j).desk.deriv (f.ref.toMap.vec _) = _
  rw [Map.vec_hor,Refine.wd]

def Counter.Rubbed (Q : Counter S σ) (x) := Dzero _ (Q.color (Q.hMark x))

def Counter.Vanishes (Q : Counter S σ) (x) :=
  Q.desk.ZeroOn [Q.desk.top] (Q.sign (Q.hMark x))

lemma Counter.Battalion.Move.vanishes {b : Counter.Battalion S σ} [b.Rich] {i j}
    (f : b.Move i j) {x} (h : (b.q i).Vanishes x) : (b.q j).Vanishes x := by
  unfold Vanishes
  rw [← f.poly_hMark]
  refine Desk.ZeroOn.mono ?_ (f.hom.zeroOn h)
  simpa using f.hom.top

lemma Bunker.eventually_vanishes (sound : Counter.Battalion.SoundDzeroAPI.{1})
    {B : Bunker S} {L : ∀ i, (σ → ℝ) →ₗ[ℝ] EPicR (B.M i).special.gd} [(B.battalion L).Rich]
    {i x} (h : ((B.battalion L).q i).Rubbed x) :
    ∀ᶠ k in B.skyfilter, ((B.battalion L).q k).Vanishes x := by
  obtain ⟨j,f,h⟩ := sound (B.battalion L) i _ h
  rw [f.poly_hMark] at h
  filter_upwards [B.eventually_below j] with k hk
  obtain ⟨g,m⟩ := hk
  exact (show (B.battalion L).Move j k from ⟨g,m⟩).vanishes h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
