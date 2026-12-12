module

public import OAI.NumberTheory.Transcendence.Modularity.LLC.FExtraction
public import OAI.NumberTheory.Transcendence.Modularity.LLC.FSlices
public import OAI.NumberTheory.Transcendence.Modularity.LLC.TOne
import OAI.NumberTheory.Transcendence.Modularity.LLC.FAdic
import OAI.NumberTheory.Transcendence.Deep.Et.OneTorsion

/-! # Stalks criterion

Assume a family of schemes over a good frame tower. At each infinite
point x, assume arithmeticity of its stabilizer and the continuity
condition on the finite-coefficient H¹ stalks, tested at finite moves.
Deduce the stalks part of supersingular glue.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing


open Nat (Primes)
open CategoryTheory AlgebraicGeometry
open scoped CScalar

variable {q : Primes} (p : Primes)

def coeff : Scheme.{0}ᵒᵖ ⥤ ModuleCat.{0} ℂ where
  obj U := ModuleCat.of ℂ (Et.oneC U.unop p)
  map f := ModuleCat.ofHom (Et.pullOneC p f.unop)
  map_id _ := by ext; simp
  map_comp _ _ := by ext; simp

private lemma good (ne : p ≠ q) : GoodFiltration p (Dq.filtration q) where
  normal _ := inferInstance
  anti := Dq.filtration_antitone q
  unit {m n} _ := by
    obtain ⟨k,e⟩ := Dq.filtration_relIndex q m n
    rw [e,Nat.cast_pow]
    apply IsUnit.pow
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff, Nat.coprime_primes p.2 q.2]
    exact fun h => ne (Subtype.ext h)

namespace Frames.Family

variable {d : ℕ} {F : Frames q d} {H : Type*} [Group H]
variable (T : F.Family H Scheme.{0})

/-- Continuity condition at level m along an infinite point.
Deep enough stabilizer elements act trivially on the given class; this
is phrased as agreement of pullbacks at a sufficiently deep level. -/
def Continuity (x : F.Pt) (m : DLvl q d) (A : Arithmetic x.stab) : Prop :=
  ∀ (k : ℕ) (v : Et.tower (T.obj (x m)) p 1 k),
    ∃ j, ∀ a ∈ A.filtration j, ∃ n : DLvl q d, ∃ r : Reach m n a.1,
      ∃ e : F.move r (x n) = x m,
      (Et.pullTower p 1 (T.map r 1 e)).f k v =
      (Et.pullTower p 1 (T.fall x r.le)).f k v

private lemma pull_comp {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (k : ℕ) (v) :
    (Et.pullTower p 1 (f ≫ g)).f k v =
      (Et.pullTower p 1 f).f k ((Et.pullTower p 1 g).f k v) := by
  rw [Et.pullTower_comp]; rfl

private lemma approx (ne : p ≠ q) (x : F.Pt) (m) (A : Arithmetic x.stab)
    (c : T.Continuity p x m A) :
    Nonempty (Approx
      (fun n => (A.filtration n).map (MonoidHom.inl _ H)) (T.stalk (coeff p) m x)) := by
  have g : GoodFiltration p A.filtration := (good p ne).comap A.ram
  refine (g.inl H).approx (fun a => Et.pullTower p 1 (T.loop x m a)) ?_ ?_ ?_ _
    (Et.oneCEquiv _ _).symm ?_
  · rw [loop_one, Et.pullTower_id]
  · intro a b
    rw [loop_mul, Et.pullTower_comp]
  · intro k v
    obtain ⟨j,hj⟩ := c k v
    refine ⟨j,?_⟩
    rintro _ ⟨a,ha,rfl⟩
    obtain ⟨n,r,e,h⟩ := hj a ha
    have t : T.loop x m (MonoidHom.inl _ H a) =
        inv (T.fall x r.le) ≫ T.map r 1 e := by
      rw [← cancel_epi (T.fall x r.le), IsIso.hom_inv_id_assoc]
      exact T.fall_transport ..
    rw [t, pull_comp, h, ← pull_comp,
        IsIso.inv_hom_id, Et.pullTower_id]
    rfl
  · intro a v
    exact Et.oneCEquiv_symm_pull ..

theorem stalks [JLSingle]
    (hs : ∀ f : NF 0, (f.away {q}).IsSmooth)
    (G : F.Good) (ne : p ≠ q) (m : DLvl q d)
    (cont : ∀ x : F.Pt, ∃ A : Arithmetic x.stab, T.Continuity p x m A)
    {s : DSys q d} {ρ : Representation ℂ (Away q × H) s.Col}
    (L : T.Slices (coeff p) s ρ) :
    StalksGlue q (Rep.of ρ) := by
  choose A h using cont
  exact stalksGlue_of hs (fun i : F.Orbit => i.out.stab) (fun i => A i.out) _
    (fun i => T.stalk (coeff p) m i.out) (fun i => T.approx p ne _ _ _ (h i.out))
    (fun f => (L.fibered m G).decompose G (hs f))

end Frames.Family

end OAI.NumberTheory.Transcendence.Modularity.LLC.Supersing
