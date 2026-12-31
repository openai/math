module
public import OAI.NumberTheory.Langlands.Period.Classic.Narrow
public import OAI.NumberTheory.Langlands.Period.Classic.S.Semistable
public import OAI.NumberTheory.Langlands.DSt

/-!
# Agreement with classical crystalline and semistable period spaces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.Period.Classic

open _root_.OAI.NumberTheory.Langlands.Witt ArithmeticGeometry.Langlands.FF Filter Topology


open Function

variable {k E A B D T Y G : Type} [Field k] [Field E] [Algebra k E] [Group G]
  [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  [AddCommGroup D] [Module k D] [AddCommGroup T] [Module k T]
  [AddCommGroup Y] [Module E Y]

def embodied (ρ : Representation k G B)
    (s : G → Module.End k A) (e : A → B) (i : Injective e)
    (eq : ∀ g x, e (s g x) = ρ g (e x)) :
    Representation k G A where
  toFun := s
  map_one' := LinearMap.ext (fun _ => i (by rw [eq,map_one]; rfl))
  map_mul' g h := LinearMap.ext (fun _ => i (by simp only [Module.End.mul_apply,eq,map_mul]))

lemma tensor_sq (a : A →ₗ[k] B) (b : B →ₗ[k] D)
    (c : A →ₗ[k] T) (d : T →ₗ[k] D)
    (h : ∀ x, b (a x) = d (c x)) (x : PT k E Y A) :
    PT.map LinearMap.id b (PT.map LinearMap.id a x) =
      PT.map LinearMap.id d (PT.map LinearMap.id c x) := by
  rw [PT.map_map,PT.map_map,show b.comp a = d.comp c from LinearMap.ext h]

variable {p : ℕ} [Fact p.Prime]
variable [Theory] [WittData]

variable [Algebra ℚ_[p] E] (X : FRep E G) (i : G →* Gp p)

namespace C

variable [Theta] [PeriodRings] [PeriodRingFacts] [PeriodRealization]

def rep : Representation ℚ_[p] G (C p) :=
  embodied (BdR.rep i) (fun g => (act (i g)).toLinearMap)
    (embed p) (embed_injective p) (fun g => embed_act (i g))

lemma equiv_embed (g x) :
    (embed p).toLinearMap (rep i g x) = BdR.rep i g ((embed p).toLinearMap x) :=
  embed_act (i g) x

lemma equiv (g x) :
    (compare p).toLinearMap (BCris.rep i g x) = rep i g ((compare p).toLinearMap x) :=
  (act_compare (i g) x).symm

abbrev periods := X.periods (rep i)

def toDR : (periods X i) →ₗ[E] (X.DdR i) :=
  induced X _ (equiv_embed i)

/-- The map on periods induced by the ring inclusion. -/
def toClassic : (X.DCris i) →ₗ[E] (periods X i) :=
  induced X _ (equiv i)

variable [TLaws]
theorem comparison (hi : IsOpen (Set.range i)) :
    Bijective (toClassic X i) := by
  have := X.finiteDdR hi
  exact narrow_periods X _ (equiv i) (compare_injective p)
    (F p).toLinearMap (fun g x => (act_F (i g) x).symm) (F_injective p)
    (fun _ h k x hx => narrow h k x hx)
    (FiniteDimensional.of_injective (toDR X i)
      (inj X _ (equiv_embed i) (embed_injective p)))

lemma intertwine_F (x : X.DCris i) :
    PT.map LinearMap.id (F p).toLinearMap (toClassic X i x).val =
      (toClassic X i (X.DCrisPhi i x)).val :=
  tensor_sq (compare p).toLinearMap (F p).toLinearMap
    (BCris.phi p).toLinearMap (compare p).toLinearMap F_compare x.val

end C

namespace S

open ArithmeticGeometry.Langlands

variable [Theta] [PeriodRings] [PeriodRingFacts] [PeriodRealization]
variable [TLaws] [Divisors] [Sen.TateH0]

def rep : Representation ℚ_[p] G (S p) :=
  embodied (BdR.rep i) (fun g => (act (i g)).toLinearMap)
    (embed p) (embed_injective p) (fun g => embed_act (i g))

lemma equiv_embed (g x) :
    (embed p).toLinearMap (rep i g x) = BdR.rep i g ((embed p).toLinearMap x) :=
  embed_act (i g) x

lemma equiv (g x) :
    (compare p).toLinearMap (BSt.rep i g x) = rep i g ((compare p).toLinearMap x) :=
  (act_compare (i g) x).symm

abbrev periods := X.periods (rep i)

def toDR : (periods X i) →ₗ[E] (X.DdR i) :=
  induced X _ (equiv_embed i)

/-- The map on periods induced by the ring inclusion. -/
def toClassic : (X.DSt i) →ₗ[E] (periods X i) :=
  induced X _ (equiv i)

theorem comparison (hi : IsOpen (Set.range i)) :
    Bijective (toClassic X i) := by
  have := X.finiteDdR hi
  exact narrow_periods X _ (equiv i) (compare_injective p)
    (F p).toLinearMap (fun g x => (act_F (i g) x).symm) (F_injective p)
    (fun _ h k x hx => narrow h k x hx)
    (FiniteDimensional.of_injective (toDR X i)
      (inj X _ (equiv_embed i) (embed_injective p)))

lemma intertwine_F (x : X.DSt i) :
    PT.map LinearMap.id (F p).toLinearMap (toClassic X i x).val =
      (toClassic X i (X.DStPhi i x)).val :=
  tensor_sq (compare p).toLinearMap (F p).toLinearMap
    (BSt.phi p).toLinearMap (compare p).toLinearMap F_compare x.val

lemma intertwine_N (x : X.DSt i) :
    PT.map LinearMap.id (N p) (toClassic X i x).val =
      (toClassic X i (X.DStN i x)).val :=
  tensor_sq (compare p).toLinearMap (N p)
    (BSt.N p) (compare p).toLinearMap N_compare x.val
