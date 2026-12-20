module
public import OAI.NumberTheory.RankCircuits.Crystal.Neutral
public import OAI.NumberTheory.RankCircuits.Crystal.Litmus
public import OAI.NumberTheory.RankCircuits.Archive.ClonePM
public import OAI.NumberTheory.RankCircuits.Archive.Lift

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.Igneous
open NSA

open Growth ScaleSeq Square

abbrev Irises (E : EC.Env) := (field E).irises
abbrev Iris (E : EC.Env) := (field E).Iris
abbrev Roving (E : EC.Env) := Arr (Irises E) (ActorMat E)

variable {E : EC.Env} {I J : Obj.{0}}

/-- Adaptive operator is a local isometry at all p-places. -/
@[internal] def Poised (p : HPrime) (u : Roving E) :=
  ∀ i : Iris E, i.p = p → i.Neutral (u i)

/-- Cheap, with good clearance. -/
@[internal] def Lacquer (E : EC.Env) (A : (field E).mat I I) :=
  ∃ d : ℕˢ, NF.Clears A ((field E).nn d) sealCost ∧
    ∀ p : HPrime, TestPrime E p → ¬ p.nat ∣ d


@[trop_unfold] def harborSize := hnceil (Q 100000000)

@[internal] def Harbor (E : EC.Env) (p : HPrime) :=
  TestPrime E p ∧ p.nat ≤ harborSize

/-- Strong coupon condition: especially cheap, and units uniformly at testing harbors. -/
@[internal] def Varnish (E : EC.Env) [HFinite I] (A : (field E).mat I I) :=
  Lacquer E A ∧ NF.Full A ∧ ∀ p, Harbor E p → (field E).UnitAt p A

/-- Numerator-denominator accuracy certificate. At a harbor. -/
@[internal] def Seal (p : HPrime) (u : Roving E) (A B : ActorMat E) :=
  Varnish E A ∧ Varnish E B ∧
  (∀ i : Iris E, i.p = p → i.Capped (p.num⁻¹ ^ sealDepth) (B * u i - A))

variable [HFinite I] [HFinite J]

theorem Lacquer.clone {A : (field E).mat I I} (h : Lacquer E A)
    {F : (field E).mat I I → (field E).mat J J} (hf : NF.Clones F) :
    Lacquer E (F A) := by
  obtain ⟨d,g,n⟩ := h; exact ⟨d,hf.clears g,n⟩

lemma roving_one (i : Iris E) : (1 : Roving E) i = 1 := by standardize; rfl
lemma roving_mul (u v : Roving E) (i : Iris E) :
    (u*v) i = u i * v i := by standardize; rfl

@[internal] def counter (u : Roving E) : Roving E := opack fun i => (u i)⁻¹

lemma counter_apply (u : Roving E) (i) : counter u i = (u i)⁻¹ := by standardize; rfl

namespace Poised
variable {p : HPrime} {u v : Roving E}

lemma one (E p) : Poised p (1 : Roving E) := fun i _ => by rw [roving_one]; exact .one

lemma mul (h : Poised p u) (g : Poised p v) : Poised p (u*v) :=
  fun i e => by rw [roving_mul]; exact (h i e).mul (g i e)

lemma counter' (h : Poised p u) : Poised p (counter u) :=
  fun i e => by rw [counter_apply]; exact (h i e).inv

end Poised

end OAI.NumberTheory.RankCircuits.Igneous

namespace OAI.NumberTheory.RankCircuits.Square.NF
open NSA
variable {k : NF} {I J : Obj.{0}} [HFinite I] [HFinite J] {i : k.Iris}
  {F : k.mat I I → k.mat J J} {A : k.mat I I}

lemma Clones.capped (h : Clones F) {t} (ht : 0 ≤ t) (g : i.Capped t A) :
    i.Capped t (F A) := by
  intro x y
  rcases h.entry A x y with e | ⟨u,v,e⟩
  · rw [e]
    standardize with ht; simpa
  · rw [e]; exact g u v

lemma Clones.neutral (h : Clones F) (g : i.Neutral A) : i.Neutral (F A) :=
  .linv (by rw [←h.mul,g.1.inv_mul,h.one]) (h.capped zero_le_one g.2.1)
    (h.capped zero_le_one g.2.2)

end OAI.NumberTheory.RankCircuits.Square.NF
