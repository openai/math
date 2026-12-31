module

public import OAI.NumberTheory.Langlands.Law.PortVal
public import OAI.NumberTheory.Langlands.Law.Pair
public import OAI.NumberTheory.Langlands.TFun.Coeff
public import OAI.NumberTheory.Langlands.AF.Scales
import OAI.NumberTheory.Langlands.ActionA.InternalBasic
import OAI.NumberTheory.Langlands.LawObservations
public import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import OAI.CategoryTheory.Langlands.TensorScaling
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-!
# Port value calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open scoped Ac

open Law

variable {A B C D : Ac.{0}}

/-- Essential surjectivity for bipartite ports. -/
def AF.PortSurj (F : AF A B) : Prop :=
  ∀ {ι : Type} [Fintype ι] (p : Fmt B ι), ∃ q, Nonempty (Fmt.Iso (Fmt.map q F) p)

theorem AF.portSurj_of_roof {F : AF A B} (he : F.EssSurj)
    (hr : ∀ {X Y} (f : Mor (F X) (F Y)),
      ∃ (Z : A) (i : IsoA (F Z) (F X)) (g : Mor Z Y), F.map g = i.hom ≫ₐ f) :
    F.PortSurj := by
  classical
  intro ι _ p
  obtain ⟨Y, ⟨e⟩⟩ := he p.tgt
  obtain ⟨X, ⟨d⟩⟩ := he p.src
  let Ys : ι → A := fun _ => Y
  obtain ⟨Z,i,g,hg⟩ := hr ((bipro.lift (X := fun j => F (Ys j))
    (fun j => d.hom ≫ₐ p.arr j ≫ₐ e.inv)) ≫ₐ (F.biproIso Ys).inv)
  refine ⟨⟨Z,Y, fun j => g ≫ₐ bipro.proj Ys j⟩, ⟨⟨i.trans d, e, fun j => ?_⟩⟩⟩
  change F.map (g ≫ₐ bipro.proj Ys j) ≫ₐ e.hom = (i.hom ≫ₐ d.hom) ≫ₐ _
  rw [F.map_seq, hg]
  simp

namespace Law

open CategoryTheory.Langlands

variable {ι : Type} [Fintype ι]

section
variable [Abel C] [Measured C]

theorem Fmt.portVal_iso {p q : Fmt C ι} (e : p.Iso q) (S : BiAF C A C) :
    p.portVal S = q.portVal S := by
  refine PortVal.ext ((len _).iso e.src) ((len _).iso e.tgt) fun u => ?_
  exact (len C).respectsSplit.sq _ _ (pair_iso S e (.refl u))

variable [Abel D] [Measured D]

theorem portVal_eq_of_surj {p : Fmt C ι} {q : Fmt D ι} {S : BiAF C A C} {T : BiAF D A D}
    {j : AF B A} (hj : j.PortSurj)
    (he : (p.portVal S).restrict j = (q.portVal T).restrict j) :
    p.portVal S = q.portVal T := by
  have h₁ := congrArg PortVal.src he
  have h₂ := congrArg PortVal.tgt he
  refine PortVal.ext h₁ h₂ fun u => ?_
  obtain ⟨b, ⟨e⟩⟩ := hj u
  refine ((len C).respectsSplit.sq _ _ (Fmt.pair_iso S (.refl p) e)).symm.trans ?_
  exact (congrArg (fun v : PortVal B ι => v.rk b) he).trans
    ((len D).respectsSplit.sq _ _ (Fmt.pair_iso T (.refl q) e))

theorem portVal_scales (p : Fmt C ι) {S : BiAF C A C} {T : BiAF D A D}
    {F : AF C D} {r : ℝ} (h : F.Scales r) (e : BiAI (T.pre F (AF.id _)) (S.post F)) :
    (p.map F).portVal T = r • p.portVal S := by
  refine PortVal.ext (h.len_mul _) (h.len_mul _) fun q => ?_
  refine ((len D).respectsSplit.sq _ _ (Fmt.pair_biAI e p q)).trans ?_
  rw [← Fmt.map_pair, h.rk_mul]
  rfl

end

variable [Abel A] [Tensor A] [Measured A]

theorem admissible_portVal (p : Fmt A ι) :
    (p.portVal (tensorBi _)).Admissible :=
  subset_closure ⟨p, rfl⟩

variable [TensorMeasured A]

theorem PortVal.Admissible.scale [AllLengths A] {v : PortVal A ι} (h : v.Admissible)
    {r : ℝ} (hr : 0 ≤ r) : (r • v).Admissible := by
  refine closure_minimal ?_ (PortVal.isClosed_admissible.preimage
    ((continuous_const (y := r)).smul continuous_id : Continuous fun w : PortVal A ι => r • w)) h
  rintro _ ⟨p,rfl⟩
  change (r • p.portVal (tensorBi A)).Admissible
  obtain ⟨a,rfl⟩ := AllLengths.exists_len (C := A) _ hr
  rw [← portVal_scales p (T := tensorBi A) (tLeft_scales a)
    ⟨fun _ _ => tAssoc .., fun f g => tAssoc_nat (aid a) f g⟩]
  exact admissible_portVal _

variable [PortCriterion]

theorem realizable_iff_portVal [Abel C] [Measured C] (S : ActionA C A) :
    S.IsRealizable ↔ ∀ {n} (p : Fmt C (Fin n)), (p.portVal S.toBiAF).Admissible := by
  constructor
  · intro h n p
    have := PortCriterion.admissible h p
    rw [S.law_mass, S.law_mass] at this
    exact this
  · intro h
    exact (PortCriterion.of_endo S (len C).rk (len C).respectsSplit
      (fun x n p => by rw [Length.rk_aid]; exact h ⟨x,x,p⟩)).realizable

/-- Admissibility pulls back along external extensions. -/
theorem PortVal.Admissible.restrict [Abel B] [Tensor B] [Measured B] {n}
    {v : PortVal B (Fin n)} (h : v.Admissible)
    {j : TFun A B} (hj : j.External) :
    (v.restrict j.toAF).Admissible := by
  refine closure_minimal ?_ (PortVal.isClosed_admissible.preimage
    (PortVal.continuous_restrict j.toAF)) h
  rintro _ ⟨p,rfl⟩
  exact (realizable_iff_portVal ((ActionA.regular B).restrict j)).mp hj p

end Law
end OAI.NumberTheory.Langlands
