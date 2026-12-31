module

public import OAI.NumberTheory.Langlands.AF.Detector
public import OAI.NumberTheory.Langlands.RankAPI
public import OAI.NumberTheory.Langlands.AF.AFPair
public import OAI.NumberTheory.Langlands.Law.Calc
import OAI.NumberTheory.Langlands.LawObservations
import OAI.NumberTheory.Langlands.LawGenerators
import OAI.NumberTheory.Langlands.BiATBasic
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.BiAF.BiPre
public import OAI.NumberTheory.Langlands.GenerationGraph
import Mathlib.Tactic.Choose
import OAI.NumberTheory.Langlands.ActionA.RankRestrict
import OAI.NumberTheory.Langlands.ActionA.ModuleRestrict

public section

/-! Detecting law equality via stable generation. -/

namespace OAI.NumberTheory.Langlands

open Law

variable {K P C D : Ac.{0}} [Tensor K] [Abel K] [Measured K]
  [Abel D] [Measured D] {S : ActionA D K}

namespace ActionA

theorem law_amp (hs : S.IsMeasured) (a : K) (t : Test D K) :
    S.law (t.map (.id D) (tRight a)) = len K a * S.law t := by
  let e : BiAI (S.post (S.right a)) (S.pre (.id D) (tRight a)) :=
    ⟨fun X b => S.assoc X b a, fun f g => S.assoc_nat f g (aid a)⟩
  exact (congrFun (observeBi_iso e).symm t).trans
    (observeBi_post S.toBiAF (hs.right_scales a) t)

private theorem pull_amp (hs : S.IsMeasured) (f : AF C D) (i : AF P K)
    (a : K) (t : Test C K) (q : Fmt P (Fin t.n))
    (h : Fmt.Iso (t.right.map (tRight a)) (q.map i)) :
    len K a * (S.law.pull f t) = S.law.pullBoth f i ⟨_, t.left, q⟩ :=
  (law_amp hs a (t.map f (.id K))).symm.trans ((len D).respectsSplit.sq _ _
    (Fmt.pair_iso S.toBiAF (.refl (t.left.map f)) h))

end ActionA

namespace AF

theorem FormatCofinal.detects {i : AF P K} (hi : i.FormatCofinal) : i.Detects := by
  intro C D E _ _ _ _ S T hs ht f g h
  funext t
  obtain ⟨a, q, ha, ⟨d⟩⟩ := hi _ t.right
  apply mul_left_cancel₀ ha.ne'
  rw [ActionA.pull_amp hs f i a t q d, ActionA.pull_amp ht g i a t q d, h]

theorem Detects.iso {i j : AF P K} (hi : i.Detects) (e : AI i j) :
    j.Detects := by
  intro C D E _ _ _ _ S T hs ht f g h
  exact hi hs ht ((observeBi_iso (S.preAI (.refl f) e)).trans
    (h.trans (observeBi_iso (T.preAI (.refl g) e)).symm))

variable {U : Ac.{0}} [Abel U] [Measured U] {j : AF U K}

private theorem rightScaling (hs : S.IsMeasured) (f : AF C D)
    (hj : j.Scales 1) : (S.flip.pre j f).RightScaling := by
  intro X
  rw [BiAF.pre_right]
  exact ⟨_, hj.one_seq (hs.left_scales (f X))⟩

theorem Detects.of_gen [RankGenerationAPI]
    (h : j.Detects) (hj : j.Scales 1) {i : AF P U} (hi : i.RankGenerates) :
    (i.seq j).Detects := by
  intro C D E _ _ _ _ S T hs ht f g e
  have d := hi.observe_eq (rightScaling hs f hj) (rightScaling ht g hj)
    (funext fun t => congrFun e t.swap)
  exact h hs ht (funext fun t => congrFun d t.swap)

end AF
end OAI.NumberTheory.Langlands

/-!
Detection via stable approximation of graphs.
-/

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open Law

variable {K P : Ac.{0}} [Tensor K] [Abel K] [Measured K]

@[expose]
def FormatCovered (p : AF P K) : Prop :=
  ∀ (n : ℕ) (q : Fmt K (Fin n)),
    ∃ (a : K) (X Y : P) (f : Fin n → Mor (p X) (p Y)),
      0 < len K a ∧
      Nonempty (Fmt.Iso (q.map (tRight a)) ⟨p X, p Y, f⟩) ∧
      ∀ i, p.Approximable (p.graphSb (f i))

theorem FormatCovered.detects [CaptureAPI] [RankGenerationAPI]
    {p : AF P K} (hp : p.FormatCovered) : p.Detects := by
  obtain ⟨U, _, _, i, j, e, hi, hj, hl⟩ := CaptureAPI.factor p
  refine ((FormatCofinal.detects ?_).of_gen hj hi).iso e
  intro n q
  obtain ⟨a, X, Y, f, ha, ⟨d⟩, hf⟩ := hp n q
  choose g hg using fun k => (hl _ _ (hf k)).elim
    (fun q hq => Approximable.lift_of_graph (f := f k) hj e q hq)
  exact ⟨a, ⟨i X, i Y, g⟩, ha, ⟨d.trans (Fmt.Iso.symm ⟨e.app X, e.app Y, hg⟩)⟩⟩

end OAI.NumberTheory.Langlands.AF

/-! Detector property applies to comparing internal vs external laws. -/

namespace OAI.NumberTheory.Langlands.AF.Detects

open Law ActionA

variable {K P C D : Ac.{0}} [Tensor K] [Abel K] [Measured K] [TensorMeasured K] [Calc]
  [Abel D] [Measured D] {S : ActionA D K}
  {i : AF P K}

theorem eq_realizable (hi : i.Detects) (hs : S.IsMeasured)
    {f : AF C D} {L : TLaw C K} (hL : Realizable L)
    (h : S.law.pullBoth f i = L.pullCoeff i) :
    S.law.pull f = L := by
  obtain ⟨E, _, _, _, _, j, g, hj, rfl⟩ := Calc.represent hL
  exact hi hs ((regular_isMeasured E).restrict hj) (f := f) (g := g) h

end OAI.NumberTheory.Langlands.AF.Detects

namespace OAI.NumberTheory.Langlands.AF

open CategoryTheory.Langlands

open scoped Ac
open Law

variable {K P A : Ac.{0}} [Tensor K] [Abel K] [Measured K]

/-- A way of finding a parameter dominating wires after a scalar extension. -/
structure Amp (w : AF A K) (i : AF P K) where
  b : K
  pos : 0 < len K b
  proxy : AF A P
  iso : AI (w.seq (tRight b)) (proxy.seq i)

@[expose] def Amp.Separates {w : AF A K} {i : AF P K} (m : Amp w i) {X : A} (p : Sb (w X)) :
    Prop := i.Approximable (X := m.proxy X)
      ((m.iso.app X).hom.push ((tRight m.b).sub p))

omit [Tensor K] [Abel K] [Measured K] in
private theorem conj {ι : Type} (p : Fmt K ι) {X Y : K}
    (s : IsoA p.src X) (t : IsoA p.tgt Y) :
    ∃ f : ι → Mor X Y, p.Intertwine ⟨X,Y,f⟩ s.hom t.hom := by
  refine ⟨fun i => s.inv ≫ₐ p.arr i ≫ₐ t.hom, fun i => ?_⟩
  simp

private def rightRight (x y : K) : AI ((tRight x).seq (tRight y)) (tRight (x ⊗ₒ y)) :=
  ⟨fun z => tAssoc z x y, fun f => by simpa only [tMap_aid] using! tAssoc_nat f (aid x) (aid y)⟩


theorem FormatCovered.of_wires [TensorMeasured K] {w : AF A K} {i : AF P K}
    (obj : ∀ X Y : K, ∃ (a : K) (x y : A), 0 < len K a ∧
      Nonempty (IsoA (X ⊗ₒ a) (w x)) ∧ Nonempty (IsoA (Y ⊗ₒ a) (w y)))
    (sep : ∀ (n : ℕ) (x : A) (p : Fin n → Sb (w x)),
      ∃ m : Amp w i, ∀ j, m.Separates (p j)) :
    i.FormatCovered := by
  intro n q
  obtain ⟨a,x,y,ha,⟨s⟩,⟨t⟩⟩ := obj q.src q.tgt
  obtain ⟨f,hf⟩ := conj (q.map (tRight a)) s t
  let e : Fmt.Iso (q.map (tRight a)) ⟨w x,w y,f⟩ := ⟨s,t,hf⟩
  obtain ⟨m,hm⟩ := sep n (bip x y) (fun j => w.graphSb (f j))
  obtain ⟨g,hg⟩ := conj ((Fmt.mk _ _ f).map (tRight m.b)) (m.iso.app x) (m.iso.app y)
  refine ⟨a ⊗ₒ m.b,m.proxy x,m.proxy y,g,by rw [len_tObj]; exact mul_pos ha m.pos,
    ⟨(Fmt.Iso.ofAI q (rightRight a m.b)).symm.trans
      ((e.map _).trans ⟨_,_,hg⟩)⟩, fun j => ?_⟩
  apply (i.graph_approx_seq_iff m.proxy (g j)).mp
  rw [← transport_graphSb (f := f j) (tRight_exact _) m.iso (hg j)]
  exact hm j

end OAI.NumberTheory.Langlands.AF
