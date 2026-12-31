module

public import OAI.NumberTheory.Langlands.AF.Rank
public import OAI.NumberTheory.Langlands.RankPP.DenseCore
public import OAI.NumberTheory.Langlands.OfCategoryRank
public import OAI.NumberTheory.Langlands.AF.AFPair
public import OAI.NumberTheory.Langlands.AcBasic
public import OAI.NumberTheory.Langlands.AF.Approx
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.PreRange
import OAI.NumberTheory.Langlands.ATBasic
import OAI.NumberTheory.Langlands.AF.ScalesBasic
import Mathlib.Topology.MetricSpace.Isometry

public section

/-! Generation in terms of PP systems. -/

namespace OAI.NumberTheory.Langlands.AF

universe u
variable {C D : Ac.{u}} [Abel D]

theorem preRange_eq_ppair (F : AF C D) {X Y Z : C} (f : Mor X Z) (g : Mor Y Z) :
    F.preRange f g = F.pp.ppair f g := by
  unfold preRange
  rw [← Mor.push_top]
  rfl

theorem generates_iff_free (F : AF C D) :
    F.Generates ↔ F.SubquotDense ∧ F.pp.Free := by
  constructor
  · intro h
    refine ⟨h.subquot, fun {X} p => ?_⟩
    obtain ⟨Y, Z, f, g, d⟩ := h.present (X := X) p
    exact ⟨Z, Y, f, g, (F.preRange_eq_ppair f g).symm.trans d⟩
  · rintro ⟨h, h'⟩
    refine ⟨h, fun {X} p => ?_⟩
    obtain ⟨Z, Y, f, g, d⟩ := @h' X p
    exact ⟨Y, Z, f, g, (F.preRange_eq_ppair f g).trans d⟩

variable [Measured D]

theorem rankPP_dist (F : AF C D) {X} (p q : F.rankPP.pred X) :
    dist p q = (len D).sbDist (X := F X) p q := by
  rw [F.rankPP.dist_eq]
  rfl

theorem approximable_iff_closure (F : AF C D) {X} (p : F.rankPP.pred X) :
    F.Approximable (X := X) p ↔ p ∈ closure {q | F.rankPP.Presented q} := by
  rw [RankPP.mem_core_closure_iff]
  constructor
  · intro h ε he
    obtain ⟨Y, Z, f, g, d⟩ := h ε he
    rw [preRange_eq_ppair] at d
    exact ⟨Z, Y, f, g, (F.rankPP_dist _ _).trans_lt d⟩
  · intro h ε he
    obtain ⟨Z, Y, f, g, d⟩ := h ε he
    rw [F.rankPP_dist] at d
    exact ⟨Y, Z, f, g, by rw [preRange_eq_ppair]; exact d⟩

theorem rankGenerates_iff_core (F : AF C D) :
    F.RankGenerates ↔ F.SubquotDense ∧ F.rankPP.DenseCore :=
  ⟨fun h => ⟨h.subquot, fun _ p => (F.approximable_iff_closure p).mp (h.approx p)⟩,
    fun h => ⟨h.1, fun p => (F.approximable_iff_closure p).mpr (h.2 p)⟩⟩

end OAI.NumberTheory.Langlands.AF

/-! PP closure and reparameterization. -/

namespace OAI.NumberTheory.Langlands.AF

universe u
variable {C D A : Ac.{u}} [Abel D] [Measured D] (P : AF C D)

noncomputable def approxClosed : P.pp.Closed := P.rankPP.coreClosed.rankClosure

theorem mem_approxClosed {X} (p : Sb (P X)) :
    P.approxClosed.mem (X := X) p ↔ P.Approximable p :=
  (P.rankPP.coreClosed.mem_rankClosure _).trans (P.approximable_iff_closure p).symm

namespace Approximable

variable {P} {X Y : C}

theorem push {p : Sb (P X)} (h : P.Approximable p) (f : Mor X Y) :
    P.Approximable ((P.map f).push p) :=
  (P.mem_approxClosed _).mp (P.approxClosed.map f ((P.mem_approxClosed _).mpr h))

theorem pull {p : Sb (P Y)} (h : P.Approximable p) (f : Mor X Y) :
    P.Approximable ((P.map f).pull p) :=
  (P.mem_approxClosed _).mp (P.approxClosed.pre f ((P.mem_approxClosed _).mpr h))

end Approximable

theorem graph_approx_seq_iff (i : AF A C) {X Y : A} (f : Mor (P (i X)) (P (i Y))) :
    P.Approximable (X := i (bip X Y)) ((i.seq P).graphSb f) ↔
    P.Approximable (P.graphSb f) := by
  have d : (i.seq P).graphSb f = (P.map (i.bipIso X Y).hom).pull (P.graphSb f) := by
    ext x
    rw [mem_graphSb, Mor.mem_pull, mem_graphSb,
        ← Mor.seq_apply (P.map (i.bipIso X Y).hom), ← Mor.seq_apply (P.map (i.bipIso X Y).hom),
        ← map_seq, ← map_seq, bipIso_hom_fst, bipIso_hom_snd]
    rfl
  rw [d]
  refine ⟨fun h => ?_, fun h => h.pull _⟩
  have e := h.pull (i.bipIso X Y).inv
  rwa [← Mor.seq_pull, ← map_seq, IsoA.inv_hom, map_aid, Mor.aid_pull] at e

end OAI.NumberTheory.Langlands.AF

/-! Factoring a graph through a span. -/

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open bip

variable {C D : Ac} [Abel D] (F : AF C D) {X Y : C} {Z : D}

theorem range_eq_graphSb_iff {p : Mor Z (F (bip X Y))} (hp : p.Monic)
    (f : Mor (F X) (F Y)) :
    p.range = F.graphSb f ↔
      (p ≫ₐ F.map fst).IsIso ∧
      (p ≫ₐ F.map fst) ≫ₐ f = p ≫ₐ F.map snd := by
  constructor
  · intro h
    have eq z : f (F.map fst (p z)) = F.map snd (p z) :=
      show p z ∈ F.graphSb f by rw [← h]; exact ⟨z, rfl⟩
    have mono : (p ≫ₐ F.map fst).Monic := by
      intro z z' e
      simp only [Mor.seq_apply] at e
      exact hp (F.pair_ext e (by rw [← eq, ← eq, e]))
    have epi : (p ≫ₐ F.map fst).Epic := by
      intro x
      have hx := (F.pair_mem_graphSb (x := x) (f := f)).mpr rfl
      rw [← h] at hx
      obtain ⟨z, hz⟩ := hx
      exact ⟨z, by rw [Mor.seq_apply, hz, F.fst_pair]⟩
    exact ⟨mono.isIso epi, Mor.ext (fun z => by simpa only [Mor.seq_apply] using eq z)⟩
  · rintro ⟨hi, e⟩
    have eq z : f (F.map fst (p z)) = F.map snd (p z) :=
      by simpa only [Mor.seq_apply] using congrArg (fun g => Mor.act g z) e
    ext v
    constructor
    · rintro ⟨z, rfl⟩; exact eq z
    · intro h
      obtain ⟨z, hz⟩ := hi.epic (F.map fst v)
      rw [Mor.seq_apply] at hz
      exact ⟨z, F.pair_ext hz (by rw [← eq, hz]; exact h)⟩

end OAI.NumberTheory.Langlands.AF

/-! Transport graph subobjects along a natural isomorphism and exact postcomposition. -/

namespace OAI.NumberTheory.Langlands.AF

open scoped Ac
open bip

variable {C D E : Ac} [Abel D] [Abel E] {X Y : C}

theorem transport_graphSb {H : AF D E} (hH : H.Exact) {P : AF C D} {Q : AF C E}
    (e : AI (P.seq H) Q) {f : Mor (P X) (P Y)} {g : Mor (Q X) (Q Y)}
    (h : H.map f ≫ₐ (e.app Y).hom = (e.app X).hom ≫ₐ g) :
    (e.app _).hom.push (H.sub (P.graphSb f)) = Q.graphSb g := by
  let p := (P.graphSb f).incl
  let q := H.map p ≫ₐ (e.app _).hom
  have mono : p.Monic := Sb.incl_monic _
  rw [sub, ← Mor.range_seq]
  obtain ⟨h₁, h₂⟩ := (P.range_eq_graphSb_iff mono f).mp (Sb.range_incl _)
  have mono' : q.Monic := (hH.map_monic mono).seq (e.app _).hom_monic
  refine (Q.range_eq_graphSb_iff mono' g).mpr ?_
  have nat {Z} (a : Mor (bip X Y) Z) :
      q ≫ₐ Q.map a = H.map (p ≫ₐ P.map a) ≫ₐ (e.app Z).hom := by
    rw [Mor.seq_assoc, ← e.natural, H.map_seq, Mor.seq_assoc]
    rfl
  constructor
  · rw [nat]
    exact (H.map_isIso h₁).seq (e.app X).hom_isIso
  · rw [nat, nat, Mor.seq_assoc, ← h, ← Mor.seq_assoc, ← H.map_seq, h₂]

end OAI.NumberTheory.Langlands.AF

/-! Transporting approximation by PP pairs. -/

namespace OAI.NumberTheory.Langlands.AF.Approximable

variable {C D E A : Ac} [Abel D] [Measured D] [Abel E] [Measured E]
  {i : AF C D} {X : C}

theorem of_comp {a : AF C A} {j : AF A D} {p : Sb ((a.seq j) X)}
    (hp : (a.seq j).Approximable p) : j.Approximable (X := a X) p := by
  refine hp.induction (motive := fun q => j.Approximable (X := a X) q)
    ?_ (j.isClosed_approximable _)
  intro _ _ f g
  exact j.approximable_preRange (a.map f) (a.map g)

theorem iso {p : Sb (i X)} (hp : i.Approximable p) {i' : AF C D} (e : AI i i') :
    i'.Approximable ((e.app X).hom.push p) := by
  refine hp.induction (motive := fun q => i'.Approximable ((e.app X).hom.push q))
    ?_ ((i'.isClosed_approximable _).preimage (e.app X).hom.continuous_push)
  intro _ _ f g
  have h : (e.app X).hom.push (i.preRange f g) = i'.preRange f g := by
    refine le_antisymm (Mor.sends_iff_push.mp (e.hom.sends_preRange f g)) ?_
    rw [(e.app X).push_eq_pull]
    exact e.inv.sends_preRange f g
  rw [h]
  exact i'.approximable_preRange f g

theorem lift [LengthComplete D] {F : AF D E} {p : Sb ((i.seq F) X)}
    (hp : (i.seq F).Approximable p) (hf : F.Scales 1) :
    ∃ q : Sb (i X), F.sub q = p := by
  have hi : Isometry (F.sub (X := i X)) := Isometry.of_dist_eq fun _ _ => by
    rw [Sb.dist_eq, Sb.dist_eq, hf.sbDist_eq]
  refine hp.induction (motive := fun p => p ∈ Set.range (F.sub (X := i X)))
    ?_ hi.isClosedEmbedding.isClosed_range
  intro _ _ f g
  exact ⟨_, hf.exact.sub_preRange i f g⟩

end OAI.NumberTheory.Langlands.AF.Approximable

/-!
A graph approximable by PP pairs lifts through any factorization via
a complete model.
-/

namespace OAI.NumberTheory.Langlands.AF.Approximable

open scoped Ac
open bip

variable {C D E : Ac} [Abel E] [Measured E] [Abel D] [Measured D]
  {i : AF C D} {F : AF D E} {p : AF C E} {X Y : C}

theorem lift_of_graph {f : Mor (p X) (p Y)}
    (hF : F.Scales 1) (e : AI (i.seq F) p)
    (q : Sb (i (bip X Y))) (hq : (e.app _).hom.push (F.sub q) = p.graphSb f) :
    ∃ g : Mor (i X) (i Y),
      F.map g ≫ₐ (e.app Y).hom = (e.app X).hom ≫ₐ f := by
  let u := F.map q.incl ≫ₐ (e.app _).hom
  let v := q.incl ≫ₐ i.map fst
  let w := q.incl ≫ₐ i.map snd
  have eq : u.range = p.graphSb f := by
    rw [Mor.range_seq]
    exact hq
  have nat {Z} (a : Mor (bip X Y) Z) :
      u ≫ₐ p.map a = F.map (q.incl ≫ₐ i.map a) ≫ₐ (e.app Z).hom := by
    rw [Mor.seq_assoc, ← e.natural, F.map_seq, Mor.seq_assoc]
    rfl
  have mono : u.Monic :=
    (hF.exact.map_monic q.incl_monic).seq (e.app _).hom_monic
  obtain ⟨h₁, h₂⟩ := (p.range_eq_graphSb_iff mono f).mp eq
  rw [nat] at h₁
  rw [nat, nat, Mor.seq_assoc] at h₂
  have iso : (F.map v).IsIso := h₁.of_seq_left (e.app X).hom_isIso
  have hv : v.IsIso := hF.faithful_one.of_map_isIso iso
  refine ⟨hv.iso.inv ≫ₐ w, iso.cancel_left.mp ?_⟩
  rw [← Mor.seq_assoc _ (F.map _), ← F.map_seq,
    show v ≫ₐ hv.iso.inv ≫ₐ w = w from hv.iso.hom_inv_seq w]
  exact h₂.symm


theorem lift_mor [LengthComplete D] {f : Mor (p X) (p Y)} (h : p.Approximable (p.graphSb f))
    (hF : F.Scales 1) (e : AI (i.seq F) p) :
    ∃ g : Mor (i X) (i Y),
      F.map g ≫ₐ (e.app Y).hom = (e.app X).hom ≫ₐ f := by
  obtain ⟨q, hq⟩ := (h.iso e.symm).lift hF
  apply lift_of_graph hF e q
  rw [hq, AI.symm_app, ← Mor.seq_push, IsoA.symm_hom, IsoA.inv_hom, Mor.aid_push]

end OAI.NumberTheory.Langlands.AF.Approximable

namespace OAI.NumberTheory.Langlands

/-- Variant of rank-generation factorization not requiring completeness. -/
class CaptureAPI : Prop where
  factor {A E : Ac.{0}} [Abel E] [Measured E] (p : AF A E) :
    ∃ (D : Ac.{0}) (_ : Abel D) (_ : Measured D)
      (i : AF A D) (F : AF D E) (e : AI (i.seq F) p),
      i.RankGenerates ∧ F.Scales 1 ∧ ∀ (X) (q : Sb (p X)), p.Approximable q →
        ∃ r, (e.app X).hom.push (F.sub r) = q

end OAI.NumberTheory.Langlands
