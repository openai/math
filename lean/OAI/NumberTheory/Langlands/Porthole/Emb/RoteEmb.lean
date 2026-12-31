module

public import OAI.NumberTheory.Langlands.Active.Rote
public import OAI.NumberTheory.Langlands.Porthole.Core
import OAI.NumberTheory.Langlands.AF.AFGraph

/-! # Chart invariance of a trial -/

public section

namespace OAI.NumberTheory.Langlands.Porthole.Emb
open scoped Ac

variable {A C D : Ac.{0}} [Tensor A] [Abel C] [Measured C] [Abel D] [Measured D]
    {F : AF A C} {G : AF A D}
    {p : Porthole F} {q : Porthole G} (s : p.Emb q)
    {x y : A}

lemma lift_graph (f : Mor (G x) (G y)) {P : Sb (F (bip x y))}
    (h : s.sb P = G.graphSb f) :
    ∃ g : Mor (F x) (F y), s.map g = f := by
  change s.hom.wireSb P = _ at h
  have t : Function.Injective (s.hom.wireSb (X := bip x y)) := s.injective
  have : ∃ g, F.graphSb g = P := by
    apply F.of_complement
    · apply t
      rw [s.hom.wireSb_inf,h,s.hom.wireSb_prod]
      simp only [s.hom.wireSb_bot,s.hom.wireSb_top,G.graphSb_inf]
    · apply t
      rw [s.hom.wireSb_sup,h,s.hom.wireSb_prod]
      simp only [s.hom.wireSb_bot,s.hom.wireSb_top,G.graphSb_sup]
  obtain ⟨g,rfl⟩ := this
  exact ⟨g,G.graphSb_le_graphSb.mp (((s.graph g).symm.trans h).le)⟩

variable (e : p.W = q.W)
include e

lemma rank_map (g : Mor (F x) (F y)) :
    (len D).rk (s.map g) = (len C).rk g := by
  have k : s.sb (⊤ : Sb (F x)) = ⊤ := s.app_top
  rw [Length.rk, Length.rk, ← Mor.push_top, ← k, ← s.push, Mor.push_top]
  apply (div_left_inj' q.pos.ne').mp
  conv_rhs => rw [← e]
  exact s.asSpec.size _

variable {B : Ac.{0}} [Tensor B] [Abel B] [Measured B] {r : TFun B A}

lemma rehearses (w : p.active.Rote r) {n} (g : Fin n → Mor (F x) (F x)) :
    Law.AdmissiblePort B (len D (G x)) (len D (G x))
      (fun t => (len D).rk (q.active.trial r (fun i => s.map (g i)) t)) := by
  rw [q.len_val, ← e, ← s.asSpec.rank_eq,← p.len_val]
  convert w n g using 1
  funext t
  rw [← s.rank_map e]
  refine congrArg _ ?_
  unfold Active.trial
  have u {a b} (f : Fin n → Mor (F a) (F b)) : s.map (∑ i, f i) = ∑ i, s.map (f i) := by
    let v : Mor (F a) (F b) →+ Mor (G a) (G b) :=
      AddMonoidHom.mk' s.map s.hom.mapWire_add
    exact map_sum v f _
  simp only [u,s.map_seq,s.map_wr,s.map_map]

end OAI.NumberTheory.Langlands.Porthole.Emb
