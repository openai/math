module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rail
public import OAI.NumberTheory.Langlands.AF.Scales
public import OAI.NumberTheory.Langlands.DensityExtension
import OAI.NumberTheory.Langlands.DensityLength
import OAI.NumberTheory.Langlands.Length.LengthPrecomp
import OAI.NumberTheory.Langlands.AF.AFGraph
import OAI.NumberTheory.Langlands.AF.RebaseGraph
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.MapWire

/-!
# Extending to an exact functor into the step
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Bridge

open scoped Ac

variable [Serre.Available.{0}]
variable {I : Type} {U : UFrame I} (l : Bridge U)

structure Mount where
  E : AF l.H.C l.R.P.cat
  scales : E.Scales 1
  iso : AI (l.F.seq E) l.G
  push {X} (p : Sb (l.F X)) : (iso.app X).hom.push (E.sub p) = l.m.sb p

lemma dense : l.F.SubquotDense := by
  intro Y
  obtain ⟨Z, f, hf⟩ := (l.A.backlit l.v).cover Y
  obtain ⟨X, rfl⟩ := l.onto Z
  exact ⟨X, _, aid _, f, (Mor.IsIso.aid _).monic, hf⟩

lemma mount [HasDenseExtensions.{0}] : Nonempty l.Mount := by
  obtain ⟨E, he, i, h⟩ := l.dense.exists_extension l.m.hom
  change ∀ {X} (p : Sb (l.F X)), (i.app X).hom.push (E.sub p) = l.m.sb p at h
  have hl : (len _).precomp he = len _ := by
    apply l.dense.length_ext
    intro X p
    rw [Length.precomp_sb, ← Length.sb_push_monic _ (i.app X).hom_isIso.monic, h]
    have k := l.m.asSpec.size p
    change (len _).sb (l.m.sb p) / 1 = (len _).sb p / (l.A.port l.v).W at k
    rwa [l.A.w, div_one, div_one] at k
  exact ⟨E, AF.scales_one_iff.mpr ⟨he, fun X => congrArg (· X) hl⟩, i, h⟩

variable {l}

open bip in
lemma Mount.map (M : l.Mount) {X Y} (f : Mor (l.F X) (l.F Y)) :
    (M.iso.app X).inv ≫ₐ M.E.map f ≫ₐ (M.iso.app Y).hom = l.m.map f := by
  apply l.G.graphSb_inj.mp
  symm
  rw [← l.m.graph, ← M.push, AF.graphSb_eq_ker, AF.graphSb_eq_ker]
  have hn {A B} (g : Mor A B) : M.E.map (l.F.map g) ≫ₐ (M.iso.app B).hom =
      (M.iso.app A).hom ≫ₐ l.G.map g := M.iso.natural g
  apply M.scales.exact.rebase_ker (e := show IsoA (M.E (l.F (bip X Y))) _ from _)
    (e' := show IsoA (M.E (l.F Y)) _ from M.iso.app Y)
  rw [AF.map_sub, Mor.sub_seq, Mor.seq_sub, hn snd, AF.map_seq, ← Mor.seq_assoc
    (M.iso.app _).hom, ← hn fst, Mor.seq_assoc, Mor.seq_assoc]
  rw [raₐ% IsoA.hom_inv]

omit [Serre.Available.{0}] in
private lemma controls_graph {A N C : Ac.{0}} [Tensor N] [Abel C] [Measured C]
    {F : AF N C} {T : TensorPP F.pp.toRawPP} {S : Store}
    (D : T.Controller S) (L : AF A N)
    (r : S.Region) {X Y} (f : Mor (F (L X)) (F (L Y))) :
    D.Supports r ((L.seq F).graphSb f) ↔ D.stored.Supports r f := by
  change (∀ ⦃m n⦄, S.Agree r m n →
    (D.run m).wireSb ((L.seq F).graphSb f) =
      (D.run n).wireSb ((L.seq F).graphSb f)) ↔ _
  simp only [RawPP.Hom.wireSb_graph_seq]
  constructor <;> intro h m n hm
  · exact ((L.seq F).graphSb_inj (X := X) (Y := Y)).mp (h hm)
  · exact ((L.seq F).graphSb_inj (X := X) (Y := Y)).mpr (h hm)

lemma Guards.map {r q} (h : l.Guards r q)
    {X Y} {f : Mor (l.F X) (l.F Y)}
    (hf : (l.A.ctrl l.v).stored.Supports (X := l.a X) (Y := l.a Y) r f) :
    l.R.d.Supports (X := l.b X) (Y := l.b Y) q (l.m.map f) := by
  apply (controls_graph l.R.ctrl l.b.toAF q (l.m.map f)).mp
  rw [← l.m.graph]
  apply h
  exact (controls_graph (l.A.ctrl l.v) l.a.toAF r f).mpr hf

end OAI.NumberTheory.Langlands.LatticeModifications.Vendor.Bridge
