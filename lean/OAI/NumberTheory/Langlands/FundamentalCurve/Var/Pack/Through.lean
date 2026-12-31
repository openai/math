module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Weave
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Machine.Iso.Machine
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Reindexing a session
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac Analysis.Langlands.Frobenius ModeAlg.BlockNorm
open Matrix
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N}
variable {m n d l : Machine D.P} {E F : N} {A B : Shape} {ι κ τ : Type}
variable {X Y Z G : N} {g : Gallery D} {s : Session g ι} {t : Session g κ}

namespace Pack

/-- Compatible relabelling of two packed sessions. -/
def Through (P : Pack s E X) (V : Pack t F Y)
    (e : ι ≃ κ) (f : IsoA E F) (u : IsoA X Y) : Prop :=
  ∃ (i : s.stage.Iso t.stage) (j : s.scene.Iso t.scene),
    (s.b.reindex e.toEmbedding).Into t.b i.emb ∧
    i.emb.trans t.run = s.run.trans j.emb ∧
    P.load ≫ₐ (j.coh.hom ⊗ₐ f.hom) = u.hom ≫ₐ V.load

namespace Through
variable {P : Pack s E X} {V : Pack t F Y}
variable {e : ι ≃ κ} {f : IsoA E F} {u : IsoA X Y}

lemma sees (k : P.Through V e f u) {b : Book g ι m} (h : s.Sees b) :
    t.Sees (b.reindex e.toEmbedding) := by
  obtain ⟨_, _, h', _⟩ := k
  exact ((h.into.reindex _).trans h').support

lemma read (k : P.Through V e f u) {b : Book g ι m} (h : s.Sees b)
    {T : Rule m E} (ht : D.Formula T) :
    V.read (b.reindex e.toEmbedding) (Rule.push f.hom T) =
      u.hom.push (P.read b T) := by
  have h' := k.sees h
  obtain ⟨i,j,hb,hr,ha⟩ := k
  apply V.monic.push_injective
  have eq : h'.showing = h.showing.trans j.emb := by
    rw [h'.showing_eq ((h.into.reindex _).trans hb)]
    exact congrArg (h.step.trans ·) hr
  rw [V.loading h' (.push ht _), eq, ← Mor.seq_push, ← ha, Mor.seq_push,
    P.loading h ht, Rule.push, ← ht.natural, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  strings

lemma amp (k : P.Through V e f u) (G) :
    (P.amp G).Through (V.amp G) e (f.tensor (.refl G)) (u.tensor (.refl G)) := by
  obtain ⟨i,j,hb,hr,ha⟩ := k
  refine ⟨i,j,hb,hr,?_⟩
  simp only [Pack.amp]
  refine Eq.trans (b := ((P.load ≫ₐ (j.coh.hom ⊗ₐ f.hom)) ▷ₐ G) ≫ₐ (tAssoc ..).hom) ?_ ?_
  · strings
  · rw [ha]; strings

lemma refl (P : Pack s E X) : P.Through P (.refl _) (.refl _) (.refl _) := by
  refine ⟨.refl _, .refl _, fun _ => rfl, rfl, ?_⟩
  rw [Machine.Iso.refl_coh]
  strings

lemma trans (k : P.Through V e f u) {z : Session g τ} {W : Pack z G Z}
    {e' f' u'} (k' : V.Through W e' f' u') :
    P.Through W (e.trans e') (f.trans f') (u.trans u') := by
  obtain ⟨i,j,hb,hr,ha⟩ := k
  obtain ⟨i',j',hb',hr',ha'⟩ := k'
  refine ⟨i.trans i', j.trans j', (hb.reindex _).trans hb', ?_, ?_⟩
  · exact (congrArg (i.emb.trans ·) hr').trans (congrArg (·.trans j'.emb) hr)
  · rw [Machine.Iso.trans_coh]
    refine Eq.trans (b := (P.load ≫ₐ (j.coh.hom ⊗ₐ f.hom)) ≫ₐ (j'.coh.hom ⊗ₐ f'.hom)) ?_ ?_
    · strings
    · rw [ha, Mor.seq_assoc, ha']; strings

lemma symm (k : P.Through V e f u) :
    V.Through P e.symm f.symm u.symm := by
  obtain ⟨i,j,hb,hr,ha⟩ := k
  refine ⟨i.symm,j.symm,?_,?_,?_⟩
  · intro a
    change s.b.site (i.a.symm a) = Prod.map e.symm id (t.b.site a)
    obtain ⟨a,rfl⟩ := i.a.surjective a
    rw [i.a.symm_apply_apply]
    rw [show t.b.site (i.a a) = _ from hb a]
    exact Prod.ext (e.symm_apply_apply _).symm rfl
  · calc
      _ = (i.symm.emb.trans s.run).trans (j.trans j.symm).emb := by rw [j.trans_symm]; rfl
      _ = (((i.symm.trans i).emb.trans t.run).trans j.symm.emb) :=
        congrArg (fun a => (i.symm.emb.trans a).trans j.symm.emb) hr.symm
      _ = _ := by rw [i.symm_trans]; rfl
  · calc
      _ = u.inv ≫ₐ (u.hom ≫ₐ V.load) ≫ₐ (j.symm.coh.hom ⊗ₐ f.symm.hom) := by rw [Mor.seq_assoc, IsoA.inv_hom_seq]
      _ = u.inv ≫ₐ P.load ≫ₐ ((j.coh.trans j.symm.coh).hom ⊗ₐ aid E) := by
        rw [← ha]
        rw [show aid E = f.hom ≫ₐ f.symm.hom from f.hom_inv.symm]; strings
      _ = _ := by rw [← Machine.Iso.trans_coh, j.trans_symm, Machine.Iso.refl_coh]; strings

variable {ρ : Type} {s' : Session g τ} {t' : Session g ρ}
variable {E' F' X' Y' : N}

lemma pair (k : P.Through V e f u)
    {P' : Pack s' E' X'} {V' : Pack t' F' Y'}
    {e' f' u'} (k' : P'.Through V' e' f' u') :
    (P.pair P').Through (V.pair V') (e.sumCongr e') (f.tensor f') (u.tensor u') := by
  obtain ⟨i,j,hb,hr,ha⟩ := k
  obtain ⟨i',j',hb',hr',ha'⟩ := k'
  refine ⟨i.pair i', j.pair j', ?_, ?_, ?_⟩
  · rintro (a|a)
    · exact congrArg (Prod.map Sum.inl id) (hb a)
    · exact congrArg (Prod.map Sum.inr id) (hb' a)
  · refine Eq.trans (b := (i.emb.trans t.run).pair (i'.emb.trans t'.run)) ?_ ?_
    · apply Machine.Emb.ext <;> rintro (a|a) <;> rfl
    · rw [hr, hr']
      apply Machine.Emb.ext <;> rintro (a|a) <;> rfl
  · rw [Machine.Iso.pair_coh]
    simp only [Pack.pair]
    refine Eq.trans (b :=
      ((P.load ≫ₐ (j.coh.hom ⊗ₐ f.hom)) ⊗ₐ (P'.load ≫ₐ (j'.coh.hom ⊗ₐ f'.hom))) ≫ₐ
        (weave (t.scene.onPair t'.scene) F F').hom) ?_ ?_
    · unfold weave Machine.onPair tInterchange
      strings
    · rw [ha, ha']; strings

end Through
end Pack
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
