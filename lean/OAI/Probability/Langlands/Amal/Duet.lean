module

public import OAI.Probability.Langlands.Amal.Ports
import OAI.NumberTheory.Langlands.Ctx.PositionLaws
import OAI.NumberTheory.Langlands.Port.Laws
import OAI.CategoryTheory.Langlands.SwapRight
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.AcReassociation

/-!
# A pair of ports
-/

noncomputable section

namespace OAI.Probability.Langlands.Amal

open CategoryTheory.Langlands NumberTheory.Langlands

open scoped Ac

variable {A : Ac.{0}} [Tensor A] {X Y Z X' Y' Z' : A} {α : Type}
open Ctx

def weaveIso (w x y z : Ctx α) : Iso ((w.pair x).pair (y.pair z))
    ((w.pair y).pair (x.pair z)) :=
  (Iso.assoc ..).symm.trans
    ((((Iso.braid w x).pair (.refl y)).trans
      ((Iso.assoc ..).trans (Iso.braid ..))).pair (.refl z) |>.trans (Iso.assoc ..))

def cross (X Y Z W : A) :
    IsoA ((X ⊗ₒ Y) ⊗ₒ (Z ⊗ₒ W)) ((X ⊗ₒ Z) ⊗ₒ (Y ⊗ₒ W)) :=
  (tAssoc ..).symm.trans (((tSwapRight X Y Z).tensor (.refl W)).trans (tAssoc ..))

theorem cross_nat {X Y Z W X' Y' Z' W' : A}
    (a : Mor X X') (b : Mor Y Y') (c : Mor Z Z') (d : Mor W W') :
    (a ⊗ₐ b) ⊗ₐ (c ⊗ₐ d) ≫ₐ (cross ..).hom =
      (cross ..).hom ≫ₐ (a ⊗ₐ c) ⊗ₐ (b ⊗ₐ d) := by
  apply (tAssoc ..).hom_isIso.cancel_left.mp
  simp only [cross, IsoA.trans_hom, IsoA.tensor_hom, IsoA.refl_hom, IsoA.symm_hom,
    Mor.seq_assoc]
  rw [← raₐ% tAssoc_nat, ← tAssoc_nat]
  simp
  rw [← Mor.seq_assoc, tMap_seq_tMap, ← Mor.seq_assoc _ _ (tAssoc ..).hom,
    tMap_seq_tMap, tSwapRight_nat, Mor.aid_seq, Mor.seq_aid]


theorem weave_coh (L : α → A) (w x y z : Ctx α) :
    (weaveIso w x y z).coh L = cross .. := by
  simp only [weaveIso,Iso.coh_trans,Iso.coh_pair,Iso.coh_refl,Iso.coh_symm,
    Iso.coh_assoc,Iso.coh_braid]
  exact IsoA.ext rfl

public def duet (p : Port X Y) (q : Port X' Y') : Port (X ⊗ₒ X') (Y ⊗ₒ Y') :=
  Quotient.liftOn₂ p q
    (fun a b => .mk _ ((cross ..).trans (a.iso.tensor b.iso)))
    (by
      rintro a b a' b' ⟨e, he⟩ ⟨f, hf⟩
      refine Port.mk_eq_mk.mpr ⟨e.tensor f, ?_⟩
      simp only [IsoA.tensor_hom,IsoA.trans_hom]
      rw [← tMap_aid,raₐ% cross_nat,tMap_seq_tMap,he,hf])

theorem duet_mk (P Q) (f : IsoA (X ⊗ₒ P) Y) (g : IsoA (X' ⊗ₒ Q) Y') :
    duet (.mk _ f) (.mk _ g) = .mk _ ((cross ..).trans (f.tensor g)) := rfl

public theorem duet_send (p : Port X Y) (q : Port X' Y') (a b) :
    send (duet p q) (a ⊗ₐ b) = send p a ⊗ₐ send q b := by
  cases p; cases q
  rw [duet_mk,send_eq]
  simp only [IsoA.tensor_hom,IsoA.trans_hom,Mor.seq_assoc]
  rw [← tMap_aid,raₐ% cross_nat,tMap_seq_tMap,tMap_seq_tMap,eq_send,eq_send]

theorem duet_post (p : Port X Y) (q : Port X' Y') (f : IsoA Y Z) (g : IsoA Y' Z') :
    duet (p.trans (.ofIso f)) (q.trans (.ofIso g)) =
      (duet p q).trans (.ofIso (f.tensor g)) := by
  cases p; cases q
  rw [Port.trans_mk_ofIso,Port.trans_mk_ofIso,duet_mk,duet_mk,Port.trans_mk_ofIso,
    IsoA.tensor_trans,IsoA.trans_assoc]

variable (L : α → A) {s t s' t' : Ctx α}

theorem duet_emb (e : s.Emb t) (f : s'.Emb t') :
    duet (e.port L) (f.port L) = (e.pair f).port L := by
  let a := e.split; let b := f.split
  rw [Emb.port_split L a,Emb.port_split L b,duet_mk,Emb.port_split L
    ⟨a.rest.pair b.rest,(weaveIso ..).trans (a.iso.pair b.iso),?_⟩]
  · dsimp only
    rw [Iso.coh_trans,Iso.coh_pair,weave_coh]
  · rintro (i|i)
    · exact congrArg Sum.inl (a.spec i)
    · exact congrArg Sum.inr (b.spec i)

theorem duet_seq (e : s.Emb t) (f : s'.Emb t')
    {u u'} (g : t.Emb u) (k : t'.Emb u') (i : IsoA (u.eval L) Y) (j : IsoA (u'.eval L) Y') :
    duet ((e.port L).trans ((g.port L).trans (.ofIso i)))
        ((f.port L).trans ((k.port L).trans (.ofIso j))) =
      ((e.pair f).port L).trans (duet ((g.port L).trans (.ofIso i)) ((k.port L).trans (.ofIso j))) := by
  rw [← Port.trans_assoc,← Port.trans_assoc (f.port _),duet_post,duet_post,
    ← Emb.port_trans,← Emb.port_trans,duet_emb,duet_emb,← Port.trans_assoc,
    ← Emb.port_trans]
  congr 2
  exact Emb.ext (by rintro (_|_) <;> rfl)

theorem factorTail {v : Ctx A} (p : Port (v.eval id) Y) :
    ∃ (u : Ctx A) (e : v.Emb u) (i : IsoA (u.eval id) Y),
      p = (e.port id).trans (.ofIso i) := by
  cases p; rename_i P i
  exact ⟨_,.inl v (.leaf P),i,by rw [Emb.port_inl]; exact (Port.inl_ofIso i).symm⟩

/-- Compatibility precomposing with a pair of embeddings. -/
theorem duet_pre_id {u v u' v' : Ctx A}
    (e : u.Emb v) (f : u'.Emb v') (p : Port (v.eval id) Y) (q : Port (v'.eval id) Y') :
    duet ((e.port id).trans p) ((f.port id).trans q) =
      ((e.pair f).port id).trans (duet p q) := by
  obtain ⟨w,g,i,rfl⟩ := factorTail p
  obtain ⟨w',k,j,rfl⟩ := factorTail q
  exact duet_seq id e f g k i j

public theorem duet_pre (e : s.Emb t) (f : s'.Emb t') (p : Port (t.eval L) Y)
    (q : Port (t'.eval L) Y') :
    duet ((e.port L).trans p) ((f.port L).trans q) =
      ((e.pair f).port L).trans (duet p q) := by
  have h : ((e.pair f).relabel L).port id =
      ((e.relabel L).pair (f.relabel L)).port id := by
    apply eq_of_heq
    refine Emb.port_heq _ _ _ ?_ ?_ (fun _ => rfl)
    all_goals rintro (_|_) <;> rfl
  have k {u v} (a : Emb u v) : (a.relabel L).port id = a.port L :=
    Emb.port_relabel ..
  rw [← k,← k f,← k (e.pair f),h]
  exact duet_pre_id (e.relabel L) (f.relabel L) p q

end OAI.Probability.Langlands.Amal
