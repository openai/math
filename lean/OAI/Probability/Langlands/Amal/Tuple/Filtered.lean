module

public import OAI.Probability.Langlands.Amal.Pins
import OAI.NumberTheory.Langlands.AcBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AFExact
import OAI.NumberTheory.Langlands.SbFactor
import OAI.NumberTheory.Langlands.AbelSbBasic
import OAI.NumberTheory.Langlands.ConcreteBasic

/-!
# Filtration by tuples
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open scoped NumberTheory.Langlands.Ac

namespace Tuple

open NumberTheory.Langlands

variable {Λ : Type} {A B : Ac.{0}} {x y z : Tuple Λ A} {f : Mor x.obj y.obj}

theorem Inter.seq {g} (h : x.Inter y f) (k : y.Inter z g) :
    x.Inter z (f ≫ₐ g) := fun l => by
  rw [← Mor.seq_assoc,h,Mor.seq_assoc,k,Mor.seq_assoc]

theorem Inter.inv {e : IsoA x.obj y.obj} (h : x.Inter y e.hom) :
    y.Inter x e.inv := fun l => IsoA.inv_natural (h l)

theorem Inter.map (h : x.Inter y f) (F : AF A B) :
    (x.map F).Inter (y.map F) (F.map f) := fun l => by
  change F.map (x.op l) ≫ₐ F.map f = F.map f ≫ₐ F.map (y.op l)
  rw [← F.map_seq,← F.map_seq,h]

@[refl] theorem Same.refl (x : Tuple Λ A) : x.Same x := ⟨.refl _,fun _ => by simp⟩

@[symm] theorem Same.symm (h : x.Same y) : y.Same x :=
  let ⟨i,hi⟩ := h; ⟨i.symm,hi.inv⟩

theorem Same.trans (h : x.Same y) (k : y.Same z) : x.Same z :=
  let ⟨i,hi⟩ := h; let ⟨j,hj⟩ := k; ⟨i.trans j,hi.seq hj⟩

theorem Same.map (h : x.Same y) (F : AF A B) : (x.map F).Same (y.map F) :=
  let ⟨i,hi⟩ := h; ⟨F.iso i,hi.map F⟩

theorem Same.right [Tensor A] (h : x.Same y) (P : A) : (x.right P).Same (y.right P) :=
  h.map (tRight P)

theorem right_right [Tensor A] (x : Tuple Λ A) (P Q : A) :
    ((x.right P).right Q).Same (x.right (P ⊗ₒ Q)) :=
  ⟨tAssoc ..,fun l => by simpa using! tAssoc_nat (x.op l) (aid P) (aid Q)⟩

theorem right_unit [Tensor A] (x : Tuple Λ A) :
    (x.right (tUnit A)).Same x :=
  ⟨_,fun l => tRUnit_nat (x.op l)⟩

theorem Same.bip {x' y'} (h : x.Same y) (k : x'.Same y') :
    (x.bip x').Same (y.bip y') := by
  obtain ⟨i,hi⟩ := h
  obtain ⟨j,hj⟩ := k
  refine ⟨bip.iso i j,fun l => ?_⟩
  simp only [Tuple.bip,bip.iso,bip.map_seq_map,hi l,hj l]

theorem bip_assoc (x y z : Tuple Λ A) :
    ((x.bip y).bip z).Same (x.bip (y.bip z)) := by
  refine ⟨bip.assoc ..,fun l => ?_⟩
  simp only [Tuple.bip,bip.assoc]
  apply bip.ext_in
  · simp
  · apply bip.ext_in <;> simp

theorem map_bip (x y : Tuple Λ A) (F : AF A B) :
    ((x.bip y).map F).Same ((x.map F).bip (y.map F)) :=
  ⟨_,fun l => F.bipIso_natural (x.op l) (y.op l)⟩

variable [Abel A]

theorem Inter.of_seq {g} (e : y.Inter z g) (hm : g.Monic) (h : x.Inter z (f ≫ₐ g)) :
    x.Inter y f := fun l =>
  hm.cancel.mp (by rw [Mor.seq_assoc,h,Mor.seq_assoc,Mor.seq_assoc,e])

namespace Filtered

theorem post (h : x.Filtered y) (e : y.Same z) : x.Filtered z := by
  cases h with
  | iso i => exact .iso (i.trans e)
  | step h a b ha hb k i => exact .step h a b ha hb k (e.symm.trans i)

theorem pre (h : y.Filtered z) (e : x.Same y) : x.Filtered z := by
  cases h with
  | iso i => exact .iso (e.trans i)
  | step h a b ha hb k hg =>
    obtain ⟨i,hi⟩ := e
    exact .step h _ _ (ha.seq hi.inv) (hi.seq hb)
      (k.of_iso (.refl _) i.symm (.refl _) (by simp) (by simp)) hg

theorem map [Abel B] (h : x.Filtered y) {F : AF A B} (hF : F.Exact) :
    (x.map F).Filtered (y.map F) := by
  induction h with
  | iso i => exact .iso (i.map F)
  | step h a b ha hb k e ih =>
    exact .step ih _ _ (ha.map F) (hb.map F) (hF k) ((e.map F).trans (map_bip ..))

end Filtered

def Short (x y z : Tuple Λ A) : Prop :=
  ∃ a b, x.Inter y a ∧ y.Inter z b ∧ ShortExactA a b

theorem Short.map [Abel B] (h : Short x y z) {F : AF A B} (hF : F.Exact) :
    Short (x.map F) (y.map F) (z.map F) := by
  obtain ⟨a,b,ha,hb,k⟩ := h
  exact ⟨_,_,ha.map F,hb.map F,hF k⟩

theorem Short.assoc {w t} (h : Short x t w) (k : Short y w z) :
    ∃ u, Short x u y ∧ Short u t z := by
  obtain ⟨a,b,ha,hb,h⟩ := h
  obtain ⟨c,d,hc,hd,k⟩ := k
  let p := (b ≫ₐ d).ker
  have hp : p = b.pull c.range := by rw [k.exact.range]; exact Mor.ker_seq ..
  have inv (l) : (t.op l).Sends p p := by
    unfold p
    rw [Mor.sends_iff_pull,← Mor.ker_seq,hb.seq hd]
    exact Mor.ker_le_seq ..
  let u : Tuple Λ A := ⟨p.obj,fun l => (inv l).restrict⟩
  have iu : u.Inter t p.incl := fun l => (inv l).restrict_incl
  refine ⟨u,?_,p.incl,_,iu,hb.seq hd, p.incl_monic,Mor.exact_ker _,h.epic.seq k.epic⟩
  have e₁ : a.range ≤ p := h.exact.range.le.trans (Mor.ker_le_seq ..)
  have e₂ : (p.incl ≫ₐ b).range = c.range := by
    rw [Mor.range_seq,p.range_incl,hp,h.epic.push_pull]
  obtain ⟨f,hf⟩ := p.incl_monic.exists_lift a (by rw [p.range_incl]; exact e₁)
  obtain ⟨g,hg⟩ := k.monic.exists_lift (p.incl ≫ₐ b) e₂.le
  refine ⟨f,g,iu.of_seq p.incl_monic (hf.symm ▸ ha), hc.of_seq k.monic (hg.symm ▸ iu.seq hb),
    .of_seq (hf.symm ▸ h.monic),ExactA.iff_range.mpr ?_,Mor.epic_iff_range.mpr ?_⟩
  · rw [← k.monic.ker_seq,hg,Mor.ker_seq,← h.exact.range,← hf,Mor.range_seq,
      p.incl_monic.pull_push]
  · apply k.monic.push_injective
    rw [← Mor.range_seq,hg,e₂,Mor.push_top]

theorem Short.extend {g q} (h : Short x y z) (hx : x.Filtered g) (hz : z.Filtered q) :
    y.Filtered (g.bip q) := by
  induction hz generalizing y with
  | iso e =>
    obtain ⟨a,b,ha,hb,k⟩ := h
    exact .step hx a b ha hb k ((Same.refl _).bip e.symm)
  | step _ a b ha hb k e ih =>
    obtain ⟨u,xuy,c,d,hc,hd,m⟩ := h.assoc ⟨a,b,ha,hb,k⟩
    exact .step (ih xuy) c d hc hd m
      (((Same.refl _).bip e).trans (bip_assoc ..).symm)

variable [Measured A]

theorem Same.len_eq (h : x.Same y) : len A x.obj = len A y.obj :=
  (len A).iso h.choose

theorem Filtered.len_eq (h : x.Filtered y) : len A x.obj = len A y.obj := by
  induction h with
  | iso e => exact e.len_eq
  | step _ _ _ _ _ k e ih =>
    rw [(len A).add k,ih,e.len_eq]
    exact ((len A).bip ..).symm

end Tuple

end OAI.Probability.Langlands.Amal
