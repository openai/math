module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.StrictBasic

/-!
# Rising via naturality
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page

open ArithmeticIntersections Arith
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B}
variable [SecondCountableTopology T.K] {L : T.Level}
variable {X Y : L.Spool}
variable [L.BenchKit] {P Q : Page X}

/-- If every plot factors through a fixed strict arrow and a crafted suffix of
the corresponding plot, and frame strictness transfer, then pages compare. -/
lemma rises_of
    {u} (hu : Bundle.Strict P.base Q.base u)
    {b} (hb : X.Crafted X b)
    (e : ∀ z, P.plot z = u ≫ₐ Q.plot z ≫ₐ b z)
    (s : ∀ z, (Q.frame z).Strict → (P.frame z).Strict) :
    P.Rises Q where
  peak h := by
    refine ⟨fun z => s z (h.strict z),h.payment,?_⟩
    obtain ⟨Y,q,t,hq,ht,k⟩ := h.view
    exact ⟨Y,_,_,hu.seq hq,ht.post hb le_rfl,
      fun z => by rw [e,k,Mor.seq_assoc,Mor.seq_assoc]⟩
  pit := by
    rintro U Ω r ⟨Y,Z,q,t,hr,hq,ht,g⟩
    refine ⟨Y,Z,_,_,hr,hq.seq hu,hb.seq ht,?_⟩
    have eq (z) : q ≫ₐ P.plot z ≫ₐ t z =
        (q ≫ₐ u) ≫ₐ Q.plot z ≫ₐ b z ≫ₐ t z := by
      rw [e]
      repeat' erw [Mor.seq_assoc]
    erw [funext eq] at g
    exact g


/-- Pivot criterion. The slot pivot is strictly reversible both physically
and in frames (in frames it's a two-way operator). -/
public lemma rises
    {u : Mor P.base Q.base} {v : ∀ z, Mor (P.slot z) (Q.slot z)}
    (h : ∀ z, P.eval z ≫ₐ v z = u ≫ₐ Q.eval z)
    (hv : ∀ z, ∃ j, Bundle.StrictIso (P.slot z) (Q.slot z) j ∧
      L.H.gen.map (v z) = j.hom)
    (b : L.Z → IsoA X.gen X.gen)
    (bh : X.Crafted X (fun z => (b z).hom))
    (bi : X.Crafted X (fun z => (b z).inv))
    (e : ∀ z, (P.frame z).hom ≫ₐ (b z).hom =
      L.H.gen.map (v z) ≫ₐ (Q.frame z).hom) :
    P.Rises Q := by
  have e' (z) : (P.frame z).hom =
      L.H.gen.map (v z) ≫ₐ (Q.frame z).hom ≫ₐ (b z).inv := by
    rw [← Mor.seq_assoc,← e,Mor.seq_assoc,IsoA.hom_inv,Mor.seq_aid]
  have hu : Bundle.Integral P.base Q.base (L.H.gen.map u) := ⟨_,rfl⟩
  refine rises_of hu.strict bi (fun z => ?_) (fun z hz => ?_)
  · unfold plot
    erw [e',← Mor.seq_assoc,← AF.map_seq,h,AF.map_seq]
    repeat' erw [Mor.seq_assoc]
  · obtain ⟨j,hj,m⟩ := hv z
    have eq : P.frame z = j.trans ((Q.frame z).trans (b z).symm) :=
      IsoA.ext (by rw [e',m]; rfl)
    unfold Wrap.Strict at hz ⊢
    rw [eq]
    exact hj.trans (hz.trans ⟨bi.strict z,bh.strict z⟩)

/-- Compatibility of frames and an isomorphism of physical pages. -/
public lemma rises_iso
    (u : IsoA P.base Q.base) (v : ∀ z, IsoA (P.slot z) (Q.slot z))
    (h : ∀ z, P.eval z ≫ₐ (v z).hom = u.hom ≫ₐ Q.eval z)
    (e : ∀ z, (P.frame z).hom = L.H.gen.map (v z).hom ≫ₐ (Q.frame z).hom) :
    P.Rises Q := by
  have k : X.Crafted X (fun _ => aid _) := .constant X.h.strict_aid
  refine rises h (fun z => ?_) (fun _ => .refl _) k k (fun z => ?_)
  · exact ⟨_,Bundle.strictIso_mapIso _ _ (L.H.obj.iso (v z)),rfl⟩
  · exact (Mor.seq_aid _).trans (e z)

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Level.Page
