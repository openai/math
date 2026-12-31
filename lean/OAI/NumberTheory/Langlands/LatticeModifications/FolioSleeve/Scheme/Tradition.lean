module

public import OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve.Scheme.Incidence

/-!
# Comparison at legacy tokens
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve

open Supply

namespace Scheme

open Finset Easel

lemma band_dust {l : Lane} {t : Token} (a : l.Listed t) {F} (e : t.kind = .dust F) :
    band t = F := by simp [band,e,(a.dust_nonempty e).ne_empty]

lemma band_sub {l : Lane} {t : Token} (a : l.Listed t) :
    band t ⊆ l.shape.onSlots {t.slot} := by
  cases e : t.kind with
  | step => simp [band,e,Face.mem_onSlots,(a.step e).1]
  | mark => simp [band,e,Face.mem_onSlots,(a.mark e).1]
  | dust => exact ((band_dust a e).trans (a.dust e).1).subset

variable {t : Token} {A : Tokens}

section

variable (S : Scheme) (d : Draft)

lemma paid_dry (p : t.Dry) : (S.stroke d t).paid = {t.pay} := by
  refine Token.Dry.cases' p ?_ ?_ <;>
    simp [stroke,Stroke.paid,band,Stroke.atCol,Brush.paid,Brush.plus,Token.pay,Token.name₀]

lemma grains_dry (p : t.Dry) : (S.stroke d t).grains = ∅ := by
  refine Token.Dry.cases' p ?_ ?_ <;> simp [stroke,Stroke.grains]

lemma base_plain (p : A.Plain) : S.base d A = A.pay := by
  rw [base, Tokens.pay, ← biUnion_singleton]
  exact biUnion_congr rfl fun _ k => paid_dry _ _ (p _ k)

lemma dust_plain (p : A.Plain) : S.dust d A = ∅ :=
  (subset_empty.mp (biUnion_subset.mpr fun _ k => (grains_dry _ _ (p _ k)).subset))

lemma cell_plain (p : A.Plain) : S.cell d A = ⟨A.pay,∅⟩ := by
  rw [cell,base_plain _ _ p,dust_plain _ _ p]

lemma unlit_paid {l : Lane} (a : l.Listed t) (o : ¬ S.lights t) :
    (S.stroke d t).paid = t.base d := by
  by_cases p : t.Dry
  · rw [paid_dry _ _ p,p.base]
  rw [Token.Dry] at p
  push Not at p
  obtain ⟨F,e⟩ := p
  simp [Stroke.paid,stroke,e,o,band_dust a e,Stroke.atCol,Brush.paid,Brush.plus,
    unlitDust,Token.base,biUnion_singleton]

lemma unlit_grains {l : Lane} (a : l.Listed t) (o : ¬ S.lights t) :
    (S.stroke d t).grains = t.grains d := by
  by_cases p : t.Dry
  · rw [grains_dry _ _ p,p.grains]
  rw [Token.Dry] at p
  push Not at p
  obtain ⟨F,e⟩ := p
  unfold Stroke.grains Stroke.grain
  simp [stroke,e,o,band_dust a e,Stroke.atCol,
    Brush.grain,Brush.minus,unlitDust,Token.grains,biUnion_singleton]

lemma unlit_badges {l : Lane} (a : l.Listed t) (o : ¬ S.lights t) :
    (S.stroke d t).badges = t.allBadges d := by
  rw [Stroke.badges,unlit_paid _ _ a o,unlit_grains _ _ a o]; rfl

end

namespace Legible

variable {S : Scheme} {d : Draft} {T : Tray}
variable (h : S.Legible d T) (o : ∀ p ∈ T, S.lit p.name = false)
include h o

omit h in
lemma old (a : t ∈ T.kit.tokens) : ¬ S.lights t := by
  obtain ⟨_,k,p⟩ := mem_biUnion.mp a
  rw [lights,(Lane.listed p).name]
  rintro ⟨l,_⟩
  exact Bool.false_ne_true ((o _ k).symm.trans l)

lemma base_old (a : A ⊆ T.kit.tokens) : T.base A = S.base d A := by
  refine biUnion_congr rfl fun t m => ?_
  obtain ⟨k,p⟩ := h.names.listed (a m)
  rw [h.draft _ k, unlit_paid _ _ p (old o (a m))]

lemma dust_old (a : A ⊆ T.kit.tokens) : T.dust A = S.dust d A := by
  refine biUnion_congr rfl fun t m => ?_
  obtain ⟨k,p⟩ := h.names.listed (a m)
  rw [h.draft _ k, unlit_grains _ _ p (old o (a m))]

lemma cell_old (a : A ⊆ T.kit.tokens) : T.cell A = S.cell d A := by
  rw [Tray.cell,h.base_old o a,h.dust_old o a]
  rfl

open Dust

lemma agrees {N : Ac.{0}} [Tensor N] (w : Weave N Badge) :
    Book.Agrees T.kit.tokens (T.weaveBook w) (S.book d w) where
  obj a := congrArg w.v (h.cell_old o a)
  unit := by
    have b : Book.Agrees T.kit.tokens
        (T.colBook w.b w.r.book) (S.colBook d w.b w.r.book) :=
      (((.refl .. : Book.Agrees _ w.b _).pull h.names.takes_base (fun _ => h.base_old o)).tensor
        ((.refl .. : Book.Agrees _ w.r.book _).pull h.names.takes_dust
          (fun _ => h.dust_old o))).copies (fun _ => h.dust_old o)
    have r : ArrowEq (w.retract (T.cell ∅)) (w.retract (S.cell d ∅)) := by
      rw [h.cell_old o (empty_subset _)]; exact .rfl
    exact b.unit.seq r
  mul p c := by
    simp only [Tray.weaveBook,Scheme.book]
    rw [h.cell_old o c,h.cell_old o (p.left.trans c),
      h.cell_old o (p.right.trans c)]
    exact .rfl

end Legible
end Scheme
end OAI.NumberTheory.Langlands.LatticeModifications.FolioSleeve
