module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross.Station.Connections
public import OAI.NumberTheory.Langlands.FundamentalCurve.Down.Atelier.Tile

/-!
# Strictness of paid maps and gauge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross

open ED ED.Torsion ED.Code
open Mirror Spindle
open scoped Ac Space Matrix

open Down

variable {G : Ac.{0}} [Abel G] [Space G] {X : G} {n : Type} [Fintype n]
    [Division] [TorsionData] [Phases]
variable {I J : Type} [Fintype I] [Fintype J]
variable {R : Type} {S : Atelier G R} {b : Bundle n X}

section
variable {A : Diagram n G} (T : S.Table A)

/-- Tray of width models. -/
def stack (W : Width n) (I : Type) [Fintype I] :=
  S.tray (T.m W) (Pack.biproPack _ I)

omit [Space G] [TorsionData] [Phases] in
lemma stack_sell {Y : G} {y : S.M Y} {U V} {W W'} {c}
    (h : S.Tile y U V (stack T W I))
    (hw : W' = W) (hc : Fintype.card I = c) :
    T.Sale W' c y U V := by
  subst W'
  exact ⟨I, inferInstance, _, _, _, hc, S.tray_ok (T.m W) (Pack.biproPack _ I), h⟩

omit [Space G] [TorsionData] [Phases] in
lemma paidSub {W V}
    {f : Mor (copies I (A W)) (copies J (A V))} (h : PaidMono A f) :
    S.Sub S.tr (stack T W I) (stack T V J) f :=
  T.paidMono (S.tray_ok ..) (S.tray_ok ..) h.sections h.split

omit [Space G] [TorsionData] [Phases] in
lemma paidQu {W V}
    {f : Mor (copies I (A W)) (copies J (A V))} (h : PaidEpi A f) :
    S.Qu S.tr (stack T W I) (stack T V J) f :=
  T.paidEpi (S.tray_ok ..) (S.tray_ok ..) h.sections h.split

end

namespace Gear

variable (z : Gear b) (T : S.Table z.A) {x : S.M X}

lemma strict (he : S.Iso S.tr x (T.m 0) z.e)
    (hv : ∀ a, S.Sound x x (b.V a)) (r : I → n → P) :
    S.Iso S.tr (stack T 0 I) (S.col (Col.num I) x) (z.sleeve r) := by
  have leg (i) : S.Iso S.tr (T.m 0) x (z.leg (r i)) :=
    he.symm.trans (Atelier.Good.iso (hv (r i)) le_rfl)
  have col : S.Tray x (Col.copies I X) (S.col (Col.num I) x) :=
    (S.col_tray ..).re _
  have st : S.Tray (T.m 0) (Pack.biproPack _ I) (stack T 0 I) := S.tray_ok ..
  have eq i :
      (z.sleeve r).hom ≫ₐ (Col.copies I X).proj i =
        (Pack.biproPack _ I).proj i ≫ₐ (z.leg (r i)).hom :=
    z.sleeve_proj r i
  constructor
  · apply col.into
    intro i
    rw [eq]
    exact (st.proj i).seq (leg i).hom
  · apply st.into
    intro i
    have e : (z.sleeve r).inv ≫ₐ (Pack.biproPack _ I).proj i =
        (Col.copies I X).proj i ≫ₐ (z.leg (r i)).inv := by
      apply (z.sleeve r).hom_epic.cancel.mp
      rw [← Mor.seq_assoc,IsoA.hom_inv,Mor.aid_seq,← Mor.seq_assoc,eq,Mor.seq_assoc,
        IsoA.hom_inv,Mor.seq_aid]
    rw [e]
    exact (col.proj i).seq (leg i).inv

end Gear

omit [Space G] [Division] [TorsionData] [Phases] in
lemma tileRange {Y : G} {x : S.M X} {y : S.M Y} {f : Mor X Y}
    (h : S.Sub S.tr x y f) : S.Tile y ⊥ f.range x := by
  have k := (Atelier.Tile.full x).ofSub h
  rwa [Mor.push_bot,Mor.push_top] at k

omit [Space G] [Division] [TorsionData] [Phases] in
lemma tiles {Y A B : G} {x : S.M X} {y : S.M Y} {a : S.M A} {b : S.M B}
    {i : Mor A Y} {p : Mor Y B} {l : Mor A X} {r : Mor X B} {h : Mor Y Y}
    (hi : S.Sub S.tr a y i) (hp : S.Qu S.tr y b p)
    (hl : S.Qu S.tr a x l) (hr : S.Sub S.tr x b r)
    (e : l ≫ₐ r = i ≫ₐ h ≫ₐ p) :
    S.Tile y (i.range ⊓ h.pull p.ker) i.range x ∧
    S.Tile y p.ker (p.ker ⊔ h.push i.range) x := by
  constructor
  · have t := ((Atelier.Tile.full x).ofQu hl).ofSub hi
    rwa [Mor.pull_bot,Mor.pull_top,Mor.push_top,← hr.monic.ker_seq,e,Mor.ker_seq,
      Mor.ker_seq,Mor.push_pull,inf_comm] at t
  · have t := (tileRange hr).ofQu hp
    rwa [Mor.pull_bot,← hl.epic.range_seq,e,← Mor.seq_assoc,Mor.range_seq,
      Mor.pull_push,Mor.range_seq,sup_comm] at t

end OAI.NumberTheory.Langlands.FundamentalCurve.Hull.Cross
