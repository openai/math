module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Span
public import OAI.NumberTheory.Langlands.ShapeBatch
import OAI.NumberTheory.Langlands.TensorSbBasic
public import OAI.NumberTheory.Langlands.LocalStrict
public import OAI.NumberTheory.Langlands.FBTensorStrict
import OAI.NumberTheory.Langlands.GenericCylinder

/-!
# Spans: tensoring and changing coordinates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan

open CategoryTheory.Langlands
open scoped Ac

variable [GenericKit.{0}]
variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
variable [LocalCore C] [SemTensor C] [TailTensor C]

variable {N : Ac.{0}} [Tensor N]
variable {J : TFun N (FB C)}

variable {W X Y Z : FB C}

section
omit [LocalCore C] [SemTensor C] [TailTensor C]

lemma area_nonneg (X : FB C) : 0 ≤ area X := (len _).nonneg _

lemma area_iso (e : IsoA X Y) : area X = area Y :=
  (len _).iso ((gen C).iso e)

lemma rank_top (X : FB C) : rk (⊤ : Cut X) = area X :=
  (len _).sb_top _

lemma ship_mono (f : Mor X Y) : Monotone (ship f) :=
  Mor.push_mono _

lemma ship_seq (f : Mor X Y) (g : Mor Y Z) (S : Cut X) :
    ship (f ≫ₐ g) S = ship g (ship f S) := by
  rw [ship, AF.map_seq]
  exact Mor.seq_push ..

lemma ship_id (S : Cut X) : ship (aid X) S = S := by
  rw [ship, AF.map_aid, Mor.aid_push]

lemma ship_inv (e : IsoA X Y) (S : Cut X) : ship e.inv (ship e.hom S) = S := by
  rw [← ship_seq, e.hom_inv, ship_id]

lemma ship_hom (e : IsoA X Y) (T : Cut Y) : ship e.hom (ship e.inv T) = T :=
  ship_inv e.symm T

lemma rank_ship {f : Mor X Y} (hf : f.StrictMono) (S : Cut X) :
    rk (ship f S) = rk S :=
  (len _).sb_push_monic hf.gen _

lemma rank_iso (e : IsoA X Y) (S : Cut X) :
    rk (ship e.hom S) = rk S :=
  rank_ship e.hom_isIso.strictMono _

end

lemma area_tensor [Subsingleton (Eval C)] (X Y : FB C) :
    area (X ⊗ₒ Y) = area X * area Y :=
  len_tObj (gen C X) (gen C Y)

lemma area_unit : area (tUnit (FB C)) = 1 := FG.len_unit

lemma rect_mono {S S' : Cut X} {T T' : Cut Y}
    (h : S ≤ S') (k : T ≤ T') : rect S T ≤ rect S' T' :=
  Sb.tensor_mono h k

lemma rect_top (X Y : FB C) : rect (X := X) (Y := Y) ⊤ ⊤ = ⊤ :=
  Sb.top_tensor_top (gen C X) (gen C Y)

lemma rank_rect [Subsingleton (Eval C)] (S : Cut X) (T : Cut Y) :
    rk (rect S T) = rk S * rk T := by
  change (len _).rk (S.incl ⊗ₐ T.incl) = _
  rw [(len _).rk_monic (S.incl_monic.tensor T.incl_monic)]
  exact len_tObj ..

lemma ship_rect (f : Mor W Y) (g : Mor X Z) (S : Cut W) (T : Cut X) :
    ship (f ⊗ₐ g) (rect S T) = rect (ship f S) (ship g T) := by
  rw [ship, gen_tensor]
  exact Sb.push_tensor ..

lemma ship_assoc (R : Cut X) (S : Cut Y) (T : Cut Z) :
    ship (tAssoc X Y Z).hom (rect (rect R S) T) = rect R (rect S T) :=
  Sb.assoc_push_tensor R S T

lemma ship_assoc' (R : Cut X) (S : Cut Y) (T : Cut Z) :
    ship (tAssoc X Y Z).inv (rect R (rect S T)) = rect (rect R S) T := by
  rw [← ship_assoc, ship_inv]

lemma ship_braid (S : Cut X) (T : Cut Y) :
    ship (tBraid X Y).hom (rect S T) = rect T S :=
  Sb.braid_push_tensor S T

lemma ship_interchange (R : Cut W) (S : Cut X) (T : Cut Y) (U : Cut Z) :
    ship (tInterchange W X Y Z).hom (rect (rect R S) (rect T U)) =
      rect (rect R T) (rect S U) := by
  change ship ((tAssoc W X _).hom ≫ₐ (W ◁ₐ
    ((tAssoc X Y Z).inv ≫ₐ ((tBraid X Y).hom ▷ₐ Z) ≫ₐ (tAssoc Y X Z).hom)) ≫ₐ
    (tAssoc ..).inv) _ = _
  rw [ship_seq, ship_assoc, ship_seq, ship_rect, ship_id,
    ship_seq, ship_assoc', ship_seq, ship_rect, ship_braid, ship_id, ship_assoc, ship_assoc']

section
omit [GenericKit] [LengthComplete C]

lemma Wired.tensor (h : Wired J X) (k : Wired J Y) : Wired J (X ⊗ₒ Y) := by
  obtain ⟨a, ⟨e⟩⟩ := h
  obtain ⟨b, ⟨f⟩⟩ := k
  exact ⟨_, ⟨(J.mul a b).symm.trans (e.tensor f)⟩⟩

lemma strict_tensor {f : Mor W Y} {g : Mor X Z}
    (hf : f.StrictMono) (hg : g.StrictMono) : (f ⊗ₐ g).StrictMono := by
  have h := (hf.tensor_right X).seq (hg.tensor_left Y)
  rw [tMap_seq_tMap, Mor.aid_seq, Mor.seq_aid] at h
  exact h

end

namespace Span

variable {q r : ℝ} {L : Span X} {S T : Cut X}

lemma Fits.mono (h : L.Fits q S T) (hr : r ≤ q) : L.Fits r S T := by
  obtain ⟨U, a, b, c, d⟩ := h
  exact ⟨U, a, b,
    (mul_le_mul_of_nonneg_right hr (mul_nonneg (rk_nonneg _) (area_nonneg _))).trans c,
    (mul_le_mul_of_nonneg_right hr (mul_nonneg (rk_nonneg _) (area_nonneg _))).trans d⟩

def one (X : FB C) : Span X where
  A := tUnit _
  B := tUnit _
  K := X
  j := (tRUnit X).inv
  k := (tRUnit X).inv
  jm := (tRUnit X).inv_isIso.strictMono
  km := (tRUnit X).inv_isIso.strictMono

lemma rates_one (X : FB C) : (one X).Rates J 1 :=
  ⟨area_unit, area_unit, tUnit N, ⟨J.unit.symm⟩⟩

lemma fits_one (S : Cut X) : (one X).Fits 1 S S := by
  have h : ship (tRUnit X).inv S =
      rect S (⊤ : Cut (tUnit _)) := by
    have e : ship (tRUnit X).hom (rect S ⊤) = S := Sb.runit_push_tensor S
    exact (congrArg (ship (tRUnit X).inv) e.symm).trans (ship_inv _ _)
  have e : 1 * (rk S * area (tUnit (FB C))) ≤ rk S := by
    rw [area_unit, mul_one, one_mul]
  exact ⟨S, h.le, h.le, e, e⟩

def via (L : Span X) (e : IsoA X Y) : Span Y where
  A := L.A
  B := L.B
  K := L.K
  j := L.j ≫ₐ e.hom ▷ₐ _
  k := L.k ≫ₐ e.hom ▷ₐ _
  jm := L.jm.seq (e.hom_isIso.strictMono.tensor_right _)
  km := L.km.seq (e.hom_isIso.strictMono.tensor_right _)

lemma Rates.via (h : L.Rates J q) (e : IsoA X Y) :
    (L.via e).Rates J q :=
  ⟨h.left, h.right, h.wire⟩

lemma Fits.via (h : L.Fits q S T) (e : IsoA X Y) :
    (L.via e).Fits q (ship e.hom S) (ship e.hom T) := by
  obtain ⟨U, a, b, c, d⟩ := h
  unfold Span.via Fits
  refine ⟨U, ?_, ?_, rank_iso e S ▸ c, rank_iso e T ▸ d⟩
  · rw [ship_seq]
    refine (ship_mono _ a).trans ?_
    rw [ship_rect, ship_id]
  · rw [ship_seq]
    refine (ship_mono _ b).trans ?_
    rw [ship_rect, ship_id]

def tensor (L : Span X) (M : Span Y) : Span (X ⊗ₒ Y) where
  A := L.A ⊗ₒ M.A
  B := L.B ⊗ₒ M.B
  K := L.K ⊗ₒ M.K
  j := L.j ⊗ₐ M.j ≫ₐ (tInterchange ..).hom
  k := L.k ⊗ₐ M.k ≫ₐ (tInterchange ..).hom
  jm := (strict_tensor L.jm M.jm).seq (tInterchange ..).hom_isIso.strictMono
  km := (strict_tensor L.km M.km).seq (tInterchange ..).hom_isIso.strictMono

variable [Subsingleton (Eval C)] {M : Span Y} {S' T' : Cut Y}

lemma Rates.tensor (h : L.Rates J q) (g : M.Rates J r) :
    (L.tensor M).Rates J (q * r) where
  left := (area_tensor ..).trans (congrArg₂ _ h.left g.left)
  right := (area_tensor ..).trans (by rw [h.right, g.right, one_mul])
  wire := h.wire.tensor g.wire

private lemma bill {l r : ℝ} {X₁ X₂ : FB C}
    {U : Cut W} {V : Cut Z} (hr : 0 ≤ r)
    (h : l * (rk S * area X₁) ≤ rk U)
    (g : r * (rk S' * area X₂) ≤ rk V) :
    l * r * (rk (rect S S') * area (X₁ ⊗ₒ X₂)) ≤ rk (rect U V) := by
  rw [rank_rect, rank_rect, area_tensor, mul_mul_mul_comm (rk S), mul_mul_mul_comm l]
  exact mul_le_mul h g
    (mul_nonneg hr (mul_nonneg (rk_nonneg _) (area_nonneg _))) (rk_nonneg _)

lemma Fits.tensor (h : L.Fits q S T) (g : M.Fits r S' T') (hr : 0 ≤ r) :
    (L.tensor M).Fits (q * r) (rect S S') (rect T T') := by
  obtain ⟨U, a, b, c, d⟩ := h
  obtain ⟨V, a', b', c', d'⟩ := g
  unfold Span.tensor
  refine ⟨rect U V, ?_, ?_, bill hr c c', bill hr d d'⟩
  · rw [ship_seq, ship_rect]
    refine (ship_mono _ (rect_mono a a')).trans ?_
    rw [ship_interchange, rect_top]
  · rw [ship_seq, ship_rect]
    refine (ship_mono _ (rect_mono b b')).trans ?_
    rw [ship_interchange, rect_top]

end Span
end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
