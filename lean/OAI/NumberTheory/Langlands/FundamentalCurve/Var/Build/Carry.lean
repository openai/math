module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build.Tile


/-!
# Cylindering away from a coefficient
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
open ArithmeticIntersections
open scoped Ac
open Ctx Emb

variable {R : Arith} {x y : Ctx R.Bundle}
variable {u v : Ctx R.Bundle}

lemma carry (e : u.Emb v) (f : Mor x.space.gen y.space.gen) (X : (x.pair u).space.Cut) :
    cyl[(Emb.refl y).pair e] ((f ▷ₐ u.space.gen).push X) =
      (f ▷ₐ v.space.gen).push (cyl[(Emb.refl x).pair e] X) := by
  obtain ⟨w,h,rfl⟩ : ∃ w, ∃ h : Iso (u.pair w) v, (inl ..).trans h.emb = e :=
    ⟨_, e.split.iso, Emb.ext e.split.spec⟩
  have shape (x) : (Emb.refl x).pair ((inl ..).trans h.emb) =
      (inl (x.pair u) w).trans ((Iso.assoc ..).trans ((Iso.refl x).pair h)).emb :=
    Emb.ext (by rintro (_|_) <;> rfl)
  simp only [shape, insertA_trans, insertA_inl, ← Sb.tensor_top, insertA_iso,
    Iso.cohGen_trans, Iso.cohGen_assoc, Iso.cohGen_pair, Iso.cohGen_refl, IsoA.trans_hom]
  rw [← Mor.seq_push]
  conv_lhs =>
    rw [← Mor.aid_push (⊤ : Sb w.space.gen), ← Sb.push_tensor, ← Mor.seq_push,
      ← Mor.seq_assoc, tAssoc_nat]
  simp [Mor.seq_assoc, IsoA.tensor, ← tMap_seq]

lemma repack (e : u.Emb v) (X : (x.pair u).space.Cut) :
    cyl[(Emb.refl (.leaf x.space)).pair e] X = cyl[(Emb.refl x).pair e] X := by
  have h := carry (x := x) (y := .leaf x.space) e (aid _) X
  simp only [tMap_aid, Mor.aid_push] at h
  exact h

open VTape
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Arith.Compatible R] {t : VTape R G}

namespace Deck
variable (D : Deck t) (vld : t.Valid)
variable {w : ℝ}

omit [Arith.Compatible R] in
lemma screen_pack (X : x.space.Cut) :
    D.screen w (.leaf x.space) X = D.screen w x X :=
  repack (D.leg w) _

include vld

lemma restrict_screen (hw : 0 ≤ w) (hx : x.Neutral)
    (f : Mor x.space.gen y.space.gen) (hf : x.space.Integral y.space f)
    (Y : y.space.Cut) (hY : t.s.Core y.space Y) :
    (f ▷ₐ _).push (D.screen w x (f.pull Y)) =
      D.screen w y Y ⊓ cyl[inl y (D.cell w)] f.range := by
  have hr : (f ▷ₐ (t.k.T w).gen).range = cyl[inl y (t.leaf w)] f.range := by
    rw [insertA_inl, Mor.range_tensor, Mor.range_aid, Sb.tensor_top]
  unfold screen
  rw [← carry (x := x) (y := y), vld.sect.sections_pull hw hY hx.space hf,
    Mor.push_pull, hr, insertA_inf, ← insertA_trans]
  rfl

lemma insert_screen (hw : 0 ≤ w) (e : x.Emb y) (hy : y.Neutral)
    (X : x.space.Cut) (hX : t.s.Core x.space X) :
    cyl[e.pair (.refl (D.cell w))] (D.screen w x X) = D.screen w y (cyl[e] X) := by
  have eq : ((Emb.refl x).pair (D.leg w)).trans (e.pair (.refl _)) =
      (e.pair (.refl _)).trans ((Emb.refl y).pair (D.leg w)) :=
    Emb.ext (by rintro (_|_) <;> rfl)
  rw [screen, screen, vld.sections_insert e hy hX hw, ← insertA_trans, ← insertA_trans, eq]

end Deck
end OAI.NumberTheory.Langlands.FundamentalCurve.Var.Build
