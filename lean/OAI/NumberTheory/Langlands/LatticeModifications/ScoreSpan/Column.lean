module

public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Actions
public import OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan.Equipment
import OAI.NumberTheory.Langlands.GenericBasic
import OAI.NumberTheory.Langlands.Length.WinLength
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Strict columns between slices

Given nested cuts S ≤ T of X, and wire V with area V + rk S ≤ rk T,
after amplification insert a column V → X landing in T,
strictly independent of S. In fact the independence property we obtain
doesn't even require nesting.

Project V ⊕ X to dimension rk T. On T this gives an iso (of bundles, on
a strict lift); lift the projection of V through this iso to get the column.
This same projection then certifies the independence property.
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

open Filter
variable {V W X Y : FB C}

section
omit [LocalCore C] [SemTensor C] [TailTensor C]

lemma ship_top (f : Mor X Y) : ship f ⊤ = ((gen C).map f).range :=
  Mor.push_top _

private lemma lift_cut (S : Cut X) :
    ∃ A, ∃ i : Mor A X, i.StrictMono ∧ ship i ⊤ = S ∧ area A = rk S := by
  obtain ⟨A, _, i, _, h, g⟩ := gen_lift_cut S
  refine ⟨A, i, h.mono, (ship_top _).trans g, ?_⟩
  rw [← g, ← ship_top, rank_ship h.mono, rank_top]

private lemma iso_of_strict {f : Mor X Y} (hf : f.StrictMono) (e : area X = area Y) :
    f.IsIso := by
  refine hf.isIso fun d => (len_faithful C).epic_of_rk ?_
  unfold area at e
  rw [len_gen, len_gen] at e
  rw [(len C).rk_monic (hf d), (len C).win_eq Y, (len C).win_eq X d, e]

lemma area_bip (X Y : FB C) : area (bip X Y) = area X + area Y :=
  ((len _).iso ((gen C).bipIso X Y)).trans ((len _).bip ..)

omit [GenericKit] [Measured C] [LengthComplete C]

lemma strict_aid (X : FB C) : (aid X).StrictMono :=
  (IsoA.refl X).hom_isIso.strictMono

private lemma strict_inr (X Y : FB C) :
    (bip.inr : Mor Y (bip X Y)).StrictMono :=
  Mor.StrictMono.of_seq (g := bip.snd) (by rw [bip.inr_snd]; exact strict_aid _)

lemma strict_map {f : Mor V X} {g : Mor W Y} (hf : f.StrictMono) (hg : g.StrictMono) :
    (bip.map f g).StrictMono := by
  intro d
  apply Mor.Monic.of_seq (g := ((win d).bipIso X Y).hom)
  rw [AF.bipIso_natural]
  exact (IsoA.hom_monic _).seq (bip.monic_map (hf d) (hg d))

end

omit [GenericKit] [LengthComplete C] in
lemma Wired.bip (h : Wired J X) (g : Wired J Y) : Wired J (bip X Y) := by
  obtain ⟨x, ⟨e⟩⟩ := h
  obtain ⟨y, ⟨d⟩⟩ := g
  exact ⟨_, ⟨(J.bipIso x y).trans (_root_.OAI.NumberTheory.Langlands.bip.iso e d)⟩⟩

lemma ship_wr (f : Mor X Y) (W : FB C) :
    ship (f ▷ₐ W) ⊤ = rect (ship f ⊤) ⊤ := by
  rw [← rect_top X W, ship_rect, ship_id]

/-- The column fits in T and combines with any strict column in S to a
jointly strict column. -/
def Inserts (S T : Cut X) (c : Mor V X) :=
  ship c ⊤ ≤ T ∧
  ∀ {Z} {g : Mor Z X}, g.StrictMono → ship g ⊤ ≤ S → (bip.desc c g).StrictMono

omit [LocalCore C] [SemTensor C] [TailTensor C] in
private lemma joint_sub {c : Mor V X} {i : Mor Y X} {g : Mor W X}
    (hi : i.StrictMono) (h : (bip.desc c i).StrictMono)
    (hg : g.StrictMono) (le : ship g ⊤ ≤ ship i ⊤) :
    (bip.desc c g).StrictMono := by
  rw [ship_top, ship_top] at le
  obtain ⟨j, rfl⟩ := (hi.gen_range_factor g).mp le
  have e : bip.map (aid _) j ≫ₐ bip.desc c i = bip.desc c (j ≫ₐ i) := by
    apply bip.ext_out
    · rw [bip.inl_map_seq, Mor.aid_seq, bip.inl_desc, bip.inl_desc]
    · rw [bip.inr_map_seq, bip.inr_desc, bip.inr_desc]
  rw [← e]
  exact (strict_map (strict_aid _) hg.of_seq).seq h

/-- Distributing out the biproduct, the projection on V ⊕ S is strict. -/
private lemma joint {a : ℝ} {p : Mor (bip V X ⊗ₒ W) Y} (hp : ClearUpTo p a)
    {U : FB C} {i : Mor U X} (hi : i.StrictMono) (h : area V + area U ≤ a) :
    (bip.desc (bip.inl ▷ₐ W ≫ₐ p) (i ▷ₐ W ≫ₐ bip.inr ▷ₐ W ≫ₐ p)).StrictMono := by
  have bp := hp (strict_map (strict_aid V) hi) (by rwa [area_bip])
  rw [← Mor.seq_assoc, ← wr_seq, ← bip.desc_seq]
  have e : bip.desc (bip.inl ▷ₐ W) ((i ≫ₐ bip.inr) ▷ₐ W) =
      ((tRight W).bipIso V U).inv ≫ₐ (bip.map (aid V) i ▷ₐ W) := by
    rw [bip.map_eq_desc, Mor.aid_seq]
    exact ((tRight W).bipIso_desc bip.inl (i ≫ₐ bip.inr)).symm
  rw [e, Mor.seq_assoc]
  exact ((tRight W).bipIso V U).inv_isIso.strictMono.seq bp

variable [Subsingleton (Eval C)]

theorem Equipment.column (E : Equipment J) (vx : Wired J X) (vv : Wired J V)
    {S T : Cut X} (h : area V + rk S ≤ rk T) :
    ∀ᶠ W in E.fresh, ∃ c : Mor (V ⊗ₒ W) (X ⊗ₒ W), Inserts (rect S ⊤) (rect T ⊤) c := by
  obtain ⟨U, i, hi, si, au⟩ := lift_cut S
  obtain ⟨A, k, hk, tk, aa⟩ := lift_cut T
  filter_upwards [E.good, E.project (vv.bip vx) _ (rk_nonneg T)] with W good proj
  obtain ⟨Y, p, ay, hp⟩ := proj
  have tk' : (k ▷ₐ W ≫ₐ bip.inr ▷ₐ W ≫ₐ p).IsIso := by
    rw [← Mor.seq_assoc, ← wr_seq]
    exact iso_of_strict (hp (hk.seq (strict_inr V X)) aa.le)
      (by rw [area_tensor, good.2, mul_one, aa, ay])
  obtain ⟨j, -, ji⟩ := tk'
  refine ⟨(bip.inl ▷ₐ W ≫ₐ p) ≫ₐ j ≫ₐ k ▷ₐ W, ?_, ?_⟩
  · rw [ship_seq, ship_seq, ← tk, ← ship_wr]
    exact ship_mono _ le_top
  intro Z g hg le
  rw [← si, ← ship_wr] at le
  refine joint_sub (hi.tensor_right W) ?_ hg le
  apply Mor.StrictMono.of_seq (g := bip.inr ▷ₐ W ≫ₐ p)
  rw [bip.desc_seq, Mor.seq_assoc (_ ≫ₐ p), Mor.seq_assoc j, ji, Mor.seq_aid]
  exact joint hp hi (by rwa [au])

end OAI.NumberTheory.Langlands.LatticeModifications.ScoreSpan
