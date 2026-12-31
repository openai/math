module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.TesterFuse
public import OAI.NumberTheory.Langlands.AF.SubVia
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Seams and finite PP operations

Use raw pointwise functions (`X : ∀ i, C i`, `T : ∀ i, Sb (X i)`, etc.),
without transporting to the Pi category explicitly. Given chosen seams on
the objects in question:

* `Arrow` means two arrows correspond under those seams;
* `Cut` means two cuts correspond likewise.

Then Arrow is closed under composition, Cut under finite lattice
operations, etc.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse

open scoped Ac

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  {D : Ac.{0}} [Abel D] {F : Fuse C D}
  {X Y Z : ∀ i, C i} {x y z : D}

theorem eval_pack (S : ∀ i, Sb (X i)) (i : I) : (Ac.eval C i).sub (pack S) = S i := by
  erw [pack, (Ac.eval_exact C i).sub_range]
  exact (S i).range_incl

section
variable {A : Ac.pi C}

theorem mem_of_coord {S : Sb A} (p : El A)
    (h : ∀ i, p i ∈ (Ac.eval C i).sub S) : p ∈ S := by
  rw [← S.range_incl]
  exact (Ac.pi.act_range S.incl p).mpr h

theorem pi_sub_le {S T : Sb A} (h : ∀ i, (Ac.eval C i).sub S ≤ (Ac.eval C i).sub T) :
    S ≤ T := by
  intro p hp
  rw [← S.range_incl] at hp
  exact mem_of_coord p fun i => h i ((Ac.pi.act_range S.incl p).mp hp i)

theorem pi_sub_eq {S T : Sb A} (h : ∀ i, (Ac.eval C i).sub S = (Ac.eval C i).sub T) :
    S = T :=
  le_antisymm (pi_sub_le fun i => (h i).le) (pi_sub_le fun i => (h i).ge)

theorem pack_eval (S : Sb A) : pack (fun i => (Ac.eval C i).sub S) = S :=
  pi_sub_eq fun _ => eval_pack _ _

end

theorem pack_mono {S T : ∀ i, Sb (X i)} (h : ∀ i, S i ≤ T i) : pack S ≤ pack T :=
  pi_sub_le fun i => by rw [eval_pack, eval_pack]; exact h i

theorem pack_top (X : ∀ i, C i) : pack (X := X) (fun _ => ⊤) = ⊤ :=
  pi_sub_eq fun _ => by rw [eval_pack, AF.sub_top]

theorem pack_bot (X : ∀ i, C i) : pack (X := X) (fun _ => ⊥) = ⊥ :=
  pi_sub_eq fun _ => by rw [eval_pack, AF.sub_bot]

theorem pack_inf (S T : ∀ i, Sb (X i)) :
    pack (fun i => S i ⊓ T i) = pack S ⊓ pack T :=
  pi_sub_eq fun i => by rw [(Ac.eval_exact C i).sub_inf, eval_pack, eval_pack, eval_pack]

theorem pack_sup (S T : ∀ i, Sb (X i)) :
    pack (fun i => S i ⊔ T i) = pack S ⊔ pack T :=
  pi_sub_eq fun i => by rw [(Ac.eval_exact C i).sub_sup, eval_pack, eval_pack, eval_pack]

theorem pack_push (f : ∀ i, Mor (X i) (Y i)) (S : ∀ i, Sb (X i)) :
    pack (fun i => (f i).push (S i)) = (Ac.piMor f).push (pack S) :=
  pi_sub_eq fun i => by erw [(Ac.eval_exact C i).sub_push, eval_pack, eval_pack]; rfl

theorem pack_pull (f : ∀ i, Mor (X i) (Y i)) (S : ∀ i, Sb (Y i)) :
    pack (fun i => (f i).pull (S i)) = (Ac.piMor f).pull (pack S) :=
  pi_sub_eq fun i => by erw [(Ac.eval_exact C i).sub_pull, eval_pack, eval_pack]; rfl

theorem pack_ker (f : ∀ i, Mor (X i) (Y i)) :
    pack (fun i => (f i).ker) = (Ac.piMor f).ker :=
  pi_sub_eq fun i => by erw [(Ac.eval_exact C i).sub_ker, eval_pack]; rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem pack_range (f : ∀ i, Mor (X i) (Y i)) :
    pack (fun i => (f i).range) = (Ac.piMor f).range :=
  pi_sub_eq fun i => by rw [(Ac.eval_exact C i).sub_range, eval_pack]; rfl

namespace Seam

variable {a : F.Seam X x} {b : F.Seam Y y} {c : F.Seam Z z}
  {f g : ∀ i, Mor (X i) (Y i)} {f' g' : Mor x y}
  {S T : ∀ i, Sb (X i)} {s t : Sb x}

theorem arrow_iff : a.Arrow b f f' ↔ F.af.Carries a.iso b.iso (Ac.piMor f) f' :=
  ⟨by rintro rfl; exact AF.carries .., fun h => h.eq.symm⟩

theorem Arrow.comm (h : a.Arrow b f f') :
    F.map f ≫ₐ b.iso.hom = a.iso.hom ≫ₐ f' :=
  arrow_iff.mp h

theorem Arrow.eq (h : a.Arrow b f f') (h' : a.Arrow b f g') : f' = g' :=
  Eq.trans (Eq.symm h) h'

theorem Cut.eq (h : a.Cut S s) (h' : a.Cut S t) : s = t :=
  Eq.trans (Eq.symm h) h'

theorem cut_iff : a.Cut S s ↔ F.af.subVia a.iso (pack S) = s := Iff.rfl

theorem aid_arrow (a : F.Seam X x) : a.Arrow a (fun _ => aid _) (aid _) :=
  arrow_iff.mpr (AF.carries_aid ..)

theorem zero_arrow (a : F.Seam X x) (b : F.Seam Y y) :
    a.Arrow b (fun _ => 0) 0 :=
  arrow_iff.mpr (AF.carries_zero ..)

theorem Arrow.add (h : a.Arrow b f f') (k : a.Arrow b g g') :
    a.Arrow b (fun i => f i + g i) (f' + g') :=
  arrow_iff.mpr ((arrow_iff.mp h).add (arrow_iff.mp k))

theorem Arrow.neg (h : a.Arrow b f f') :
    a.Arrow b (fun i => - f i) (- f') :=
  arrow_iff.mpr (arrow_iff.mp h).neg

theorem Arrow.seq (h : a.Arrow b f f')
    {g : ∀ i, Mor (Y i) (Z i)} {g' : Mor y z} (k : b.Arrow c g g') :
    a.Arrow c (fun i => f i ≫ₐ g i) (f' ≫ₐ g') :=
  arrow_iff.mpr ((arrow_iff.mp h).seq (arrow_iff.mp k))

theorem Cut.le (h : a.Cut S s) (k : a.Cut T t) (l : ∀ i, S i ≤ T i) : s ≤ t :=
  (cut_iff.mp h) ▸ (cut_iff.mp k) ▸ F.af.subVia_mono _ (pack_mono l)

theorem top_cut (a : F.Seam X x) : a.Cut (fun _ => ⊤) ⊤ := by
  erw [cut_iff, pack_top, AF.subVia_top]

theorem bot_cut (a : F.Seam X x) : a.Cut (fun _ => ⊥) ⊥ := by
  erw [cut_iff, pack_bot, AF.subVia_bot]

theorem Cut.inf (h : a.Cut S s) (k : a.Cut T t) :
    a.Cut (fun i => S i ⊓ T i) (s ⊓ t) := by
  erw [cut_iff, pack_inf, F.exact.subVia_inf, cut_iff.mp h, cut_iff.mp k]

theorem Cut.sup (h : a.Cut S s) (k : a.Cut T t) :
    a.Cut (fun i => S i ⊔ T i) (s ⊔ t) := by
  erw [cut_iff, pack_sup, F.exact.subVia_sup, cut_iff.mp h, cut_iff.mp k]

theorem Arrow.push (h : a.Arrow b f f') (k : a.Cut S s) :
    b.Cut (fun i => (f i).push (S i)) (f'.push s) := by
  rw [cut_iff, pack_push, (arrow_iff.mp h).subVia_push F.exact, cut_iff.mp k]

theorem Arrow.pull (h : a.Arrow b f f')
    {S : ∀ i, Sb (Y i)} {s : Sb y} (k : b.Cut S s) :
    a.Cut (fun i => (f i).pull (S i)) (f'.pull s) := by
  rw [cut_iff, pack_pull, (arrow_iff.mp h).subVia_pull F.exact, cut_iff.mp k]

theorem Arrow.ker (h : a.Arrow b f f') :
    a.Cut (fun i => (f i).ker) f'.ker := by
  rw [cut_iff, pack_ker, (arrow_iff.mp h).subVia_ker F.exact]

theorem Arrow.range (h : a.Arrow b f f') :
    b.Cut (fun i => (f i).range) f'.range := by
  rw [cut_iff, pack_range, (arrow_iff.mp h).subVia_range F.exact]

theorem Arrow.eq_of_eq (h : a.Arrow b f f') (k : a.Arrow b g g') (e : ∀ i, f i = g i) :
    f' = g' :=
  h.eq ((funext e).symm ▸ k)

theorem Cut.eq_of_eq (h : a.Cut S s) (k : a.Cut T t) (e : ∀ i, S i = T i) : s = t :=
  h.eq ((funext e).symm ▸ k)

theorem Arrow.monic (h : a.Arrow b f f') (k : ∀ i, (f i).Monic) : f'.Monic :=
  Mor.monic_iff_ker.mpr (h.ker.eq_of_eq a.bot_cut fun i => Mor.monic_iff_ker.mp (k i))

theorem Arrow.epic (h : a.Arrow b f f') (k : ∀ i, (f i).Epic) : f'.Epic :=
  Mor.epic_iff_range.mpr (h.range.eq_of_eq b.top_cut fun i => Mor.epic_iff_range.mp (k i))

theorem exists_of_range (h : b.Cut (fun i => (f i).range) f'.range)
    (mf : ∀ i, (f i).Monic) (mf' : f'.Monic) :
    ∃ a : F.Seam X x, a.Arrow b f f' := by
  have m : (Ac.piMor f).Monic := (Mor.monic_pi_iff _).mpr mf
  have m' := (F.exact.map_monic m).seq b.iso.hom_monic
  erw [cut_iff, pack_range, AF.subVia, F.exact.sub_range, ← Mor.range_seq] at h
  exact ⟨⟨m'.iso mf' h⟩, arrow_iff.mpr (m'.iso_hom ..).symm⟩

theorem exists_of_ker (h : a.Cut (fun i => (f i).ker) f'.ker)
    (ef : ∀ i, (f i).Epic) (ef' : f'.Epic) :
    ∃ b : F.Seam Y y, a.Arrow b f f' := by
  have k : (Ac.piMor f).Epic := (Mor.epic_pi_iff _).mpr ef
  have m := F.exact.map_epic k
  have m' := a.iso.hom_epic.seq ef'
  erw [cut_iff, pack_ker, AF.subVia, F.exact.sub_ker] at h
  have eq : (F.af.map (Ac.piMor f)).ker = (a.iso.hom ≫ₐ f').ker := by
    rw [Mor.ker_seq, ← h, a.iso.hom_monic.pull_push]
  exact ⟨⟨m.iso m' eq⟩, arrow_iff.mpr (m.iso_hom ..)⟩

theorem Cut.incl (h : a.Cut S s) :
    ∃ b : F.Seam (fun i => (S i).obj) s.obj, b.Arrow a (fun i => (S i).incl) s.incl :=
  exists_of_range (by simpa only [Sb.range_incl] using h)
    (fun _ => Sb.incl_monic _) (Sb.incl_monic _)

theorem Cut.proj (h : a.Cut S s) :
    ∃ b : F.Seam (fun i => (S i).quot) s.quot, a.Arrow b (fun i => (S i).proj) s.proj :=
  exists_of_ker (by simpa only [Sb.ker_proj] using h)
    (fun _ => Sb.proj_epic _) (Sb.proj_epic _)

theorem arrow_map (a : F.Seam X x) (b : F.Seam Y y) (f : ∀ i, Mor (X i) (Y i)) :
    a.Arrow b f (a.map b f) := rfl

theorem cut_cut (a : F.Seam X x) (S : ∀ i, Sb (X i)) : a.Cut S (a.cut S) := rfl

end Seam

variable (F)

theorem arrow_map (f : ∀ i, Mor (X i) (Y i)) :
    (F.link X).Arrow (F.link Y) f (F.map f) :=
  Seam.arrow_iff.mpr (AF.carries_map ..)

theorem cut_cut (S : ∀ i, Sb (X i)) : (F.link X).Cut S (F.cut S) :=
  F.af.subVia_refl _

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse
