module

public import OAI.NumberTheory.Langlands.Transverse.PairAPI
import OAI.NumberTheory.Langlands.OfCategoryIndependent

/-!
# Constructing a two-row splitting

After projecting onto the first target, project onto the second target,
transverse in particular to the kernel of the first projection.
-/

namespace OAI.NumberTheory.Langlands
open scoped Ac
open Filter

public theorem batteryFilter.factor {A : Ac} [Tensor A] [Abel A] [Measured A]
    [TensorMeasured A] {B : A} (h : len A B = 1) {P : A → Prop}
    (hp : ∀ᶠ D in batteryFilter (len A), P D) :
    ∀ᶠ W in batteryFilter (len A),
      ∃ D, Nonempty (IsoA W (B ⊗ₒ D)) ∧ P D := by
  obtain ⟨D, hd, g⟩ := (mem_iff (len_tUnit A) len_tObj).mp hp
  have hb : len A (B ⊗ₒ D) = 1 := by rw [len_tObj, h, hd, mul_one]
  apply ((fits hb).and (mass _)).mono
  rintro W ⟨⟨E, ⟨i⟩⟩, hw⟩
  refine ⟨_, ⟨i.symm.trans (tAssoc ..)⟩, g _ (FitsIn.left ..) ?_⟩
  rwa [len_tObj, hd, ← hb, ← len_tObj, (len A).iso i, hb]

namespace Transverse

variable {A : Ac.{0}} [Tensor A] {X Y Z B D : A}
variable {S : WireSys A} [S.Independent]


theorem fullRank {p : Mor (X ⊗ₒ B) (Y ⊗ₒ B)}
    {q : Mor ((X ⊗ₒ B) ⊗ₒ D) ((Z ⊗ₒ B) ⊗ₒ D)}
    (hp : Projects S.mass p (S.mass Y) 0)
    (hq : Projects S.mass q (S.mass Z) 0)
    (he : S.mass X = S.mass Y + S.mass Z) (hb : S.mass B = 1) :
    let f := bip.lift (p ▷ₐ D) q
    S.len.rank f = S.mass ((X ⊗ₒ B) ⊗ₒ D) := by
  intro f
  have hr : S.len.rank p = S.mass Y := by
    have g := hp.transverse hb (S := S) rfl (p := ⊤) (fun _ _ => S.rk_rect ..)
    have h : S.mass Y ≤ S.mass X := by rw [he]; exact le_add_of_nonneg_right (S.mass_nonneg _)
    rw [S.ten.cyl_top] at g
    exact g.trans (min_eq_right h)
  have hk : rk (S.pre p ⊥) = S.mass Z := by
    have g := S.len.add p ⊤
    rw [top_inf_eq] at g
    change S.mass (X ⊗ₒ B) = rk (S.pre p ⊥) + S.len.rank p at g
    rw [S.mass_tensor, hb, mul_one, he, hr] at g
    exact add_right_cancel (g.symm.trans (add_comm ..))

  have g := hq S.eval_mass (show Balanced _ _ _ (S.pre p ⊥) _ 0 by
    rw [← hk]
    exact WireSys.Flat.balanced (fun _ _ => S.rk_rect ..))
  rw [S.ten.cyl_pre, S.ten.cyl_bot, mul_zero, add_zero, zero_mul] at g

  have h : S.len (S.pre f ⊥) = 0 := by
    refine le_antisymm ((S.eval_mass.mono ?_).trans g) (S.eval_mass.nonneg _)
    refine le_inf ?_ ?_
    · rw [← show f ≫ₐ bip.fst = p ▷ₐ D from bip.lift_fst .., S.pre_seq]
      exact S.pre_mono _ bot_le
    · rw [← show f ≫ₐ bip.snd = q from bip.lift_snd .., S.pre_seq]
      exact S.pre_mono _ bot_le
  have k := S.len.add f ⊤
  rw [top_inf_eq, h, zero_add] at k
  exact k.symm

public theorem pairAPI : PairAPI := by
  constructor
  intro A _ _ _ _ h X Y Z he
  obtain ⟨B, p, hb, hp⟩ := h.project X Y
  apply (batteryFilter.factor hb
    (h.eventually_projects (X ⊗ₒ B) (Z ⊗ₒ B))).mono
  rintro W ⟨D, ⟨e⟩, q, hq⟩
  rw [len_tObj, hb, mul_one] at hq
  let f := bip.lift (p ▷ₐ D) q
  have hr : (len A).rk f = len A ((X ⊗ₒ B) ⊗ₒ D) := by
    let S := WireSys.ofCategory A
    have ht : S.mass = len A := funext (WireSys.mass_ofCategory A)
    rw [← Length.toPP_rank, ← WireSys.mass_ofCategory A ((X ⊗ₒ B) ⊗ₒ D)]
    exact fullRank (S := S) (by rwa [ht]) (by rwa [ht]) (by rwa [ht]) (by rwa [ht])
  have hi : f.IsIso := by
    rw [(len_faithful A).isIso_iff, hr, (len A).bip]
    simp only [len_tObj, he, add_mul, true_and]
  let enter (T : A) : IsoA (T ⊗ₒ W) ((T ⊗ₒ B) ⊗ₒ D) :=
    ((tLeft T).iso e).trans (tAssoc ..).symm
  refine ⟨(enter X).trans (hi.iso.trans
    (bip.iso (enter Y).symm (enter Z).symm)), ?_, ?_⟩
  · dsimp only [IsoA.trans_hom, Mor.IsIso.iso, f, bip.iso]
    rw [Mor.seq_assoc, Mor.seq_assoc, bip.map_fst, ← Mor.seq_assoc (bip.lift ..), bip.lift_fst]
    simpa only [Mor.seq_assoc, enter, IsoA.trans_hom] using!
      ((hp.amp D).change e).post (enter Y).symm
  · dsimp only [IsoA.trans_hom, Mor.IsIso.iso, f, bip.iso]
    rw [Mor.seq_assoc, Mor.seq_assoc, bip.map_snd, ← Mor.seq_assoc (bip.lift ..), bip.lift_snd]
    simpa only [Mor.seq_assoc, enter, IsoA.trans_hom] using!
      ((hq.reduce hb).change e).post (enter Z).symm

end Transverse
end OAI.NumberTheory.Langlands

