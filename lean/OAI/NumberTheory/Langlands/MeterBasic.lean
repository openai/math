module

public import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost.Meter
public import OAI.NumberTheory.Langlands.AbelBipro
import OAI.NumberTheory.Langlands.Length.LengthBipro
import OAI.NumberTheory.Langlands.AcReassociation
import OAI.NumberTheory.Langlands.AFExact
import Mathlib.Tactic.Linarith

/-!
# Meter rank calculus
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {c : Cost N}
variable {W X Y Z : N}

theorem _root_.OAI.NumberTheory.Langlands.Length.rk_iso_square {C : Ac} [Abel C] (ℓ : Length C ℝ)
    {W X Y Z : C} {f : Mor W X} {g : Mor Y Z} {a : IsoA W Y} {b : IsoA X Z}
    (h : f ≫ₐ b.hom = a.hom ≫ₐ g) :
    ℓ.rk f = ℓ.rk g := by
  rw [← ℓ.rk_seq_monic _ b.hom_monic, h, ℓ.rk_epic_seq a.hom_epic]

private theorem Reading.scale (r : Reading c) {X Y : r.C} (f : Mor X Y) (Z : N) :
    r.ℓ.rk (r.S.map f (aid Z)) = r.ℓ.rk f * c.rank Z := by
  change r.ℓ.rk (((r.S.right Z).map f)) = _
  conv_lhs => rw [← f.factor_incl]
  rw [AF.map_seq, r.ℓ.rk_epic_seq ((r.spec.right_exact Z).map_epic f.factor_epic),
      r.ℓ.rk_monic ((r.spec.right_exact Z).map_monic f.range.incl_monic)]
  exact r.spec.len _ _

namespace Meter
variable (m : c.Meter)
include m

theorem isRank : Spigot.IsRank c.rank := m.reads.some.spec.rank

theorem rank_tensor (X Y : N) : c.rank (X ⊗ₒ Y) = c.rank X * c.rank Y :=
  m.isRank.tensor ..

theorem rank_nonneg (X : N) : 0 ≤ c.rank X := m.isRank.nonneg X

theorem rank_iso (e : IsoA X Y) : c.rank X = c.rank Y := m.isRank.iso e

theorem cost_nonneg (f : Mor X Y) : 0 ≤ c.cost f := by
  obtain ⟨r⟩ := m.reads
  rw [r.cost]
  exact r.ℓ.rk_nonneg _

theorem cost_src (f : Mor X Y) : c.cost f ≤ c.rank X := by
  obtain ⟨r⟩ := m.reads
  rw [r.cost, r.rank]
  exact r.ℓ.rk_le_src _

theorem cost_tgt (f : Mor X Y) : c.cost f ≤ c.rank Y := by
  obtain ⟨r⟩ := m.reads
  rw [r.cost, r.rank]
  exact r.ℓ.rk_le_tgt _

theorem cost_zero (X Y : N) : c.cost (0 : Mor X Y) = 0 := by
  obtain ⟨r⟩ := m.reads
  rw [r.cost, AF.map_zero, Length.rk_zero]

theorem cost_aid (X : N) : c.cost (aid X) = c.rank X := by
  obtain ⟨r⟩ := m.reads
  rw [r.cost, r.rank, AF.map_aid, Length.rk_aid]

theorem loss_nonneg (f : Mor X Y) : 0 ≤ c.loss f :=
  sub_nonneg.mpr (m.cost_src _)

theorem deficit_nonneg (f : Mor X Y) : 0 ≤ c.deficit f :=
  sub_nonneg.mpr (m.cost_tgt _)

theorem cost_sub_le (f g : Mor X Y) : c.cost (f-g) ≤ c.cost f + c.cost g := by
  obtain ⟨r⟩ := m.reads
  simp only [r.cost, AF.map_sub]
  exact r.ℓ.rk_sub_le ..

theorem cost_seq_l (f : Mor X Y) (g : Mor Y Z) : c.cost (f ≫ₐ g) ≤ c.cost f := by
  obtain ⟨r⟩ := m.reads
  simp only [r.cost, AF.map_seq]
  exact r.ℓ.rk_seq_le_left ..

theorem cost_seq_r (f : Mor X Y) (g : Mor Y Z) : c.cost (f ≫ₐ g) ≤ c.cost g := by
  obtain ⟨r⟩ := m.reads
  simp only [r.cost, AF.map_seq]
  exact r.ℓ.rk_seq_le_right ..

theorem cost_seq (f : Mor X Y) (g : Mor Y Z) :
    c.cost f - c.loss g ≤ c.cost (f ≫ₐ g) := by
  obtain ⟨r⟩ := m.reads
  simp only [loss, r.rank, r.cost, AF.map_seq]
  linarith only [r.ℓ.le_rk_seq_add (r.eval.map f) (r.eval.map g)]

theorem loss_seq (f : Mor X Y) (g : Mor Y Z) :
    c.loss (f ≫ₐ g) ≤ c.loss f + c.loss g := by
  rw [loss, loss]
  linarith only [m.cost_seq f g]

theorem complex {f : Mor X Y} {g : Mor Y Z} (h : f ≫ₐ g = 0) :
    c.cost f ≤ c.loss g := by
  simpa only [h, m.cost_zero, sub_nonpos] using m.cost_seq f g

theorem split_mono {f : Mor X Y} {g : Mor Y X} (h : f ≫ₐ g = aid X) :
    c.cost f = c.rank X := by
  apply (m.cost_src _).antisymm
  rw [← m.cost_aid, ← h]
  exact m.cost_seq_l ..

theorem split_epi {f : Mor Y X} {g : Mor X Y} (h : f ≫ₐ g = aid Y) :
    c.cost g = c.rank Y := by
  apply (m.cost_tgt _).antisymm
  rw [← m.cost_aid, ← h]
  exact m.cost_seq_r ..

theorem cost_pre {f : Mor X Y} (hf : f.IsIso) (g : Mor Y Z) :
    c.cost (f ≫ₐ g) = c.cost g := by
  apply (m.cost_seq_r ..).antisymm
  simpa only [IsoA.inv_hom_seq] using!
    m.cost_seq_r hf.iso.inv (hf.iso.hom ≫ₐ g)

theorem cost_post (f : Mor X Y) {g : Mor Y Z} (hg : g.IsIso) :
    c.cost (f ≫ₐ g) = c.cost f := by
  apply (m.cost_seq_l ..).antisymm
  simpa only [Mor.seq_assoc, IsoA.hom_inv, Mor.seq_aid] using!
    m.cost_seq_l (f ≫ₐ hg.iso.hom) hg.iso.inv

theorem cost_square {f : Mor W X} {g : Mor Y Z} {a : Mor W Y} {b : Mor X Z}
    (ha : a.IsIso) (hb : b.IsIso) (e : f ≫ₐ b = a ≫ₐ g) :
    c.cost f = c.cost g := by
  rw [← m.cost_post f hb, e, m.cost_pre ha]

theorem cost_wr (f : Mor X Y) (Z : N) :
    c.cost (f ▷ₐ Z) = c.cost f * c.rank Z := by
  obtain ⟨r⟩ := m.reads
  rw [r.cost, r.cost, ← r.scale]
  exact (r.ℓ.rk_iso_square (r.moduleData.natural f (aid Z))).symm

theorem cost_wl (X : N) (g : Mor Y Z) :
    c.cost (X ◁ₐ g) = c.rank X * c.cost g := by
  rw [m.cost_square (IsoA.hom_isIso _) (IsoA.hom_isIso _) (tBraid_nat _ _),
    m.cost_wr, mul_comm]

theorem loss_wr (f : Mor X Y) (Z : N) :
    c.loss (f ▷ₐ Z) = c.loss f * c.rank Z := by
  rw [loss, loss, m.rank_tensor, m.cost_wr, sub_mul]

theorem loss_wl (X : N) (g : Mor Y Z) :
    c.loss (X ◁ₐ g) = c.rank X * c.loss g := by
  rw [loss, loss, m.rank_tensor, m.cost_wl, mul_sub]

theorem loss_tensor (f : Mor W X) (g : Mor Y Z) :
    c.loss (f ⊗ₐ g) ≤ c.loss f * c.rank Y + c.rank X * c.loss g := by
  rw [← m.loss_wr, ← m.loss_wl]
  simpa only [← tMap_seq, Mor.aid_seq, Mor.seq_aid] using
    m.loss_seq (f ▷ₐ Y) (X ◁ₐ g)

section
variable {ι : Type*} [Fintype ι] {A B : ι → N}

theorem rank_bipro (A : ι → N) : c.rank (bipro A) = ∑ i, c.rank (A i) := by
  obtain ⟨r⟩ := m.reads
  simp only [r.rank]
  rw [r.ℓ.iso (r.eval.biproIso A), Length.apply_bipro]

theorem cost_map (f : ∀ i, Mor (A i) (B i)) :
    c.cost (bipro.map f) = ∑ i, c.cost (f i) := by
  obtain ⟨r⟩ := m.reads
  simp only [r.cost]
  rw [r.ℓ.rk_iso_square (r.eval.biproIso_natural f), Length.rk_bipro_map]

theorem loss_map (f : ∀ i, Mor (A i) (B i)) :
    c.loss (bipro.map f) = ∑ i, c.loss (f i) := by
  simp only [loss, m.rank_bipro, m.cost_map, Finset.sum_sub_distrib]

end
end Meter

namespace Agree
variable (m : c.Meter)
include m

theorem refl (f : Mor X Y) : c.Agree f f := by
  rw [Agree, sub_self, m.cost_zero]

theorem of_eq {f g : Mor X Y} (e : f = g) : c.Agree f g := e ▸ refl m _

theorem seq_left {g g' : Mor Y Z} (e : c.Agree g g') (f : Mor X Y) :
    c.Agree (f ≫ₐ g) (f ≫ₐ g') := by
  rw [Agree, ← Mor.seq_sub]
  exact le_antisymm ((m.cost_seq_r ..).trans_eq e) (m.cost_nonneg _)

theorem seq_right {f f' : Mor X Y} (e : c.Agree f f') (g : Mor Y Z) :
    c.Agree (f ≫ₐ g) (f' ≫ₐ g) := by
  rw [Agree, ← Mor.sub_seq]
  exact le_antisymm ((m.cost_seq_l ..).trans_eq e) (m.cost_nonneg _)

variable {f g h : Mor X Y}

theorem ge (e : c.Agree f g) : c.cost g ≤ c.cost f := by
  have := m.cost_sub_le f (f-g)
  rwa [e, add_zero, sub_sub_cancel] at this

theorem trans_right (e : c.Agree f h) (e' : c.Agree g h) : c.Agree f g := by
  have := m.cost_sub_le (f-h) (g-h)
  rw [e,e', add_zero, sub_sub_sub_cancel_right] at this
  exact le_antisymm this (m.cost_nonneg _)

theorem symm (e : c.Agree f g) : c.Agree g f :=
  trans_right m (refl m _) e

theorem trans (e : c.Agree f g) (e' : c.Agree g h) : c.Agree f h :=
  trans_right m e (e'.symm m)

theorem cost (e : c.Agree f g) : c.cost f = c.cost g :=
  le_antisymm ((e.symm m).ge m) (e.ge m)

theorem wr (e : c.Agree f g) (Z : N) : c.Agree (f ▷ₐ Z) (g ▷ₐ Z) := by
  have h : (f-g) ▷ₐ Z = f ▷ₐ Z - g ▷ₐ Z := (tRight Z).map_sub _ _
  rw [Agree, ← h, m.cost_wr, e, zero_mul]

theorem wl (e : c.Agree f g) (Z : N) : c.Agree (Z ◁ₐ f) (Z ◁ₐ g) := by
  have h : Z ◁ₐ (f-g) = Z ◁ₐ f - Z ◁ₐ g := (tLeft Z).map_sub _ _
  rw [Agree, ← h, m.cost_wl, e, mul_zero]

end Agree

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost

/-!
# Square rank estimates

Includes the rank estimate for the derivative stack, and a double-problem
estimate for comparing old and new vacuum kernels.
-/


namespace OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost.Meter

open scoped Ac

variable {N : Ac.{0}} [Tensor N] {c : Cost N} (m : c.Meter)
variable {W X Y Z U V : N}
include m

lemma loss_aid (X : N) : c.loss (aid X) = 0 := by rw [loss, m.cost_aid, sub_self]

lemma loss_square {f : Mor W X} {g : Mor Y Z} {a : Mor W Y} {b : Mor X Z}
    (h : a ≫ₐ g = f ≫ₐ b) :
    c.loss f ≤ c.loss g + c.loss a := by
  have h' := m.cost_seq a g
  rw [h] at h'
  unfold loss at *
  linarith only [m.cost_seq_l f b, h']

lemma rank_bip (X Y : N) : c.rank (bip X Y) = c.rank X + c.rank Y :=
  m.isRank.bip ..

lemma cost_bip (f : Mor W X) (g : Mor Y Z) :
    c.cost (bip.map f g) = c.cost f + c.cost g := by
  obtain ⟨r⟩ := m.reads
  rw [r.cost, r.cost, r.cost, r.ℓ.rk_iso_square (r.eval.bipIso_natural f g), Length.rk_map]

lemma loss_bip (f : Mor W X) (g : Mor Y Z) :
    c.loss (bip.map f g) = c.loss f + c.loss g := by
  rw [loss, loss, loss, m.rank_bip, m.cost_bip, add_sub_add_comm]

lemma loss_lift {f : Mor X Y} {g : Mor X Z} {p : Mor Y W} {q : Mor Z W}
    (h : g ≫ₐ q = f ≫ₐ p) :
    c.loss f - c.loss q ≤ c.loss (bip.lift f g) := by
  have s : bip.lift f g ≫ₐ bip.map (aid Y) q = f ≫ₐ bip.lift (aid Y) p :=
    bip.ext_in (by simp) (by simp [h])
  have k := m.cost_seq (bip.lift f g) (bip.map (aid Y) q)
  rw [s, m.loss_bip, m.loss_aid, zero_add] at k
  have b := k.trans (m.cost_seq_l ..)
  unfold loss at b ⊢
  linarith only [b]

lemma loss_desc {f : Mor Y Z} {g : Mor X Z} {p : Mor W Y} {q : Mor W X}
    (h : q ≫ₐ g = p ≫ₐ f) :
    c.loss f + c.cost q ≤ c.loss (bip.desc f g) := by
  have s : bip.map (aid Y) q ≫ₐ bip.desc f g = bip.desc (aid Y) p ≫ₐ f :=
    bip.ext_out (by simp) (by simp [h])
  have k := m.cost_seq (bip.map (aid Y) q) (bip.desc f g)
  rw [s, m.cost_bip, m.cost_aid] at k
  rw [loss]
  linarith only [k.trans (m.cost_seq_r ..)]

lemma derivative {d : Mor W X} {d' : Mor Y Z}
    {u₀ u₁ : Mor W Y} {v₀ v₁ : Mor X Z}
    (h₀ : u₀ ≫ₐ d' = d ≫ₐ v₀)
    (h₁ : u₁ ≫ₐ d' = d ≫ₐ v₁) :
    let g := bip.fst ≫ₐ u₀ - bip.snd ≫ₐ u₁
    c.loss d - c.loss (bip.lift (bip.map d d) g)
      ≤ c.loss (bip.desc d' v₀) - c.rank W := by
  have h : (bip.fst ≫ₐ u₀ - bip.snd ≫ₐ u₁) ≫ₐ d' =
      bip.map d d ≫ₐ (bip.fst ≫ₐ v₀ - bip.snd ≫ₐ v₁) := by
    simp [Mor.seq_sub, Mor.sub_seq, h₀, h₁]
  have a := m.loss_lift h
  have b := m.loss_desc h₀.symm
  rw [m.loss_bip] at a
  dsimp only
  linarith only [a, b, show c.loss d = c.rank W - c.cost d from rfl]

lemma frobenius (f : Mor W X) (g : Mor X Y) (h : Mor Y Z) :
    c.cost (f ≫ₐ g) + c.cost (g ≫ₐ h) ≤ c.cost g + c.cost (f ≫ₐ g ≫ₐ h) := by
  obtain ⟨r⟩ := m.reads
  simp only [r.cost, AF.map_seq, ← Mor.seq_assoc]
  let F := r.eval.map f
  let G := r.eval.map g
  let H := r.eval.map h
  change r.ℓ.rk (F ≫ₐ G) + r.ℓ.rk (G ≫ₐ H) ≤ r.ℓ.rk G + r.ℓ.rk ((F ≫ₐ G) ≫ₐ H)
  have : r.ℓ.sb ((F ≫ₐ G).range ⊓ H.ker) ≤ r.ℓ.sb (G.range ⊓ H.ker) :=
    r.ℓ.sb_mono (inf_le_inf_right _ (F.range_seq_le G))
  linarith only [this, r.ℓ.rk_seq_add G H, r.ℓ.rk_seq_add (F ≫ₐ G) H]

lemma lift_ge {f : Mor X Y} (g : Mor X Z) {p : Mor W X} (h : p ≫ₐ f = 0) :
    c.cost f + c.cost (p ≫ₐ g) ≤ c.cost (bip.lift f g) := by
  have i := m.frobenius p (bip.lift f g) bip.fst
  rw [bip.lift_fst, h, m.cost_zero, add_zero, add_comm] at i
  have b := m.cost_seq_l (p ≫ₐ bip.lift f g) bip.snd
  rw [Mor.seq_assoc, bip.lift_snd] at b
  exact (add_le_add le_rfl b).trans i

/-- Test a coupled kernel by an older one.

The input kernel for `t` has columns copied via `r`. These copied
columns must solve both the primary problem (`f`) and the
residual constraints (`g`). We can insert old columns into solutions
of the primary problem via `p`, with a carrier. On inserted columns,
the residual maps read the old constraints (`d`) up to `q`.
-/
lemma coupled {K E L : N}
    {t : Mor U V} {r : Mor U X} {f : Mor X Y} {g : Mor X Z}
    (hf : ∃ a, r ≫ₐ f = t ≫ₐ a)
    (hg : ∃ b, r ≫ₐ g = t ≫ₐ b)
    {p : Mor (W ⊗ₒ E) (X ⊗ₒ L)} {d : Mor W K} {q : Mor (K ⊗ₒ E) (Z ⊗ₒ L)}
    (e : c.rank E = 1) (l : c.rank L = 1)
    (hp : p ≫ₐ f ▷ₐ L = 0)
    (hq : p ≫ₐ g ▷ₐ L = d ▷ₐ E ≫ₐ q) :
    c.loss t ≤ c.loss d + (c.loss f - c.rank W) + c.loss q + c.loss r := by
  have ht : c.loss t ≤ c.loss (bip.lift f g) + c.loss r := by
    obtain ⟨a,h₁⟩ := hf
    obtain ⟨b,h₂⟩ := hg
    apply m.loss_square (b := bip.lift a b)
    rw [bip.seq_lift, bip.seq_lift, h₁,h₂]

  have a := m.frobenius p ((bip.lift f g) ▷ₐ L) (bip.fst ▷ₐ L)
  rw [← wr_seq, bip.lift_fst, hp, m.cost_wr, m.cost_wr, l, mul_one, mul_one, m.cost_zero] at a
  have b := m.cost_seq_l (p ≫ₐ (bip.lift f g) ▷ₐ L) (bip.snd ▷ₐ L)
  rw [Mor.seq_assoc, ← wr_seq, bip.lift_snd, hq] at b
  have c₀ := m.cost_seq (d ▷ₐ E) q
  rw [m.cost_wr, e, mul_one] at c₀
  unfold loss at ht c₀ ⊢
  linarith only [a,b,c₀,ht]

end OAI.NumberTheory.Langlands.LatticeModifications.Supply.Cost.Meter
