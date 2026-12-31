module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Wild
public import OAI.NumberTheory.Langlands.PhaseData.PhaseRel
public import OAI.NumberTheory.Langlands.PhaseData.RegularDefs
import OAI.NumberTheory.Langlands.WinBasic
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.BandMeasure
import OAI.NumberTheory.Langlands.WeightMonodromy.Restr.Stack.StackCore

/-!
# Deficit from splitting a wild stack into labels

In a jet object for a stack, estimate the codimension of the join of jets for
single labels by summing cross-contact costs over an ultrametric tree.
From binary to global in P7 (rational-effectivity §9).
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Restr

open scoped Ac
open Real (exp)

variable {V A G : Type} {P : PhaseData G}

namespace Stack

variable {X Y Z : Stack G} {c : ℝ}

/-- Split a stack with more than one label. -/
theorem exists_split (hu : P.Ultrametric)
    (hn : 1 < X.labels.card) :
    ∃ c Y Z, X.Split P c Y Z := by
  classical
  obtain ⟨g, hg, h, hh, ne⟩ := Finset.one_lt_card.mp hn
  obtain ⟨⟨a, b⟩, hab, hmin⟩ := X.labels.offDiag.exists_min_image
    (fun z => P.contact z.1 z.2) ⟨(g, h), Finset.mem_offDiag.mpr ⟨hg, hh, ne⟩⟩
  obtain ⟨ha, hb, hab⟩ : a ∈ X.labels ∧ b ∈ X.labels ∧ a ≠ b :=
    Finset.mem_offDiag.mp hab
  let c := P.contact a b
  let s k := a = k ∨ c < P.contact a k
  refine ⟨c, ⟨X.l, X.r, X.labels.filter s⟩, ⟨X.l, X.r, X.labels.filter (¬s ·)⟩, ?_⟩
  refine ⟨⟨rfl, rfl, Finset.filter_subset _ _⟩, ⟨rfl, rfl, Finset.filter_subset _ _⟩, ?_, ?_,
    ⟨a, Finset.mem_filter.mpr ⟨ha, .inl rfl⟩⟩,
    ⟨b, Finset.mem_filter.mpr ⟨hb, not_or.mpr ⟨hab, not_lt.mpr le_rfl⟩⟩⟩, ?_⟩
  · exact Finset.disjoint_filter_filter_not ..
  · intro k hk
    by_cases sk : s k
    · exact .inl (Finset.mem_filter.mpr ⟨hk, sk⟩)
    · exact .inr (Finset.mem_filter.mpr ⟨hk, sk⟩)
  · intro k hk j hj
    obtain ⟨hk', sk⟩ := Finset.mem_filter.mp hk
    obtain ⟨hj', nsj⟩ := Finset.mem_filter.mp hj
    have nkj : k ≠ j := fun e => nsj (e ▸ sk)
    refine le_antisymm ?_ (hmin (k, j) (Finset.mem_offDiag.mpr ⟨hk', hj', nkj⟩))
    obtain rfl | hka := sk
    · exact le_of_not_gt fun h => nsj (.inr h)
    refine le_of_not_gt fun high => nsj (.inr ?_)
    exact (lt_min hka high).trans_le (hu (fun eq => nsj (.inl eq)))

open Classical

variable {a : ℝ}

@[expose] def pairSum (X : Stack G) (P : PhaseData G) : ℝ :=
  ∑ g ∈ X.labels, ∑ k ∈ X.labels, P.contact g k

theorem Split.pairSum_eq (h : X.Split P c Y Z) (hv : P.Valid) :
    X.pairSum P = Y.pairSum P + Z.pairSum P + 2 * (Y.card * (Z.card * c)) := by
  have h1 : ∑ g ∈ Y.labels, ∑ k ∈ Z.labels, P.contact g k = Y.card * (Z.card * c) := by
    calc
      _ = ∑ _g ∈ Y.labels, ∑ _k ∈ Z.labels, c :=
        Finset.sum_congr rfl fun g hg =>
          Finset.sum_congr rfl fun k hk => h.contact hg hk
      _ = _ := by simp [Stack.card]
  have h2 : ∑ g ∈ Z.labels, ∑ k ∈ Y.labels, P.contact g k = Y.card * (Z.card * c) := by
    rw [Finset.sum_comm, ← h1]
    exact Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun k _ => hv.contact_symm ..
  simp only [pairSum, labels_union h, Finset.sum_union h.disjoint, Finset.sum_add_distrib, h1, h2]
  ring


theorem pairSum_le {b : ℝ} (h : P.ContactLE X.labels b) : X.pairSum P ≤ X.card * b := by
  refine (Finset.sum_le_sum h).trans_eq ?_
  simp [card]

/-- Total splitting cost, summing over unordered pairs of labels. -/
@[expose] def loss (X : Stack G) (P : PhaseData G) (n w : ℝ) : ℝ :=
  n * (w * ((X.r - X.l) / Nat.card G)) * w * (X.pairSum P / 2) * exp X.r

theorem Split.loss_eq (s : X.Split P c Y Z) (h : X.Valid P a) (hv : P.Valid) (n w : ℝ) :
    X.loss P n w = Y.loss P n w + Z.loss P n w +
      n * mass w Y.band * Z.total w * c * exp X.r := by
  simp only [loss, s.pairSum_eq hv, Stack.total, mass, (s.valid_left h).mass, s.left.l,
    s.left.r, s.right.l, s.right.r]
  ring

theorem loss_le (h : X.Valid P a) (hv : P.Valid)
    {b n w : ℝ} (hb : P.ContactLE X.labels b) (hn : 0 ≤ n) (hw : 0 ≤ w) :
    X.loss P n w ≤ n * mass w X.band * w * b * exp X.r := by
  have ll : 0 ≤ X.r - X.l := sub_nonneg.mpr h.lt.le
  have l0 : 0 ≤ X.pairSum P :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hv.contact_nonneg ..
  unfold loss
  have l1 := (half_le_self l0).trans (pairSum_le hb)
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l1 ?_)
      (Real.exp_pos _).le).trans_eq ?_
  · positivity
  · rw [mass, h.mass]
    ring

theorem Split.mass_splits (s : X.Split P c Y Z) (h : X.Valid P a) (w : ℝ) :
    mass w X.band = mass w Y.band + mass w Z.band := by
  simp only [mass, h.mass, (s.valid_left h).mass, (s.valid_right h).mass, s.left.l,
    s.left.r, s.right.l, s.right.r, s.card]
  ring

end Stack

namespace PlaceDiagram

variable {C : Ac} [Abel C] [Measured C] [Fintype A]
variable {p : PlaceDiagram C A G} {W : World V A G} {v : V} {X Y Z : Stack G}
variable {n w r l t : ℝ}

theorem Basic.push_group (hb : p.Basic W v n) (hw : 0 ≤ w) (h : W.Short X.band)
    (hY : X.Sub Y) (hZ : Y.Sub Z) (r l t : ℝ) :
    ((p.send r w Y.band r w X.band).seg l t).push (p.group r w Y l t Z) =
      p.group r w X l t Z := by
  rw [group, ← Mor.range_seq, ← Mor.seg_seq,
    hb.send_trans le_rfl le_rfl hw le_rfl le_rfl hZ.band_le hY.band_le h]
  rfl

private def ContainsSingle (B : Sb (p.jet r w X.band l t)) : Prop :=
  ∀ g ∈ X.labels, p.group r w X l t ⟨X.l, X.r, {g}⟩ ≤ B

private theorem step (hb : p.Basic W v n) (hw : 0 ≤ w) (h : W.Short X.band)
    (B : Sb (p.jet r w X.band l t)) (hB : ContainsSingle B)
    (e : X.Sub Y) {m : ℝ}
    (ih : ∀ S : Sb (p.jet r w Y.band l t), ContainsSingle S →
      n * (t - l) * mass w Y.band - (len C).sb S ≤ m) :
    n * (t - l) * mass w Y.band - (len C).sb (B ⊓ p.group r w X l t Y) ≤ m := by
  specialize ih (((p.send r w Y.band r w X.band).seg l t).pull B)
  rw [(len C).sb_pull, (hb.send_mono r hw le_rfl e.band_le h l t).ker,
    Length.sb_bot, add_zero] at ih
  apply ih
  intro g hg
  have sg : Y.Sub ⟨Y.l, Y.r, {g}⟩ := ⟨rfl, rfl, Finset.singleton_subset_iff.mpr hg⟩
  rw [← Mor.push_le_iff, hb.push_group hw h e sg, e.l, e.r]
  exact hB g (e.labels hg)

private theorem two {U : C} (B D E : Sb U) :
    (len C).sb (B ⊓ D) + (len C).sb (B ⊓ E) ≤
      (len C).sb B + (len C).sb (D ⊓ E) := by
  rw [← (len C).modular]
  exact add_le_add
    ((len C).sb_mono (sup_le inf_le_left inf_le_left))
    ((len C).sb_mono (inf_le_inf inf_le_right inf_le_right))

theorem Wild.deficit_loss (wd : p.Wild W v P n) (hb : p.Basic W v n)
    (hv : P.Valid) (hu : P.Ultrametric)
    (hw : 0 ≤ w) (h : X.Valid P W.span) (hlt : l ≤ t)
    (B : Sb (p.jet r w X.band l t))
    (hB : ∀ g ∈ X.labels, p.group r w X l t ⟨X.l, X.r, {g}⟩ ≤ B) :
    n * (t - l) * mass w X.band - (len C).sb B ≤ X.loss P n w := by
  induction hc : X.labels.card using Nat.strong_induction_on generalizing X with
  | h k ih =>
    subst k
    rcases (show 1 ≤ X.labels.card from Finset.card_pos.mpr h.labels).eq_or_lt with lo|lo
    · obtain ⟨g, hg⟩ := Finset.card_eq_one.mp lo.symm
      specialize hB g (by simp [hg])
      rw [← hg, show (⟨X.l, X.r, X.labels⟩ : Stack G) = X from rfl, group,
        hb.send_self r hw h.span_le, Mor.seg_aid, Mor.range_aid] at hB
      rw [top_le_iff.mp hB, Length.sb_top, (hb.jet r hw h.span_le).len hlt]
      simp [Stack.loss, Stack.pairSum, hg, hv.contact_self]
      exact le_of_eq (by ring)
    obtain ⟨c, Y, Z, s⟩ := Stack.exists_split hu lo
    have hy := s.valid_left h
    have hz := s.valid_right h
    have ky : Y.labels.card < X.labels.card := by
      have : Y.card < X.card := by rw [s.card]; exact lt_add_of_pos_right _ hz.card_pos
      exact_mod_cast (show (Y.labels.card : ℝ) < X.labels.card from this)
    have kz : Z.labels.card < X.labels.card := by
      have : Z.card < X.card := by rw [s.card]; exact lt_add_of_pos_left _ hy.card_pos
      exact_mod_cast (show (Z.labels.card : ℝ) < X.labels.card from this)
    have ly := step hb hw h.span_le B hB s.left
      (fun S hS => ih _ ky hy S hS rfl)
    have lz := step hb hw h.span_le B hB s.right
      (fun S hS => ih _ kz hz S hS rfl)
    rw [s.loss_eq h hv, s.mass_splits h, mul_add]
    linarith only [ly, lz, wd.defect r hw h s hlt,
      two B (p.group r w X l t Y) (p.group r w X l t Z)]

theorem Wild.deficit (wd : p.Wild W v P n) (hb : p.Basic W v n)
    (hv : P.Valid) (hu : P.Ultrametric) (hn : 0 ≤ n)
    (hw : 0 ≤ w) (h : X.Valid P W.span) (hlt : l ≤ t)
    {b : ℝ} (hc : P.ContactLE X.labels b)
    (B : Sb (p.jet r w X.band l t))
    (hB : ∀ g ∈ X.labels, p.group r w X l t ⟨X.l, X.r, {g}⟩ ≤ B) :
    n * (t - l) * mass w X.band - (len C).sb B ≤
      n * mass w X.band * w * b * exp X.r :=
  (wd.deficit_loss hb hv hu hw h hlt B hB).trans (Stack.loss_le h hv hc hn hw)


/-! ## Single-label splitting on a tilted layer -/

namespace TiltLaw

open Classical
open Finset

/-- Join-additivity over an independent family, relative to a common base. -/
private theorem sb_join {U : C} {ι : Type} (s : Finset ι) (S : Sb U) (A : ι → Sb U)
    (ind : ∀ g ∈ s, ∀ t ⊆ s, g ∉ t → (S ⊔ A g) ⊓ (S ⊔ t.sup A) ≤ S) :
    (len C).sb (S ⊔ s.sup A) - (len C).sb S =
      ∑ g ∈ s, ((len C).sb (A g) - (len C).sb (S ⊓ A g)) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert g t hg ih =>
    specialize ih (fun g' hg' u hu => ind g' (mem_insert_of_mem hg') u
      (hu.trans (subset_insert ..)))
    have eq := (ind g (mem_insert_self ..) t (subset_insert ..) hg).antisymm
      (le_inf le_sup_left le_sup_left)
    have m := (len C).modular (S ⊔ A g) (S ⊔ t.sup A)
    rw [eq, sup_sup_sup_comm, sup_idem] at m
    rw [sup_insert, sum_insert hg, ← ih]
    linarith only [m, (len C).modular S (A g)]

/-- On a tilted layer with purely tame contacts, the intersections
of label groups with the top of the layer span it modulo its base. -/
theorem span {z : ℝ → Sb (p.jet r w X.band l t)} (tilt : p.TiltLaw P n r w X l t z)
    (hb : p.Basic W v n) (hw : 0 ≤ w) (h : X.Valid P W.span)
    (ct : ∀ g ∈ X.labels, ∀ k ∈ X.labels, g ≠ k → P.contact g k = P.L / P.e)
    {d d' : ℝ} (lo : l ≤ d) (inc : d ≤ d') (hi : d' + X.alt P w X.r ≤ t)
    (B : Sb (p.jet r w X.band l t)) (base : z d ≤ B)
    (single : ∀ g ∈ X.labels, z d' ⊓ p.group r w X l t ⟨X.l, X.r, {g}⟩ ≤ B) :
    z d' ≤ B := by
  have mono := tilt.mono lo inc hi
  let Y g : Stack G := ⟨X.l, X.r, {g}⟩
  have ys g (hg : g ∈ X.labels) : X.Sub (Y g) := ⟨rfl, rfl, singleton_subset_iff.mpr hg⟩
  let A g := z d' ⊓ p.group r w X l t (Y g)
  suffices z d ⊔ X.labels.sup A = z d' by
    rw [← this]; exact sup_le base (Finset.sup_le single)
  refine (len_faithful C).sb_eq (sup_le mono (Finset.sup_le (fun _ _ => inf_le_left))) ?_
  apply sub_left_inj (a := (len C).sb (z d)) |>.mp
  rw [sb_join]
  · have term g (hg : g ∈ X.labels) :
        (len C).sb (A g) - (len C).sb (z d ⊓ A g) =
          n * (d' - d) * (w * ((X.r - X.l) / Nat.card G)) := by
      have yg : (Y g).Valid P W.span := ⟨h.lt, h.short, singleton_nonempty _,
        fun _ hg₁ _ hg₂ => h.row ((ys g hg).labels hg₁) ((ys g hg).labels hg₂)⟩
      rw [show A g = _ from rfl, ← inf_assoc, inf_eq_left.mpr mono,
        tilt.len_group lo inc hi (ys g hg), mass, yg.mass]
      simp [Y, Stack.card]
    rw [sum_congr rfl term, sum_const, nsmul_eq_mul]
    have tot := tilt.len_group lo inc hi (Y := X) ⟨rfl, rfl, le_rfl⟩
    rw [group, hb.send_self r hw h.span_le, Mor.seg_aid, Mor.range_aid, inf_top_eq, inf_top_eq,
      mass, h.mass, Stack.card] at tot
    rw [tot]
    ring
  · intro g hg u sub ne
    rcases u.eq_empty_or_nonempty with rfl | ⟨k, hk⟩
    · simp
    let Z : Stack G := ⟨X.l, X.r, X.labels.erase g⟩
    have nh j (hj : j ∈ u) : j ∈ Z.labels :=
      mem_erase.mpr ⟨fun e => ne (e ▸ hj), sub hj⟩
    have split : X.Split P (P.L / P.e) (Y g) Z := by
      refine ⟨ys g hg, ⟨rfl, rfl, erase_subset ..⟩, ?_, ?_, singleton_nonempty _, ⟨k, nh k hk⟩, ?_⟩
      · exact disjoint_singleton_left.mpr (notMem_erase _ _)
      · intro i hi
        by_cases e : i = g
        · exact .inl (mem_singleton.mpr e)
        · exact .inr (mem_erase.mpr ⟨e, hi⟩)
      · intro i hi j hj
        obtain rfl := mem_singleton.mp hi
        exact ct _ hg _ (mem_erase.mp hj).2 (mem_erase.mp hj).1.symm
    refine le_trans (inf_le_inf (sup_le_sup_left inf_le_right _) (sup_le_sup_left ?_ _))
      (tilt.split lo (by linarith) split).le
    refine Finset.sup_le (fun j hj => inf_le_right.trans ?_)
    have sub' : Z.Sub (Y j) := ⟨rfl, rfl, singleton_subset_iff.mpr (nh j hj)⟩
    rw [← hb.push_group hw h.span_le split.right sub']
    exact Mor.push_le_range ..

end TiltLaw
end PlaceDiagram
end OAI.NumberTheory.Langlands.WeightMonodromy.Restr
