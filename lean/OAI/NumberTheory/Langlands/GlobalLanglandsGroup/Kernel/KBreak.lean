module

public import OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel.KSimple
public import OAI.NumberTheory.Langlands.FRep.SwanDefs
import OAI.NumberTheory.Langlands.URep.URepBasic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Last break

We work with suprema; attainment not needed. Define "locked": the break is
already detected on intersection with the kernel. Such breaks can be
transported exactly to any extension by Herbrand; and the kernel also protects
the lower bound against any twist by an ordinary character.
-/

set_option autoImplicit false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel

open URep URep.Class WeilDegree UpperRam

variable {W : Type} [Group W] [TopologicalSpace W] [WeilDegree W] [UpperRam W]

/-- Last break, truncated below at zero. -/
def last (x : Class W) : ℝ := sSup (insert 0 {r : ℝ | ¬ Kills x (ram r)})

lemma bounded_last (x : Class W) : BddAbove (insert 0 {r : ℝ | ¬ Kills x (ram r)}) := by
  apply BddAbove.insert
  have h := eventually_ram_subset W (s := {g | ‖x.dim - x.char g‖ < 1/2})
    ((isOpen_lt (continuous_const.sub x.continuous_char).norm continuous_const).mem_nhds (by simp))
  obtain ⟨r,hr⟩ := h.exists
  have : CompactSpace (ram (W := W) r) := isCompact_iff_compactSpace.mp (compact_ram ..)
  have hk : Kills x (ram r) := kills_small _ fun _ hg => le_of_lt (hr hg)
  exact ⟨r, fun s hs => le_of_not_gt (fun e => hs (hk.mono (antitone e.le)))⟩

lemma last_nonneg (x : Class W) : 0 ≤ last x :=
  le_csSup (bounded_last x) (Set.mem_insert _ _)

variable {x : Class W}

lemma kills_high {r : ℝ} (hr : last x < r) : Kills x (ram r) :=
  by_contra fun hn => hr.not_ge (le_csSup (bounded_last x) (Or.inr hn))

lemma not_kills_low {r : ℝ} (hr : 0 < r) (h : r < last x) : ¬ Kills x (ram r) := by
  intro hk
  apply h.not_ge
  apply csSup_le (Set.insert_nonempty ..)
  rintro s (rfl|hs)
  · exact hr.le
  · exact le_of_not_gt fun e => hs (hk.mono (antitone e.le))

/-- Would-be conductor on a kernel-detecting irreducible (then no inertia
invariants). -/
def charge (x : Class W) : ℝ := x.dim + x.rep.swan

open _root_.MeasureTheory Filter

lemma swan_simple (hx : x.Simple) : x.rep.swan = last x * x.dim := by
  unfold FRep.swan
  let t := last x
  have ht : 0 ≤ t := last_nonneg x
  calc
    _ = ∫ r in Set.Ioi (0 : ℝ), (Set.Iio t).indicator (fun _ => (x.dim : ℝ)) r := by
      apply setIntegral_congr_ae measurableSet_Ioi
      filter_upwards [measureTheory_not_last t] with r hr
      intro hpos
      rw [FRep.ramCodim, x.urep.dim_rep]
      rcases lt_or_gt_of_ne hr with h|h
      · have h0 : x.rep.fixedDim (ram r) = 0 :=
          by_contra fun he => not_kills_low hpos h (kills_of_pos _ hx (Nat.pos_of_ne_zero he))
        rw [Set.indicator_of_mem (show r ∈ Set.Iio t from h), h0, Nat.cast_zero, sub_zero]
      · rw [Set.indicator_of_notMem (show r ∉ Set.Iio t from h.asymm),
          (kills_iff_fixedDim ..).mp (kills_high h), sub_self]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio, Set.Ioi_inter_Iio, setIntegral_const,
        Real.volume_real_Ioo, sub_zero, max_eq_left ht, smul_eq_mul]
where
  measureTheory_not_last (t : ℝ) : ∀ᵐ r ∂volume, r ≠ t := by simp [ae_iff]

lemma charge_simple (hx : x.Simple) : charge x = (1 + last x) * x.dim := by
  rw [charge, swan_simple hx, add_mul, one_mul]

variable {p : PlaceData}

structure Locked (p : PlaceData) (x : Class p.W) (t : ℝ) : Prop where
  nonneg : 0 ≤ t
  detects : ¬ Kills x p.N
  hi (r : ℝ) : t < r → Kills x (ram r)
  lo (r : ℝ) : 0 < r → r < t → ¬ Kills x (p.N ⊓ ram r)

variable {X Y : Class p.W} {t : ℝ}

lemma Locked.lower (L : Locked p X t)
    (e : ∀ g ∈ p.N, Y.char g = X.char g) : ¬ Kills Y p.N ∧ t ≤ last Y := by
  have d : (Y.dim : ℂ) = X.dim := by
    rw [← char_one_group, ← char_one_group, e _ p.N.one_mem]
  constructor
  · intro hk
    apply L.detects
    intro g hg
    rw [← e g hg, hk g hg, d]
  · by_contra! ht
    obtain ⟨r,h1,h2⟩ := exists_between ht
    apply L.lo _ (lt_of_le_of_lt (last_nonneg _) h1) h2
    intro g hg
    rw [← e g hg.1, kills_high h1 g hg.2, d]


lemma Locked.last_eq (L : Locked p X t) : last X = t := by
  apply le_antisymm _ (L.lower (Y := X) (fun _ _ => rfl)).2
  by_contra! h
  obtain ⟨r,h1,h2⟩ := exists_between h
  exact not_kills_low (lt_of_le_of_lt L.nonneg h1) h2 (L.hi _ h1)

lemma Locked.transport (L : Locked p X t)
    {q : PlaceData} (f : q.W →ₜ* p.W) (hf : q.N.map f = p.N)
    (s : ℝ) (hs : 0 ≤ s) (φ : ℝ → ℝ) (hφ : StrictMonoOn φ (Set.Ici 0)) (hφ0 : φ 0 = 0)
    (he : φ s = t) (hm : ∀ r, 0 < r → ram r = (ram (φ r)).comap f.toMonoidHom) :
    Locked q (X.comp f) s where
  nonneg := hs
  detects := by rw [kills_comp, hf]; exact L.detects
  hi r hr := by
    have hp := lt_of_le_of_lt hs hr
    have h : t < φ r := he ▸ hφ hs hp.le hr
    intro g hg
    rw [hm _ hp] at hg
    rw [char_comp, dim_comp]
    exact L.hi _ h _ hg
  lo r hp hr hk := by
    have h : φ r < t := he ▸ hφ hp.le hs hr
    apply L.lo _ (by rw [← hφ0]; exact hφ Set.self_mem_Ici hp.le hp) h
    rintro g ⟨hg,hr⟩
    rw [← hf] at hg
    obtain ⟨u,hu,rfl⟩ := hg
    change X.char (f u) = _
    rw [← char_comp, ← dim_comp X f]
    apply hk
    rw [hm _ hp]
    exact ⟨hu,hr⟩

lemma Locked.part (L : Locked p X t) :
    ∃ y : Class p.W, y.Simple ∧ Part y X ∧ Locked p y t := by
  let s := {r | r = (0 : ℝ) ∨ 0 < r ∧ r < t}
  have e0 : p.N ⊓ ram 0 = p.N := by rw [ram_zero, inf_eq_left.mpr p.inertia]
  have hn : ∀ r ∈ s, ¬ Kills X (p.N ⊓ ram r) := by
    rintro r (rfl|⟨hp,hr⟩)
    · rw [e0]; exact L.detects
    · exact L.lo _ hp hr
  let a := {y : Class p.W | y.Simple ∧ Part y X}
  suffices ∃ y ∈ a, ∀ r ∈ s, ¬ Kills y (p.N ⊓ ram r) by
    obtain ⟨y,⟨hy,hp⟩,h⟩ := this
    exact ⟨y,hy,hp,L.nonneg, e0 ▸ h 0 (.inl rfl),
      fun r hr => hp.kills (L.hi _ hr), fun r hr rt => h r (.inr ⟨hr,rt⟩)⟩
  by_contra! hb
  choose f hf using hb
  let b := insert 0 (Set.range (fun y : a => f y.val y.prop))
  have : Finite a := (finite_part X).to_subtype
  have hf' (y : a) : f y.val y.prop ∈ b := Or.inr ⟨y,rfl⟩
  have hs : b ⊆ s := by
    rintro r (rfl|⟨y,rfl⟩)
    · exact Or.inl rfl
    exact (hf _ y.prop).1
  have bf : b.Finite := (Set.finite_range _).insert _
  obtain ⟨r,hr,hm⟩ := bf.exists_maximal (Set.insert_nonempty ..)
  apply hn r (hs hr)
  apply kills_of_parts
  intro y hy hp
  apply (hf y ⟨hy,hp⟩).2.mono
  apply inf_le_inf_left _ (antitone _)
  exact le_of_not_gt fun ht => ht.not_ge (hm (hf' ⟨y,hy,hp⟩) ht.le)

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup.Kernel
