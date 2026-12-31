module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Patch
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove.Stable

import Mathlib.Topology.Compactification.StoneCech

/-!
# Measured patch sampling interface

Averages on patch tiles for payoffs on grades, with local comparison against
possible refinements.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove

variable {R G : Type} [CommRing R] (S : Grove R G) (rt : G)

/-- Grades supporting an element. -/
def supp (x : R) : Set G := {g | x ∉ S.ann g}

/-- A patch sampling the grades. -/
structure Sample where
  P : Patch R
  read : P.Tile → S.Trial rt
  mass (s) : (read s).val 1 = P.mass s
  glue {s l r} : Split s l r → ∀ {p}, S.Valid rt p →
    (read s).val p = (read l).val p + (read r).val p
  ac {p} : S.Valid rt p → ∀ ε, 0 < ε → ∃ δ, 0 < δ ∧
    ∀ s, P.mass s ≤ δ → |(read s).val p| ≤ ε
  compare {p q} : S.Cost rt p → S.Valid rt q →
    ∀ s b (E : Finset R), s ≤ P.D b → (∀ e ∈ E, s ≤ (P.D e)ᶜ) →
      (∀ g ∈ S.supp b, S.Reach rt g → (∀ e ∈ E, e ∈ S.ann g) →
        ∀ ε, 0 < ε → ∃ w : S.Wallet g, w.eval ((S.supp b).indicator p) ≤ q g + ε) →
      (read s).val p ≤ (read s).val q

namespace Sample

variable {S rt} (m : S.Sample rt) {p : G → ℝ}

lemma const (s c) : (m.read s).val (fun _ => c) = c * m.P.mass s := by
  rw [Trial.const,m.mass]

lemma bot (h : S.Valid rt p) : (m.read ⊥).val p = 0 := by
  simpa using m.glue (s := ⊥) (l := ⊥) (r := ⊥) ⟨disjoint_bot_left, sup_idem _⟩ h

lemma mono (h : S.Valid rt p) (hn : ∀ ⦃g⦄, S.Reach rt g → 0 ≤ p g)
    {s t} (hle : s ≤ t) : (m.read s).val p ≤ (m.read t).val p := by
  rw [m.glue (split_cut hle) h]
  exact le_add_of_nonneg_right ((m.read _).nonneg h hn)

lemma mass_D (x : R) : m.P.mass (m.P.D x) ≤ S.size rt x := by
  let s := m.P.D x
  rw [← m.mass]
  apply le_trans _ ((m.read s).bound (cost_size x))
  apply m.compare .one (cost_size x).valid _ x ∅ le_rfl (by simp)
  intro g _ _ _ ε he
  refine ⟨S.fork g x (S.here _) (S.here _), ?_⟩
  apply le_add_of_le_of_nonneg _ he.le
  rw [fork_eval, here_eval, here_eval]
  apply le_trans (b := S.mix g x 0 1) _ (by simp [mix])
  apply S.mix_mono
  · intro hk
    rw [Set.indicator_of_notMem]
    exact not_not.mpr (S.ker_mem hk)
  · intro _
    by_cases h : S.quot g x ∈ S.supp x <;> simp [h]

end Sample
end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove
end
end

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove

open TopologicalSpace Filter

variable {R G : Type} [CommRing R] {S : Grove R G} {rt : G} {p : G → ℝ}

namespace Trial

variable (x : S.Trial rt)

def μ (a) := (x.mask a).val 1

lemma μ_nonneg (a) : 0 ≤ x.μ a := (x.mask a).nonneg .one (fun _ _ => zero_le_one)

lemma μ_diff {a b} (h : a ⊆ b) : x.μ (b \ a) + x.μ a = x.μ b := by
  rw [μ,μ,← x.mask_union .one Set.disjoint_sdiff_left, Set.sdiff_union_of_subset h]
  rfl

lemma μ_mono : Monotone x.μ := by
  intro a b h
  rw [← x.μ_diff h]
  exact le_add_of_nonneg_left (x.μ_nonneg _)

lemma μ_empty : x.μ ∅ = 0 := by
  simpa using x.μ_diff (Set.empty_subset ∅)

lemma μ_union (a b) : x.μ (a ∪ b) ≤ x.μ a + x.μ b := by
  rw [← x.μ_diff Set.subset_union_right]
  exact add_le_add (x.μ_mono (fun g hg => hg.1.resolve_right hg.2)) le_rfl

def conull : Filter G where
  sets := {a | x.μ aᶜ ≤ 0}
  univ_sets := by simp [μ_empty]
  sets_of_superset ha h := (x.μ_mono (compl_le_compl h)).trans ha
  inter_sets {a b} ha hb := by
    change x.μ (a ∩ b)ᶜ ≤ 0
    rw [Set.compl_inter]
    exact (x.μ_union _ _).trans (add_nonpos ha hb)

def space : Set (Ultrafilter G) := {l | l.toFilter ≤ x.conull}

lemma mem_iff_all {a} : a ∈ x.conull ↔ ∀ l : x.space, a ∈ l.val := by
  rw [mem_iff_ultrafilter]
  exact ⟨fun h g => h _ g.property, fun h g hg => h ⟨g,hg⟩⟩

instance : CompactSpace x.space := by
  apply isCompact_iff_compactSpace.mp
  apply IsClosed.isCompact
  have h : x.space = ⋂ a ∈ x.conull, {l | a ∈ l} := by
    ext
    simp only [space, Set.mem_ofPred_eq, Set.mem_iInter]
    exact ⟨fun h _ ha => h ha, fun h _ ha => h _ ha⟩
  rw [h]
  exact isClosed_iInter (fun _ => isClosed_iInter (fun _ => ultrafilter_isClosed_basic _))

def box (a : Set G) : Clopens x.space :=
  ⟨{l | a ∈ l.val}, (show IsClopen {l : Ultrafilter G | a ∈ l}
    from ⟨ultrafilter_isClosed_basic _, ultrafilter_isOpen_basic _⟩).preimage continuous_subtype_val⟩

lemma mem_box (l) (a) : l ∈ x.box a ↔ a ∈ l.val := .rfl

@[simp] lemma box_empty : x.box ∅ = ⊥ := SetLike.ext fun l => by
  rw [mem_box]; exact iff_false_intro (Filter.empty_notMem (f := l.val.toFilter))

@[simp] lemma box_univ : x.box Set.univ = ⊤ := SetLike.ext fun l => by
  rw [mem_box]; exact iff_true_intro univ_mem

lemma box_union (a b) : x.box (a ∪ b) = x.box a ⊔ x.box b := SetLike.ext fun _ =>
  Ultrafilter.union_mem_iff

lemma box_inter (a b) : x.box (a ∩ b) = x.box a ⊓ x.box b := SetLike.ext fun _ =>
  inter_mem_iff

lemma box_compl (a) : x.box aᶜ = (x.box a)ᶜ := SetLike.ext fun _ =>
  Ultrafilter.compl_mem_iff_notMem

lemma box_null (a) : x.box a = ⊥ ↔ x.μ a = 0 := by
  rw [← compl_inj_iff, compl_bot, ← x.box_compl, eq_top_iff]
  have h : (⊤ ≤ x.box aᶜ) ↔ aᶜ ∈ x.conull := by
    rw [mem_iff_all]; exact ⟨fun h _ => h trivial, fun h l _ => h l⟩
  rw [h]
  change x.μ aᶜᶜ ≤ 0 ↔ _
  rw [compl_compl]
  exact ⟨fun h => h.antisymm (x.μ_nonneg _), Eq.le⟩

lemma box_surj (s : Clopens x.space) : ∃ a, x.box a = s := by
  suffices h : ∃ a, (s : Set x.space) ⊆ x.box a ∧ x.box a ≤ s from
    h.elim fun a h => ⟨a,h.2.antisymm h.1⟩
  apply s.isClosed.isCompact.induction_on
    (p := fun b => ∃ a, b ⊆ x.box a ∧ x.box a ≤ s)
  · exact ⟨∅, Set.empty_subset _, by simp⟩
  · rintro _ _ h ⟨a,ha,ha'⟩
    exact ⟨a,h.trans ha,ha'⟩
  · rintro _ _ ⟨a,ha,ha'⟩ ⟨b,hb,hb'⟩
    refine ⟨a ∪ b, ?_⟩
    rw [box_union]
    exact ⟨Set.union_subset_union ha hb, sup_le ha' hb'⟩
  · intro l hl
    obtain ⟨u,ho,hu⟩ := isOpen_induced_iff.mp s.isOpen
    rw [← hu] at hl
    obtain ⟨_,⟨a,rfl⟩,ha,hsub⟩ :=
      ultrafilterBasis_is_basis.exists_subset_of_mem_open (show l.val ∈ u from hl) ho
    refine ⟨x.box a, mem_nhdsWithin_of_mem_nhds ((x.box a).isOpen.mem_nhds ha), a, le_rfl, ?_⟩
    change (x.box a : Set x.space) ⊆ s
    rw [← hu]
    exact fun _ h => hsub h

def reprTile (s) := (x.box_surj s).choose

@[simp] lemma box_repr (s) : x.box (x.reprTile s) = s := (x.box_surj s).choose_spec

variable {x}

lemma Stable.val_null (h : x.Stable) (hp : S.Valid rt p)
    {a} (ha : x.box a = ⊥) : (x.mask a).val p = 0 := by
  apply abs_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε he => ?_) (abs_nonneg _)
  obtain ⟨_,hd,h⟩ := h.ac hp he
  rw [zero_add]; exact h _ (((x.box_null _).mp ha).le.trans hd.le)

lemma Stable.val_subset (h : x.Stable) (hp : S.Valid rt p)
    {a b : Set G} (hle : a ⊆ b) (he : x.box a = x.box b) :
    (x.mask a).val p = (x.mask b).val p := by
  have hz : x.box (b \ a) = ⊥ := by
    change x.box (b ∩ aᶜ) = _
    rw [box_inter,box_compl,he,inf_compl_eq_bot]
  have hh := x.mask_union hp (s := b \ a) (t := a) Set.disjoint_sdiff_left
  rw [Set.sdiff_union_of_subset hle, h.val_null hp hz,zero_add] at hh
  exact hh.symm

lemma Stable.val_box (h : x.Stable) (hp : S.Valid rt p)
    {a b} (he : x.box a = x.box b) :
    (x.mask a).val p = (x.mask b).val p :=
  (h.val_subset hp (Set.subset_union_left (t := b)) (by rw [box_union,he,sup_idem])).trans
    (h.val_subset hp Set.subset_union_right (by rw [box_union,he,sup_idem])).symm

def bad (S : Grove R G) (a b : R) : Set G :=
  (S.supp a ∩ S.supp b) ∩ (S.supp (a*b))ᶜ

lemma supp_down {g i} (a : R) (r : S.Reach g i) : i ∈ S.supp a → g ∈ S.supp a :=
  mt (fun ha => r.ann ha)

lemma Stable.null_bad (h : x.Stable) (a b) : x.box (bad S a b) = ⊥ := by
  rw [box_null]
  apply le_antisymm _ (x.μ_nonneg _)
  let t := S.supp a ∩ S.supp b
  let p := t.indicator (1 : G → ℝ)
  have hp : S.Cost rt p := Cost.one.indicator t (fun _ _ r hh =>
    ⟨supp_down a r hh.1,supp_down b r hh.2⟩)
  have hle : x.μ (bad S a b) ≤ (x.mask (bad S a b)).val p := x.mono_mask .one hp.valid
    (fun _ hg _ => (Set.indicator_of_mem hg.1 _).ge)
  apply hle.trans
  rw [← (x.mask (bad S a b)).zero]
  apply h.compare hp .zero
  intro g hg _
  have hab : a*b ∈ S.ann g := not_not.mp hg.2
  refine ⟨S.fork g a (S.here _) (S.here _), ?_⟩
  rw [fork_eval, here_eval, here_eval]
  refine (S.mix_mono g a ?_ ?_).trans (mix_self ..).le
  · intro hk
    exact (Set.indicator_of_notMem (fun hm => hm.1 (S.ker_mem hk)) _).le
  · intro hq
    exact (Set.indicator_of_notMem (fun hm => hm.2 (S.quot_mem hq hab)) _).le

def primeIdeal (l : x.space) : Ideal R where
  carrier := {a | ∀ᶠ g in (l.val : Filter G), a ∈ S.ann g}
  zero_mem' := Eventually.of_forall (fun _ => Ideal.zero_mem _)
  add_mem' ha hb := (ha.and hb).mono (fun _ h => Ideal.add_mem _ h.1 h.2)
  smul_mem' _ _ ha := ha.mono (fun _ h => Submodule.smul_mem _ _ h)

lemma avoid (l : x.space) (a) : a ∉ primeIdeal l ↔ l ∈ x.box (S.supp a) :=
  Ultrafilter.compl_mem_iff_notMem.symm

lemma Stable.isPrime (h : x.Stable) (l : x.space) : (primeIdeal l).IsPrime where
  ne_top' := by
    intro ht
    have hh : ∀ᶠ g in (l.val : Filter G), 1 ∈ S.ann g := by
      change 1 ∈ primeIdeal l
      rw [ht]; trivial
    obtain ⟨g,hg⟩ := hh.exists
    exact S.proper g hg
  mem_or_mem' {a b} hab := by
    by_contra! hh
    have : l ∈ x.box (bad S a b) := by
      rw [bad,box_inter,box_inter,box_compl]
      exact ⟨⟨(avoid ..).mp hh.1,(avoid ..).mp hh.2⟩,
        mt (avoid ..).mpr (not_not.mpr hab)⟩
    rw [h.null_bad] at this
    exact this

def read (x : S.Trial rt) (s) := x.mask (x.reprTile s)

lemma Stable.read_eq (h : x.Stable) (hp : S.Valid rt p) {a s} (ha : x.box a = s) :
    (x.read s).val p = (x.mask a).val p :=
  h.val_box hp ((x.box_repr _).trans ha.symm)

lemma Stable.glue (h : x.Stable) {s l r : Clopens x.space} (d : Split s l r)
    (hp : S.Valid rt p) :
    (x.read s).val p = (x.read l).val p + (x.read r).val p := by
  obtain ⟨a,rfl⟩ := x.box_surj l
  obtain ⟨b,rfl⟩ := x.box_surj r
  have hbr : x.box (b \ a) = x.box b := by
    change x.box (b ∩ aᶜ) = _
    rw [box_inter,box_compl, inf_of_le_left]
    exact le_compl_iff_disjoint_left.mpr d.disjoint
  have hs : x.box (a ∪ (b \ a)) = s := by rw [box_union,hbr,d.sup]
  rw [h.read_eq hp hs, h.read_eq hp (a := a) rfl, h.read_eq hp hbr]
  exact x.mask_union hp Set.disjoint_sdiff_right

def Stable.patch (h : x.Stable) : Patch R where
  X := x.space
  ideal := primeIdeal
  prime := h.isPrime
  clopen a := by
    simp_rw [avoid]
    exact (x.box _).isClopen
  mass s := (x.read s).val 1
  mass_top := by rw [h.read_eq .one x.box_univ, x.mask_univ]; exact h.1
  pos {s} hs := by
    obtain ⟨a,rfl⟩ := x.box_surj s
    rw [h.read_eq .one (a := a) rfl]
    exact (x.μ_nonneg a).lt_of_ne (Ne.symm (mt (x.box_null _).mpr hs))
  mass_sup hd := h.glue ⟨hd,rfl⟩ .one

lemma Stable.patch_D (h : x.Stable) (a) : h.patch.D a = x.box (S.supp a) :=
  SetLike.ext fun _ => avoid ..

lemma avoid_all (s : Clopens x.space) (E : Finset R)
    (h : ∀ e ∈ E, s ≤ (x.box (S.supp e))ᶜ) :
    ∃ a, x.box a = s ∧ ∀ g ∈ a, ∀ e ∈ E, e ∈ S.ann g := by
  classical
  induction E using Finset.induction_on with
  | empty =>
    obtain ⟨a,ha⟩ := x.box_surj s
    exact ⟨a,ha,by simp⟩
  | insert e E _ ih =>
    rw [Finset.forall_mem_insert] at h
    obtain ⟨a,ha,hg⟩ := ih h.2
    refine ⟨a ∩ (S.supp e)ᶜ, ?_, fun g hh => ?_⟩
    · rw [box_inter,ha,box_compl,inf_of_le_left h.1]
    · rw [Finset.forall_mem_insert]
      exact ⟨not_not.mp hh.2,hg g hh.1⟩

def Stable.sample (h : x.Stable) : S.Sample rt where
  P := h.patch
  read := x.read
  mass _ := rfl
  glue d _ hp := h.glue d hp
  ac hp ε he := by
    obtain ⟨_,hd,hb⟩ := h.ac hp he
    exact ⟨_,hd, fun _ => hb _⟩
  compare {p q} hp hq s b E hb he hw := by
    rw [h.patch_D] at hb
    simp_rw [h.patch_D] at he
    obtain ⟨a,ha,hg⟩ := avoid_all s E he
    have hs : x.box (a ∩ S.supp b) = s := by rw [box_inter,ha]; exact inf_of_le_left hb
    rw [h.read_eq hp.valid hs, h.read_eq hq hs]
    have hi := hp.indicator _ (fun _ _ => supp_down b)
    refine le_trans (x.mono_mask hp.valid hi.valid (fun _ h _ =>
      (Set.indicator_of_mem h.2 _).ge)) ?_
    exact h.compare_approx hi hq (fun g hm r => hw g hm.2 r (hg g hm.1))

end Trial

/-- Existence of a sampling patch. -/
public lemma exists_sample (S : Grove R G) (rt) : Nonempty (S.Sample rt) := by
  obtain ⟨_,h⟩ := S.exists_stable rt
  exact ⟨h.sample⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Grove
