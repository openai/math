module

public import OAI.NumberTheory.Transcendence.Geo.Resolution.Move

/-!
# Normal crossings border

We use a label for each hypersurface of the border. An elementary
step retains all labels (as strict transforms) and appends a new
label for the exceptional divisor, even when empty. In particular
we have an unambiguous notion of the old border.

When studying a resolution problem carried by a smooth subspace,
some labels are frozen: the subspace is contained in those walls
and transverse to the rest. Centers can be thought of as the
same sort of subspace.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Resolution

variable {k : Type} [Field k] [CharZero k]

@[ext]
structure Border (P : Place k) where
  n : ℕ
  wall : ℕ → Ideal P.A
  past : ∀ i, n ≤ i → wall i = ⊤
  clean : ∀ T : Finset ℕ, Clean (T.sup wall) T.card

variable {P Q : Place k} {H C I J : Ideal P.A} {c d : ℕ}
  {F S T : Finset ℕ} {i : ℕ}

namespace Border

variable (B : Border P)

def labels : Finset ℕ := Finset.range B.n

def zone (T : Finset ℕ) : Ideal P.A := T.sup B.wall

lemma mem_labels : i ∈ B.labels ↔ i < B.n := Finset.mem_range

lemma old (hi : B.wall i ≠ ⊤) : i ∈ B.labels :=
  B.mem_labels.mpr (not_le.mp fun hn => hi (B.past i hn))

lemma zone_empty : B.zone ∅ = ⊥ := rfl

lemma zone_singleton (i : ℕ) : B.zone {i} = B.wall i := by simp [zone]

lemma zone_union (S T : Finset ℕ) : B.zone (S ∪ T) = B.zone S ⊔ B.zone T :=
  Finset.sup_union


lemma zone_insert (i : ℕ) (T : Finset ℕ) : B.zone (insert i T) = B.wall i ⊔ B.zone T :=
  Finset.sup_insert

lemma zone_mono (h : S ⊆ T) : B.zone S ≤ B.zone T := Finset.sup_mono h

lemma le_zone (hi : i ∈ T) : B.wall i ≤ B.zone T := Finset.le_sup hi

lemma zone_le : B.zone T ≤ I ↔ ∀ i ∈ T, B.wall i ≤ I := Finset.sup_le_iff

lemma clean_zone (T : Finset ℕ) : Clean (B.zone T) T.card := B.clean T

lemma clean_wall (i : ℕ) : Clean (B.wall i) 1 := by
  simpa only [zone_singleton, Finset.card_singleton] using B.clean_zone {i}

open Classical in
def active : Finset ℕ := B.labels.filter fun i => B.wall i ≠ ⊤

lemma mem_active : i ∈ B.active ↔ B.wall i ≠ ⊤ := by
  rw [active, Finset.mem_filter]
  exact ⟨And.right, fun h => ⟨B.old h, h⟩⟩

lemma active_subset : B.active ⊆ B.labels := Finset.filter_subset ..

lemma zone_proper : B.zone T ≠ ⊤ ↔ T ⊆ B.active := by
  rw [← le_m_iff, zone_le]
  simp only [le_m_iff, ← mem_active]
  exact ⟨fun h _ => h _, fun h _ hi => h hi⟩

/-- Open stratum (no border). -/
def Bare : Prop := ∀ i, B.wall i = ⊤

end Border

variable {B : Border P}

/-- Transverse to all strata away from an excluded set F of labels. -/
def Meets (B : Border P) (F : Finset ℕ) (H : Ideal P.A) (c : ℕ) : Prop :=
  ∀ T, Disjoint F T → Clean (H ⊔ B.zone T) (c + T.card)

/-- The subspace fits into the border with frozen labels F. -/
structure Fits (B : Border P) (F : Finset ℕ) (H : Ideal P.A) (c : ℕ) : Prop where
  labels : F ⊆ B.labels
  le : B.zone F ≤ H
  meets : Meets B F H c

lemma meets_iff : Meets B F H c ↔
    ∀ T ⊆ B.active, Disjoint F T → Clean (H ⊔ B.zone T) (c + T.card) := by
  refine ⟨fun h T _ hd => h T hd, fun h T hd => ?_⟩
  by_cases hn : B.zone T = ⊤
  · rw [hn, sup_top_eq]; exact clean_top
  exact h T (B.zone_proper.mp hn) hd

lemma meets_of_subset (hs : B.active ⊆ F) (h : Clean H c) : Meets B F H c := by
  rw [meets_iff]
  intro T ht hd
  have he : T = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
    fun i hi => Finset.disjoint_left.mp hd (hs (ht hi)) hi
  rw [he, B.zone_empty, sup_bot_eq, Finset.card_empty, add_zero]
  exact h

lemma meets_top : Meets B F ⊤ c := by
  intro T _
  rw [top_sup_eq]
  exact clean_top

lemma fits_top (h : F ⊆ B.labels) : Fits B F ⊤ c :=
  ⟨h, le_top, meets_top⟩

lemma fits_bot : Fits B ∅ ⊥ 0 where
  labels := Finset.empty_subset _
  le := le_rfl
  meets T _ := by rw [bot_sup_eq, zero_add]; exact B.clean_zone T

lemma fits_max (h : Clean P.m c) : Fits B B.active P.m c :=
  ⟨B.active_subset, le_m (B.zone_proper.mpr le_rfl), meets_of_subset le_rfl h⟩

namespace Meets

lemma mono_active (h : Meets B F H c) (le : F ∩ B.active ⊆ S) : Meets B S H c := by
  refine meets_iff.mpr fun T ht hd => h T (Finset.disjoint_left.mpr fun i hi hit => ?_)
  exact Finset.disjoint_left.mp hd (le (Finset.mem_inter.mpr ⟨hi, ht hit⟩)) hit

lemma mono (h : Meets B F H c) (le : F ⊆ S) : Meets B S H c :=
  h.mono_active ((Finset.inter_subset_left).trans le)

lemma clean (h : Meets B F H c) : Clean H c := by
  simpa only [B.zone_empty, sup_bot_eq, Finset.card_empty, add_zero] using h ∅ (by simp)

lemma clean_wall (h : Meets B F H c) (hi : i ∉ F) :
    Clean (H ⊔ B.wall i) (c+1) := by
  simpa only [B.zone_singleton, Finset.card_singleton] using
    h {i} (Finset.disjoint_singleton_right.mpr hi)

lemma wall_not_le (h : Meets B F H c) (ne : H ≠ ⊤) (hi : i ∉ F) :
    ¬ B.wall i ≤ H := by
  intro hl
  have hc := h.clean_wall hi
  rw [sup_eq_left.mpr hl] at hc
  exact Nat.succ_ne_self _ (hc.codim_unique h.clean ne)

lemma cuts (h : Meets B F H c) (hi : i ∉ F) : Cuts H (B.wall i) :=
  h.clean.cuts (B.clean_wall _) (h.clean_wall hi)

lemma grade (h : Meets B F H c) (hi : i ∉ F)
    (le : H ≤ C) (ne : C ≠ ⊤) (mem : B.wall i ≤ C) :
    Grade H C 1 (B.wall i) := by
  obtain ⟨t, ht⟩ := (B.clean_wall i).exists_generator
  rw [← ht, grade_van]
  exact h.clean.sharp_section (by rw [ht]; exact h.clean_wall hi) le ne
    (van_le.mp (ht.le.trans mem))

lemma zone (h : Meets B F H c) (hd : Disjoint F S) :
    Meets B (F ∪ S) (H ⊔ B.zone S) (c + S.card) := by
  intro T ht
  rw [Finset.disjoint_union_left] at ht
  rw [sup_assoc, ← B.zone_union, Nat.add_assoc, ← Finset.card_union_of_disjoint ht.2]
  exact h _ (Finset.disjoint_union_right.mpr ⟨hd, ht.1⟩)

lemma wall (h : Meets B F H c) (hi : i ∉ F) :
    Meets B (insert i F) (H ⊔ B.wall i) (c+1) := by
  simpa [B.zone_singleton] using h.zone (Finset.disjoint_singleton_right.mpr hi)

end Meets

namespace Fits

lemma clean (h : Fits B F H c) : Clean H c := h.meets.clean

lemma neat (h : Fits B F H c) : Neat H := h.clean.neat

lemma wall_le (h : Fits B F H c) (hi : i ∈ F) : B.wall i ≤ H :=
  (B.le_zone hi).trans h.le

lemma wall_le_iff (h : Fits B F H c) (ne : H ≠ ⊤) : B.wall i ≤ H ↔ i ∈ F :=
  ⟨fun hi => by_contra fun hn => h.meets.wall_not_le ne hn hi, h.wall_le⟩

lemma active (h : Fits B F H c) (ne : H ≠ ⊤) : F ⊆ B.active :=
  B.zone_proper.mp (proper_of_le h.le ne)

lemma subset (h : Fits B F H c) (h' : Fits B S C d)
    (le : H ≤ C) (ne : C ≠ ⊤) : F ⊆ S :=
  fun _ hi => (h'.wall_le_iff ne).mp ((h.wall_le hi).trans le)

lemma zone (h : Fits B F H c) (hs : S ⊆ B.labels) (hd : Disjoint F S) :
    Fits B (F ∪ S) (H ⊔ B.zone S) (c + S.card) where
  labels := Finset.union_subset h.labels hs
  le := by rw [B.zone_union]; exact sup_le_sup h.le le_rfl
  meets := h.meets.zone hd

lemma wall (h : Fits B F H c) (old : i ∈ B.labels) (hi : i ∉ F) :
    Fits B (insert i F) (H ⊔ B.wall i) (c+1) := by
  simpa [B.zone_singleton] using h.zone (Finset.singleton_subset_iff.mpr old)
    (Finset.disjoint_singleton_right.mpr hi)

end Fits

/-! ## Crossing a border with a move -/

lemma Move.strict_sup_finset (s : Move P Q) {ι : Type} (T : Finset ι)
    (I : ι → Ideal P.A) (h : ∀ i ∈ T, I i ≤ s.C) :
    s.strict (T.sup I) = T.sup (s.strict ∘ I) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact s.strict_bot
  | insert i T hi ih =>
    have ht : ∀ j ∈ T, I j ≤ s.C := fun j hj => h j (Finset.mem_insert_of_mem hj)
    rw [Finset.sup_insert, Finset.sup_insert,
      s.strict_sup (h i (by simp)) (Finset.sup_le ht), ih ht]
    rfl

namespace Border

def after (B : Border P) (s : Move P Q) (S : Finset ℕ) (i : ℕ) : Ideal Q.A :=
  if i = B.n then s.E
  else if i ∈ S then s.strict (B.wall i)
  else (B.wall i).map s.φ

lemma after_past (B : Border P) (s : Move P Q) (S : Finset ℕ)
    (i : ℕ) (hi : B.n+1 ≤ i) : B.after s S i = ⊤ := by
  rw [after, ite_eq_right (show i ≠ B.n by omega), B.past i (by omega),
    s.strict_top, Ideal.map_top, ite_self]

def Center (B : Border P) (S : Finset ℕ) (C : Ideal P.A) : Prop :=
  ∃ c, Fits B S C c


namespace Center

lemma labels (h : B.Center S C) : S ⊆ B.labels := h.choose_spec.labels
lemma neat (h : B.Center S C) : Neat C := h.choose_spec.neat
lemma wall_le (h : B.Center S C) (hi : i ∈ S) : B.wall i ≤ C := h.choose_spec.wall_le hi
lemma wall_le_iff (h : B.Center S C) (ne : C ≠ ⊤) : B.wall i ≤ C ↔ i ∈ S :=
  h.choose_spec.wall_le_iff ne
lemma subset (h : B.Center S C) (h' : Fits B F H c)
    (le : H ≤ C) (ne : C ≠ ⊤) : F ⊆ S :=
  h'.subset h.choose_spec le ne

end Center

lemma center_max (B : Border P) : B.Center B.active P.m :=
  let ⟨_, h⟩ := P.neat_m
  ⟨_, fits_max h⟩

lemma center_top (h : S ⊆ B.labels) : B.Center S ⊤ :=
  ⟨0, fits_top h⟩

variable {s : Move P Q}

lemma Center.after_strict (hc : B.Center S s.C) (hi : i ∈ S) :
    B.after s S i = s.strict (B.wall i) := by
  rw [after, ite_eq_right (B.mem_labels.mp (hc.labels hi)).ne, ite_eq_left hi]

lemma Center.after_zone_strict (hc : B.Center S s.C) (le : T ⊆ S) :
    T.sup (B.after s S) = s.strict (B.zone T) := by
  rw [zone, s.strict_sup_finset T _ (fun i hi => hc.wall_le (le hi))]
  exact Finset.sup_congr rfl fun i hi => hc.after_strict (le hi)

lemma after_zone_map (s : Move P Q) (hd : Disjoint S T) (hn : B.n ∉ T) :
    T.sup (B.after s S) = (B.zone T).map s.φ := by
  simp only [zone, Finset.sup_eq_iSup, Ideal.map_iSup]
  refine iSup_congr fun i => iSup_congr fun hi => ?_
  rw [after, ite_eq_right (show i ≠ B.n from fun e => hn (e ▸ hi)),
    ite_eq_right (Finset.disjoint_right.mp hd hi)]

private lemma after_transverse (hc : B.Center S s.C) (h : Meets B F H c)
    (le : H ≤ s.C) (ht : Disjoint F T) (hn : B.n ∉ T) :
    Clean (s.strict H ⊔ T.sup (B.after s S)) (c+T.card) ∧
      Clean (s.strict H ⊔ T.sup (B.after s S) ⊔ s.E) (c+T.card+1) := by
  let L := T ∩ S
  let R := T \ S
  have ls : L ⊆ S := Finset.inter_subset_right
  have dr : Disjoint S R := Finset.disjoint_sdiff
  have lr : Disjoint L R := dr.mono_left ls
  have eq : L ∪ R = T := by ext; simp [L, R]; tauto
  have hz : B.zone L ≤ s.C := B.zone_le.mpr fun i hi => hc.wall_le (ls hi)
  rw [← eq, Finset.sup_union, hc.after_zone_strict ls, after_zone_map s dr
    (fun hi => hn (Finset.sdiff_subset hi)), ← sup_assoc, ← s.strict_sup le hz,
    Finset.card_union_of_disjoint lr, ← add_assoc]
  obtain ⟨_, hc⟩ := hc
  refine s.transverse hc.clean (sup_le le hz)
    (h L (ht.mono_right Finset.inter_subset_left)) (B.clean_zone R) ?_ (hc.meets R dr)
  rw [sup_assoc, ← B.zone_union, add_assoc, ← Finset.card_union_of_disjoint lr, eq]
  exact h T ht

lemma after_meets (hc : B.Center S s.C) (h : Meets B F H c)
    (le : H ≤ s.C) (ht : Disjoint F T) :
    Clean (s.strict H ⊔ T.sup (B.after s S)) (c+T.card) := by
  by_cases hn : B.n ∈ T
  · have hh := (after_transverse hc h le
      (ht.mono_right (Finset.erase_subset B.n T)) (Finset.notMem_erase _ _)).2
    rw [← Finset.insert_erase hn, Finset.card_insert_of_notMem (Finset.notMem_erase _ _),
      ← add_assoc, Finset.sup_insert, show B.after s S B.n = _ from ite_eq_left rfl,
      sup_comm s.E, ← sup_assoc]
    exact hh
  exact (after_transverse hc h le ht hn).1

lemma after_clean (hc : B.Center S s.C) (T : Finset ℕ) :
    Clean (T.sup (B.after s S)) T.card := by
  simpa only [s.strict_bot, bot_sup_eq, zero_add] using
    after_meets (T := T) hc fits_bot.meets bot_le (by simp)

end Border

structure Cross (B : Border P) (B' : Border Q) (s : Move P Q) (S : Finset ℕ) : Prop where
  center : B.Center S s.C
  next : B'.n = B.n + 1
  wall : B'.wall = B.after s S

variable {B' : Border Q} {s : Move P Q}

lemma Border.Center.exists_cross (hc : B.Center S s.C) :
    ∃ B', Cross B B' s S :=
  ⟨⟨_, _, B.after_past s S, Border.after_clean hc⟩, hc, rfl, rfl⟩

namespace Cross

lemma labels (x : Cross B B' s S) : B.labels ⊆ B'.labels := by
  rw [Border.labels, Border.labels, x.next]
  exact Finset.range_mono (Nat.le_succ _)

lemma new (x : Cross B B' s S) : B'.wall B.n = s.E := by
  rw [x.wall, Border.after, ite_eq_left rfl]

lemma strict (x : Cross B B' s S) (hi : i ∈ S) : B'.wall i = s.strict (B.wall i) := by
  rw [x.wall, x.center.after_strict hi]

lemma zone_strict (x : Cross B B' s S) (le : T ⊆ S) :
    B'.zone T = s.strict (B.zone T) := by
  rw [Border.zone, x.wall, x.center.after_zone_strict le]

lemma map (x : Cross B B' s S) (hn : i ≠ B.n) (hi : i ∉ S) :
    B'.wall i = (B.wall i).map s.φ := by
  rw [x.wall, Border.after, ite_eq_right hn, ite_eq_right hi]

lemma meets (x : Cross B B' s S) (h : Meets B F H c) (le : H ≤ s.C) :
    Meets B' F (s.strict H) c := by
  intro T ht
  rw [Border.zone, x.wall]
  exact Border.after_meets x.center h le ht

lemma wall_le_strict (x : Cross B B' s S) (hn : i ≠ B.n) :
    B'.wall i ≤ s.strict (B.wall i) := by
  by_cases hi : i ∈ S
  · rw [x.strict hi]
  rw [x.map hn hi]
  exact s.map_le_strict

lemma map_le_wall (x : Cross B B' s S) (hn : i ≠ B.n) :
    (B.wall i).map s.φ ≤ B'.wall i := by
  by_cases hi : i ∈ S
  · rw [x.strict hi]; exact s.map_le_strict
  rw [x.map hn hi]

lemma fits (x : Cross B B' s S) (h : Fits B F H c) (le : H ≤ s.C) :
    Fits B' F (s.strict H) c where
  labels := h.labels.trans x.labels
  le := B'.zone_le.mpr fun _ hi =>
    (x.wall_le_strict (B.mem_labels.mp (h.labels hi)).ne).trans (s.strict_mono (h.wall_le hi))
  meets := x.meets h.meets le

lemma map_passive (x : Cross B B' s S) (hs : s.C = ⊤) (i : ℕ) :
    B'.wall i = (B.wall i).map s.φ := by
  by_cases hn : i = B.n
  · rw [hn, x.new, s.E_passive hs, B.past _ le_rfl, Ideal.map_top]
  exact le_antisymm ((x.wall_le_strict hn).trans (s.strict_passive hs).le) (x.map_le_wall hn)

lemma active_old (x : Cross B B' s S) (hn : i ≠ B.n) (hi : i ∈ B'.active) :
    i ∈ B.active := by
  rw [B'.mem_active] at hi
  rw [B.mem_active]
  intro eq
  exact hi (top_unique ((show (B.wall i).map s.φ = ⊤ by rw [eq, Ideal.map_top]).ge.trans
    (x.map_le_wall hn)))

lemma strict_of_le (x : Cross B B' s S) (hi : B.wall i ≤ s.C) :
    B'.wall i = s.strict (B.wall i) := by
  by_cases hs : s.C = ⊤
  · rw [x.map_passive hs, s.strict_passive hs]
  exact x.strict ((x.center.wall_le_iff hs).mp hi)

lemma zone_strict_of_le (x : Cross B B' s S) (hi : B.zone T ≤ s.C) :
    B'.zone T = s.strict (B.zone T) := by
  rw [Border.zone, Border.zone, s.strict_sup_finset T _ (B.zone_le.mp hi)]
  exact Finset.sup_congr rfl fun i h => x.strict_of_le (B.zone_le.mp hi i h)

lemma bare_iff (x : Cross B B' s S) [IsLocalHom s.φ] :
    B'.Bare ↔ B.Bare ∧ s.C = ⊤ := by
  constructor
  · intro hb
    have hs : s.C = ⊤ := by_contra fun hn => s.E_proper hn (x.new.symm.trans (hb _))
    exact ⟨fun i => by_contra fun hn => s.map_proper hn
      ((x.map_passive hs i).symm.trans (hb i)), hs⟩
  · rintro ⟨hb, hs⟩ i
    rw [x.map_passive hs, hb, Ideal.map_top]

end Cross

end OAI.NumberTheory.Transcendence.Resolution
