module

public import Mathlib.Basic.Real.Basic
public import OAI.NumberTheory.Langlands.StorageBasic
public import OAI.NumberTheory.Langlands.AdditiveTensorCategories

/-!
# Battery packs

A pack assigns a spectator (battery) wire to each tiny region of a store,
with symmetric and associative identifications on disjoint unions (splits).
Renaming acts on these. Multiple `charts` of one region allowed (canonically
identified via renaming by the identity). This is convenient e.g. when using
region **representatives** in an ultraproduct.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open scoped Ac

namespace Store

/-- A splitting of a region into two disjoint parts. -/
structure Split (S : Store) (r s t : S.Region) : Prop where
  disjoint : Disjoint r s
  union : r ⊔ s = t

namespace Split

variable {S : Store} {r s t u v : S.Region}

theorem bot_left (r : S.Region) : S.Split ⊥ r r := ⟨disjoint_bot_left, bot_sup_eq r⟩
theorem bot_right (r : S.Region) : S.Split r ⊥ r := ⟨disjoint_bot_right, sup_bot_eq r⟩

theorem symm (h : S.Split r s t) : S.Split s r t :=
  ⟨h.disjoint.symm, (sup_comm ..).trans h.union⟩

theorem left_le (h : S.Split r s t) : r ≤ t := h.union ▸ le_sup_left
theorem right_le (h : S.Split r s t) : s ≤ t := h.symm.left_le

theorem eq_diff (h : S.Split r s t) : r = t \ s := by
  rw [← h.union, sup_sdiff, sdiff_self, sup_bot_eq, h.disjoint.sdiff_eq_left]

theorem sdiff (h : r ≤ t) : S.Split (t \ r) r t :=
  ⟨disjoint_sdiff_self_left, sdiff_sup_cancel h⟩

theorem act (h : S.Split r s t) (m : S.Move) : S.Split (S.act m r) (S.act m s) (S.act m t) :=
  ⟨S.act_disjoint m h.disjoint, by rw [← act_sup, h.union]⟩

theorem split_assoc (h : S.Split r s t) (h' : S.Split t u v) :
    S.Split s u (s ⊔ u) ∧ S.Split r (s ⊔ u) v :=
  ⟨⟨h'.disjoint.mono_left h.right_le, rfl⟩,
   ⟨h.disjoint.sup_right (h'.disjoint.mono_left h.left_le),
    by rw [← sup_assoc, h.union, h'.union]⟩⟩

end Split

end Store

universe u

/-- Charts of tiny regions. -/
structure ChartBook (S : Store.{u}) where
  Chart : Type u
  loc : Chart → S.Region
  tiny (i) : S.Tiny (loc i)
  exists_loc {r} : S.Tiny r → ∃ i, loc i = r
  empty : Chart
  loc_empty : loc empty = ⊥

namespace ChartBook

variable {S : Store} (K : ChartBook S)

abbrev Split (i j k : K.Chart) : Prop := S.Split (K.loc i) (K.loc j) (K.loc k)

abbrev Sends (m : S.Move) (i j : K.Chart) : Prop := S.act m (K.loc i) = K.loc j

theorem split_left (i) : K.Split K.empty i i := by
  unfold Split; rw [K.loc_empty]; exact .bot_left _

theorem split_right (i) : K.Split i K.empty i :=
  (K.split_left i).symm

theorem sends_empty (m) : K.Sends m K.empty K.empty := by
  rw [Sends, K.loc_empty, Store.act_bot]

theorem sends_one (i) : K.Sends 1 i i := S.one_act _

theorem sends_mul {i j k} {m n} (h : K.Sends m i j) (h' : K.Sends n j k) : K.Sends (n*m) i k := by
  rw [Sends, Store.mul_act, h, h']

theorem sends_split {i j k i' j' k'} {m}
    (hi : K.Sends m i i') (hj : K.Sends m j j') (hk : K.Sends m k k') (h : K.Split i j k) :
    K.Split i' j' k' := by
  rw [Split, ← hi, ← hj, ← hk]
  exact h.act m

theorem exists_sends (m) (i) : ∃ j, K.Sends m i j := by
  obtain ⟨j, hj⟩ := K.exists_loc ((K.tiny i).act m)
  exact ⟨j, hj.symm⟩

theorem exists_split {i j} (h : Disjoint (K.loc i) (K.loc j)) : ∃ k, K.Split i j k := by
  obtain ⟨k, hk⟩ := K.exists_loc ((K.tiny i).sup (K.tiny j))
  exact ⟨k, h, hk.symm⟩

theorem exists_prefix {j k} (h : K.loc j ≤ K.loc k) : ∃ i, K.Split i j k := by
  obtain ⟨i, hi⟩ := K.exists_loc ((K.tiny k).mono (Store.Split.sdiff h).left_le)
  exact ⟨i, by rw [Split, hi]; exact .sdiff h⟩

end ChartBook

/-- A coherent choice of battery wires for the charts. -/
structure PackOn {S : Store} (B : ChartBook S) (N : Ac) [Tensor N] where
  bat : B.Chart → N
  ren {m i j} (h : B.Sends m i j) : IsoA (bat i) (bat j)
  join {i j k} (h : B.Split i j k) : IsoA (bat i ⊗ₒ bat j) (bat k)
  unit : IsoA (tUnit N) (bat B.empty)
  ren_one (i) : (ren (B.sends_one i)).hom = aid _
  ren_seq {i j k m n} (h : B.Sends m i j) (h' : B.Sends n j k) :
    (ren h).hom ≫ₐ (ren h').hom = (ren (B.sends_mul h h')).hom
  ren_agree {i j m n} (hm : B.Sends m i j) (hn : B.Sends n i j)
      (h : S.Agree (B.loc i) m n) : ren hm = ren hn
  join_ren {i j k i' j' k' m} (h : B.Split i j k)
      (hi : B.Sends m i i') (hj : B.Sends m j j') (hk : B.Sends m k k') :
    (join h).hom ≫ₐ (ren hk).hom =
      (ren hi).hom ⊗ₐ (ren hj).hom ≫ₐ (join (B.sends_split hi hj hk h)).hom
  join_assoc {i j k ij jk ijk}
      (h : B.Split i j ij) (hl : B.Split ij k ijk)
      (h' : B.Split j k jk) (hr : B.Split i jk ijk) :
    (join h).hom ▷ₐ _ ≫ₐ (join hl).hom =
      (tAssoc ..).hom ≫ₐ bat i ◁ₐ (join h').hom ≫ₐ (join hr).hom
  join_unit_left (i) : unit.hom ▷ₐ _ ≫ₐ (join (B.split_left i)).hom = (tLUnit _).hom
  join_unit_right (i) : _ ◁ₐ unit.hom ≫ₐ (join (B.split_right i)).hom = (tRUnit _).hom
  join_braid {i j k} (h : B.Split i j k) :
    (tBraid ..).hom ≫ₐ (join h.symm).hom = (join h).hom

namespace PackOn

variable {S : Store} {B : ChartBook S} {N : Ac} [Tensor N] (K : PackOn B N)
variable {i j k : B.Chart}

/-- All battery wires have mass one. -/
def Small (rank : N → ℝ) : Prop := ∀ i, rank (K.bat i) = 1

/-- All mass-one wires occur up to isomorphism. -/
def Rich (rank : N → ℝ) : Prop :=
  ∀ X, rank X = 1 → ∃ i : B.Chart, Nonempty (IsoA X (K.bat i))

/-- Chart extends a desired battery X (adding a spectator).
If X and the chart have mass one, the spectator automatically does too. -/
def Covers (i : B.Chart) (X : N) : Prop := ∃ Y : N, Nonempty (IsoA (K.bat i) (Y ⊗ₒ X))

/-- All mass-one wires are covered. -/
def Cofinal (rank : N → ℝ) : Prop := ∀ X, rank X = 1 → ∃ i, K.Covers i X

theorem cofinal {rank} (h : K.Rich rank) : K.Cofinal rank := by
  intro X hX
  obtain ⟨i, ⟨e⟩⟩ := h X hX
  exact ⟨i, tUnit N, ⟨e.symm.trans (tLUnit _).symm⟩⟩

theorem covers_mono {X} (h : K.Covers i X) (hij : B.loc i ≤ B.loc j) : K.Covers j X := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  obtain ⟨k, hk⟩ := B.exists_prefix hij
  exact ⟨K.bat k ⊗ₒ Y, ⟨(K.join hk).symm.trans
    (((tLeft _).iso e).trans (tAssoc ..).symm)⟩⟩

theorem covers_sends {X m} (h : K.Covers i X) (hm : B.Sends m i j) : K.Covers j X := by
  obtain ⟨Y, ⟨e⟩⟩ := h
  exact ⟨Y, ⟨(K.ren hm).symm.trans e⟩⟩

theorem covers_bank {X b} (h : K.Covers i X) (hb : S.Bank b) :
    ∃ j, B.loc j ≤ b ∧ K.Covers j X := by
  obtain ⟨m, hm⟩ := hb
  obtain ⟨j, hj⟩ := B.exists_sends m i
  exact ⟨j, hj.symm.trans_le ((S.act_le ..).trans hm), K.covers_sends h hj⟩

/-- Change of chart. -/
def change (h : B.loc i = B.loc j) : IsoA (K.bat i) (K.bat j) :=
  K.ren ((B.sends_one i).trans h)

@[simp]
theorem change_self_hom (i) : (K.change (i := i) rfl).hom = aid _ := K.ren_one i

theorem ren_empty (m) : (K.ren (B.sends_empty m)).hom = aid _ := by
  rw [K.ren_agree _ (B.sends_one _), K.ren_one]
  rw [B.loc_empty]
  intro t ht
  rw [le_bot_iff.mp ht, Store.act_bot, Store.act_bot]

end PackOn
end OAI.NumberTheory.Langlands
