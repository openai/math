module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse.FusingFuse

/-!
# Fusing biproducts and cubes

Via `Fuse.Seam.bp` carry biproducts and matrices intrinsically,
thus also layer gaps of cubes (even with seams only on the layers
involved in that gap).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse

open scoped Ac
open bipro

variable {I : Type} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  {D : Ac.{0}} [Abel D] {F : Fuse C D}

namespace Seam

variable {ι κ : Type*}

section
variable {X Y : ∀ i, C i} {x y : D} {a : F.Seam X x} {b : F.Seam Y y}
  {f : ∀ i, Mor (X i) (Y i)} {g : Mor x y}

theorem arrow_sum {f : ∀ i, ι → Mor (X i) (Y i)} {g : ι → Mor x y}
    (s : Finset ι) (h : ∀ j, a.Arrow b (fun i => f i j) (g j)) :
    a.Arrow b (fun i => ∑ j ∈ s, f i j) (∑ j ∈ s, g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa only [Finset.sum_empty] using a.zero_arrow b
  | insert j _ h' ih => simpa only [Finset.sum_insert h'] using (h j).add ih

theorem Arrow.nsmul (h : a.Arrow b f g) (n : ℕ) : a.Arrow b (fun i => n • f i) (n • g) := by
  induction n with
  | zero => simpa only [zero_nsmul] using a.zero_arrow b
  | succ k ih => simpa only [succ_nsmul] using ih.add h

theorem Arrow.zsmul (h : a.Arrow b f g) (n : ℤ) : a.Arrow b (fun i => n • f i) (n • g) := by
  cases n with
  | ofNat k => simpa only [Int.ofNat_eq_natCast, natCast_zsmul] using h.nsmul k
  | negSucc k => simpa only [negSucc_zsmul] using (h.nsmul (k+1)).neg

end

variable [Finite ι] [Finite κ]
variable {X : ∀ i, ι → C i} {Y : ∀ i, κ → C i} {Z : ∀ i, C i}
  {x : ι → D} {y : κ → D} {z : D}
  (a : ∀ j, F.Seam (fun i => X i j) (x j))
  (b : ∀ k, F.Seam (fun i => Y i k) (y k))
  (c : F.Seam Z z)

theorem exists_bp_proj :
    ∃ c : F.Seam (fun i => bipro (X i)) (bipro x),
      ∀ j, c.Arrow (a j) (fun i => proj (X i) j) (proj x j) := by
  let := Fintype.ofFinite ι
  let t := F.link (fun i => bipro (X i))
  let p := fun j => t.map (a j) (fun i => proj (X i) j)
  let q := fun j => (a j).map t (fun i => incl (X i) j)
  have P (j) : t.Arrow (a j) (fun i => proj (X i) j) (p j) := rfl
  have Q (j) : (a j).Arrow t (fun i => incl (X i) j) (q j) := rfl
  have e : lift p ≫ₐ desc q = aid _ := by
    rw [lift_desc]
    exact (arrow_sum Finset.univ fun j => (P j).seq (Q j)).eq_of_eq t.aid_arrow fun _ => total _
  have e' : desc q ≫ₐ lift p = aid _ := by
    refine ext_out fun j => ext_in fun k => ?_
    rw [incl_desc_seq, Mor.seq_assoc, lift_proj, Mor.seq_aid]
    by_cases h : j = k
    · subst k
      rw [incl_proj]
      exact ((Q j).seq (P j)).eq_of_eq (a j).aid_arrow fun _ => incl_proj ..
    · rw [incl_proj_ne _ h]
      exact ((Q j).seq (P k)).eq_of_eq (zero_arrow ..) fun _ => incl_proj_ne _ h
  refine ⟨⟨⟨lift p, desc q, e, e'⟩⟩, fun j => arrow_iff.mpr ?_⟩
  show _ = lift p ≫ₐ proj x j
  rw [lift_proj]
  exact (P j).comm.trans (Mor.aid_seq _)

def bp : F.Seam (fun i => bipro (X i)) (bipro x) :=
  (exists_bp_proj a).choose

theorem arrow_proj (j : ι) : (bp a).Arrow (a j) (fun i => proj (X i) j) (proj x j) :=
  (exists_bp_proj a).choose_spec j

theorem arrow_bp_in_iff (f : ∀ i, Mor (Z i) (bipro (X i))) (g : Mor z (bipro x)) :
    c.Arrow (bp a) f g ↔
      ∀ j, c.Arrow (a j) (fun i => f i ≫ₐ proj (X i) j) (g ≫ₐ proj x j) :=
  ⟨fun h j => h.seq (arrow_proj a j),
    fun h => ext_in fun j => ((c.arrow_map _ f).seq (arrow_proj a j)).eq (h j)⟩

theorem arrow_incl (j : ι) : (a j).Arrow (bp a) (fun i => incl (X i) j) (incl x j) := by
  rw [arrow_bp_in_iff]
  intro k
  by_cases h : j = k
  · subst k; simpa only [incl_proj] using (a j).aid_arrow
  · simpa only [incl_proj_ne _ h] using (a j).zero_arrow (a k)

theorem arrow_bp_out_iff (f : ∀ i, Mor (bipro (X i)) (Z i)) (g : Mor (bipro x) z) :
    (bp a).Arrow c f g ↔
      ∀ j, (a j).Arrow c (fun i => incl (X i) j ≫ₐ f i) (incl x j ≫ₐ g) :=
  ⟨fun h j => (arrow_incl a j).seq h,
    fun h => ext_out fun j => ((arrow_incl a j).seq ((bp a).arrow_map c f)).eq (h j)⟩

theorem arrow_bp_iff (f : ∀ i, Mor (bipro (X i)) (bipro (Y i))) (g : Mor (bipro x) (bipro y)) :
    (bp a).Arrow (bp b) f g ↔
      ∀ k j, (a j).Arrow (b k) (fun i => entry (f i) k j) (entry g k j) := by
  simp only [arrow_bp_in_iff, arrow_bp_out_iff, entry]

theorem arrow_lift {f : ∀ i j, Mor (Z i) (X i j)} {g : ∀ j, Mor z (x j)}
    (h : ∀ j, c.Arrow (a j) (fun i => f i j) (g j)) :
    c.Arrow (bp a) (fun i => lift (f i)) (lift g) := by
  simpa only [arrow_bp_in_iff, lift_proj]

theorem arrow_desc {f : ∀ i j, Mor (X i j) (Z i)} {g : ∀ j, Mor (x j) z}
    (h : ∀ j, (a j).Arrow c (fun i => f i j) (g j)) :
    (bp a).Arrow c (fun i => desc (f i)) (desc g) := by
  simpa only [arrow_bp_out_iff, incl_desc]

theorem arrow_matrix {f : ∀ i k j, Mor (X i j) (Y i k)} {g : ∀ k j, Mor (x j) (y k)}
    (h : ∀ k j, (a j).Arrow (b k) (fun i => f i k j) (g k j)) :
    (bp a).Arrow (bp b) (fun i => matrix (f i)) (matrix g) := by
  simpa only [arrow_bp_iff, entry_matrix]

theorem arrow_bp_map {Y : ∀ i, ι → C i} {y : ι → D}
    (b : ∀ j, F.Seam (fun i => Y i j) (y j))
    {f : ∀ i j, Mor (X i j) (Y i j)} {g : ∀ j, Mor (x j) (y j)}
    (h : ∀ j, (a j).Arrow (b j) (fun i => f i j) (g j)) :
    (bp a).Arrow (bp b) (fun i => bipro.map (f i)) (bipro.map g) := by
  rw [arrow_bp_in_iff]
  intro j
  simpa only [map_proj] using (arrow_proj a j).seq (h j)

theorem cut_prodPi {S : ∀ i j, Sb (X i j)} {s : ∀ j, Sb (x j)}
    (h : ∀ j, (a j).Cut (fun i => S i j) (s j)) :
    (bp a).Cut (fun i => Sb.prodPi (S i)) (Sb.prodPi s) := by
  have H := (bp a).cut_cut (fun i => Sb.prodPi (S i))
  apply le_antisymm
  · exact Sb.le_prodPi_iff.mpr fun j =>
      (((arrow_proj a j).push H).eq_of_eq (h j) fun _ => Sb.push_proj_prodPi ..).le
  · exact Sb.prodPi_le_iff.mpr fun j =>
      (((arrow_incl a j).pull H).eq_of_eq (h j) fun _ => Sb.pull_incl_prodPi ..).ge

end Seam

open Cube

variable {n : ℕ} {X : ∀ i, Vtx n → C i} {x : Vtx n → D}
  {E : ∀ i s t, Edge s t → Mor (X i s) (X i t)}
  {e : ∀ s t, Edge s t → Mor (x s) (x t)}
  {H L : ∀ i s, Sb (X i s)} {h l : ∀ s, Sb (x s)}

namespace Seam

theorem arrow_diff {k : ℕ}
    (a : ∀ s : Layer n k, F.Seam (fun i => X i s) (x s))
    (b : ∀ t : Layer n (k+1), F.Seam (fun i => X i t) (x t))
    (he : ∀ s t (g : Edge s.val t.val), (a s).Arrow (b t) (fun i => E i s t g) (e s t g)) :
    (bp a).Arrow (bp b) (fun i => diff (X i) (E i) k) (diff x e k) := by
  rw [arrow_bp_iff]
  intro t s
  by_cases g : Edge s.val t.val
  · simpa only [entry_diff, inc_edge g] using (he s t g).zsmul (sign s.val t.val)
  · simpa only [entry_diff, inc_zero g] using (a s).zero_arrow (b t)

theorem gap_iso_on (P : Vtx n → Prop)
    (a : ∀ s, P s → F.Seam (fun i => X i s) (x s))
    (he : ∀ s t ps pt (g : Edge s t),
      (a s ps).Arrow (a t pt) (fun i => E i s t g) (e s t g))
    (hh : ∀ s ps, (a s ps).Cut (fun i => H i s) (h s))
    (hl : ∀ s ps, (a s ps).Cut (fun i => L i s) (l s))
    (k : ℕ) (p : ∀ s, k ≤ level s + 1 → level s ≤ k+1 → P s) :
    Nonempty (IsoA (F.obj (fun i => gap (X i) (E i) (H i) (L i) k)) (gap x e h l k)) := by
  let c (s : Layer n k) := a s (p s (by rw [s.2]; omega) (by rw [s.2]; omega))
  have d : (bp c).Cut (fun i => demand (X i) (E i) (H i) (L i) k) (demand x e h l k) := by
    let b (t : Layer n (k+1)) := a t (p t (by rw [t.2]; omega) t.2.le)
    refine (cut_prodPi c (fun _ => hh ..)).inf ?_
    exact (arrow_diff c b (fun _ _ _ => he ..)).pull (cut_prodPi b (fun _ => hl ..))
  apply d.defect_iso
  cases k with
  | zero => exact cut_prodPi c (fun _ => hl ..)
  | succ k =>
    let b (s : Layer n k) := a s (p s (by rw [s.2]) (by rw [s.2]; omega))
    refine (cut_prodPi c (fun _ => hl ..)).sup ?_
    exact (arrow_diff b c (fun _ _ _ => he ..)).push (cut_prodPi b (fun _ => hh ..))

theorem gap_iso
    (a : ∀ s, F.Seam (fun i => X i s) (x s))
    (he : ∀ s t (g : Edge s t), (a s).Arrow (a t) (fun i => E i s t g) (e s t g))
    (hh : ∀ s, (a s).Cut (fun i => H i s) (h s))
    (hl : ∀ s, (a s).Cut (fun i => L i s) (l s))
    (k : ℕ) :
    Nonempty (IsoA (F.obj (fun i => gap (X i) (E i) (H i) (L i) k)) (gap x e h l k)) :=
  gap_iso_on (fun _ => True) (fun s _ => a s)
    (fun s t _ _ => he s t) (fun s _ => hh s) (fun s _ => hl s) k (by simp)

end Seam

theorem gap_iso (F : Fuse C D) (X : ∀ i, Vtx n → C i)
    (E : ∀ i s t, Edge s t → Mor (X i s) (X i t)) (H L : ∀ i s, Sb (X i s)) (k : ℕ) :
    Nonempty (IsoA (F.obj (fun i => gap (X i) (E i) (H i) (L i) k))
      (gap (fun s => F.obj (fun i => X i s))
        (fun s t g => F.map (fun i => E i s t g))
        (fun s => F.cut (fun i => H i s))
        (fun s => F.cut (fun i => L i s)) k)) :=
  Seam.gap_iso (fun _ => F.link _) (fun _ _ _ => F.arrow_map _)
    (fun _ => F.cut_cut _) (fun _ => F.cut_cut _) k

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Fuse
