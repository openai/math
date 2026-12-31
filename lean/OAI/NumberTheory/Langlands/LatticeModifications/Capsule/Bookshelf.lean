module

public import OAI.NumberTheory.Langlands.LatticeModifications.Capsule.Rectangle.Palette
public import OAI.NumberTheory.Langlands.LatticeModifications.Surface.Shelf

import OAI.NumberTheory.Langlands.LatticeModifications.Surface.Steps
import OAI.NumberTheory.Langlands.LatticeModifications.Aerial.Pairing.DuoTune

/-!
# Combining two constant-height shelves on increasing rectangles
-/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Capsule

open CategoryTheory.Langlands

open scoped Ac
open Surface Filter

universe u

variable {I : Type u} {U : UFrame I} [Serre.Available.{u}] [GenericKit.{0}]
  {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, TauDepth (C i)]
  [∀ i, Measured (C i)] [∀ i, LengthComplete (C i)]
  [∀ i, LocalCore (C i)] [∀ i, SemTensor (C i)] [∀ i, TailTensor (C i)]
  {X Y Z : I → Type*}
  {x : Capsule C X} {y : Capsule C Y} {z : Capsule C Z}
  {e : Aerial.Pairing x.aerial y.aerial z.aerial}
  [∀ i, StarTensor (C i)] [∀ i, WindowTensor (C i)] [∀ i, Subsingleton (Eval (C i))]
  {S : ℕ → Set (Σ i, X i)} {T : ℕ → Set (Σ i, Y i)} {R : ℕ → Set (Σ i, Z i)}
  {hx : x.Valid U} {hy : y.Valid U} {v : Viewport U} (hz : z.Valid U)
  [U.CI]

local notation "D" => (⋃ n, U.sees (S n))
local notation "E" => (⋃ n, U.sees (T n))
local notation "G" => (⋃ n, U.sees (R n))
noncomputable abbrev rail (x : Capsule C X) (hx : x.Valid U) (v : Viewport U) :
    Surface (U.Sky X) (x.aerial.Pic v) :=
  (x.book hx v).book.surface

local notation "P" => rail x hx v
local notation "Q" => rail y hy v
local notation "ZP" => rail z hz v

omit [GenericKit.{0}] [Serre.Available.{u}] in
private lemma duo_line {a : ℝ} {f : Melody}
    (ha : ∀ t, 0 ≤ t → f.tune t = t * a)
    (g : Melody) {h : ℝ} (hh : 0 ≤ h) :
    f.duo g h = a * g.tune h := by
  have hn := f.tune_mono zero_le_one
  rw [ha _ le_rfl,ha _ zero_le_one,zero_mul,one_mul] at hn
  rw [← Melody.duo_rest g a hn]
  have lim := Melody.duo_bound_abs (f := f) (F := Melody.rest a hn) (ε := 0)
    g hh le_rfl (by
      intro t _
      rcases le_total t 0 with ht|ht
      · rw [Melody.tune_nonpos _ ht,Melody.tune_nonpos _ ht,sub_self,abs_zero]
      · rw [ha t ht, Melody.tune_rest, max_eq_left ht, sub_self,abs_zero])
  simpa [sub_eq_zero] using lim

theorem shelf_iUnion
    (rect : ∀ n, Rectangle x y z U e (S n) (T n) (R n))
    (ms : Monotone S) (mt : Monotone T) {a b : ℝ}
    (shelfx : Surface.Shelf P D a) (shelfy : Surface.Shelf Q E b) :
    Surface.Shelf ZP G (a*b) := by
  have tr := shelfx.rich.persistent shelfx.isOpen
  have ur := shelfy.rich.persistent shelfy.isOpen
  let g h := e.cross v h (plateau P D h) (plateau Q E h)
  have cov (h) (hh : 0 ≤ h) : Covers ZP (g h) G (fun _ => h) := by
    exact covers_iUnion.mpr fun n => (rect n).paid (hx := hx) (hy := hy)
      (a := plateau P D h) (b := plateau Q E h) (v := v) hz hh
      (tr.film (X := x.aerial) (v := v) hh le_rfl)
      ((shelfx.forms h).covers.subdomain (Set.subset_iUnion (fun n => U.sees (S n)) n))
      (ur.film (X := y.aerial) (v := v) hh le_rfl)
      ((shelfy.forms h).covers.subdomain (Set.subset_iUnion (fun n => U.sees (T n)) n))
  have rich : Rich ZP G := by
    refine OrderSheet.rich_of_covers fun h => ?_
    rcases le_total 0 h with hh|hh
    · exact ⟨_,cov _ hh⟩
    · exact ⟨⊥,covers_free _ (fun _ _ => hh)⟩
  have op : IsOpen G := isOpen_iUnion (fun _ => (U.isClopen_sees _).isOpen)
  refine ⟨rich, op, fun {h} hh => ?_⟩
  have form := rich.plateau_forms op h
  have le : plateau ZP G h ≤ g h := form.le (cov h hh)
  have ge : g h ≤ plateau ZP G h := by
    rw [← gap_nonpos]
    obtain ⟨r,hr⟩ := tr.film (X := x.aerial) (v := v) hh le_rfl
    obtain ⟨s,hs⟩ := ur.film (X := y.aerial) (v := v) hh le_rfl
    apply le_of_forall_pos_le_add
    intro ε he
    have os : ∀ n, IsOpen (U.sees (S n)) := fun _ => (U.isClopen_sees _).isOpen
    have ot : ∀ n, IsOpen (U.sees (T n)) := fun _ => (U.isClopen_sees _).isOpen
    let δ := ε / (s+r+1)
    have pos : 0 < s+r+1 := by linarith only [hr.nonneg,hs.nonneg]
    have hd : 0 < δ := div_pos he pos
    obtain ⟨n,h1,h2⟩ := ((shelfx.rich.plateau_iUnion os
      (fun _ _ h => U.sees_mono (ms h)) h hd).and
      (shelfy.rich.plateau_iUnion ot (fun _ _ h => U.sees_mono (mt h)) h hd)).exists
    have sx := shelfx.rich.subset (Set.subset_iUnion (fun n => U.sees (S n)) n)
    have sy := shelfy.rich.subset (Set.subset_iUnion (fun n => U.sees (T n)) n)
    have fx := (sx.persistent (os n)).film (X := x.aerial) (v := v) hh le_rfl
    have fy := (sy.persistent (ot n)).film (X := y.aerial) (v := v) hh le_rfl
    have sell := (rect n).sell (hx := hx) (hy := hy) (v := v) hz hh fx (sx.plateau_forms (os n) h)
      fy (sy.plateau_forms (ot n) h)
    have lo := sell.extend form (Set.subset_iUnion (fun n => U.sees (R n)) n)
    refine (gap_anti_right lo _).trans ((e.gap_bound hr hs fx fy).trans
      ((add_le_add (mul_le_mul_of_nonneg_right h1.le hs.nonneg)
        (mul_le_mul_of_nonneg_left h2.le hr.nonneg)).trans ?_))
    have eq : δ * (s+r+1) = ε := div_mul_cancel₀ _ pos.ne'
    linarith only [eq,hd]
  change rk (plateau ZP G h) = _
  rw [le_antisymm le ge]
  unfold g
  rw [← e.duo_nonneg (x := plateau P D) (y := plateau Q E) hh, e.rk_duo tr ur,
    duo_line (a := a) _ _ hh,
    Track.tune, gap, inf_bot_eq, Snapshot.rk_bot, sub_zero]
  · rw [show rk (plateau Q E h) = _ from shelfy.height hh]; ring
  · intro t ht
    rw [Track.tune, gap, inf_bot_eq, Snapshot.rk_bot, sub_zero]
    exact shelfx.height ht

end OAI.NumberTheory.Langlands.LatticeModifications.Capsule
