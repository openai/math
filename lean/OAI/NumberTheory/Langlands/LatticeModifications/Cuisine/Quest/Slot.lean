module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.RenewalWage
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Packed
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Place
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Run
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest.Lap
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Word
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Packing tools
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open PIT Sleeve Supply Cube Filter
open scoped Topology Ac

section

variable {J : Type} {M : Machine J} {s : Station J}
    {I : Type} {U : UFrame I} {B : I → Type} {w : Woof J U B}
    {m : J → Marker} {E : Battery M} {c : ℝ}

section slot
variable {A : J → Tokens} {x : Qty}

lemma swell_slot (h : Slot s A m x E c) :
    Swell M s x (.word A E) (fun _ => x) m c :=
  sticker_swell h.lit h.fare h.tends

lemma slot_rows_at (h : Slot s A m x E c)
    (hw : w.Holds s.U) (pad : 0 ≤ s.pad)
    {d : I → ℝ}
    (hd : ∀ᶠ i in U.f, Tendsto (w.read (Mass s m E) i) (w.inner i).f (𝓝 (d i))) :
    ∀ᶠ i in U.f, Slot (w.station s i) (w.read A i) (w.read m i) x (w.battery E i) (d i) := by
  filter_upwards [sticker_row hw pad h.lit h.fare, hw.iff.mp h.fare, hd] with i l f t
  exact ⟨l,f,t⟩

lemma slot_rows (h : Slot s A m x E c)
    (hw : w.Holds s.U) (pad : 0 ≤ s.pad) :
    ∃ d, Tendsto d U.f (𝓝 c) ∧
      ∀ᶠ i in U.f, Slot (w.station s i) (w.read A i) (w.read m i) x (w.battery E i) (d i) := by
  obtain ⟨d,t,g⟩ := temper_rows hw h.tends
  exact ⟨d,t,slot_rows_at h hw pad g⟩

end slot

variable {n : ℕ} {Y : Fin n → J → Tokens} {P : Battery M}
    {f : ∀ j, StepOp (Y j) P}
    {A : Vtx n → J → Tokens} {x : Vtx n → Qty}

lemma packed_rows (h : Packed s f A m x E c)
    (hw : w.Holds s.U) (pad : 0 ≤ s.pad) :
    ∃ d, Tendsto d U.f (𝓝 c) ∧
      ∀ᶠ i in U.f, Packed (w.station s i) (w.steps f i)
        (fun v => w.read (A v) i) (w.read m i) x (w.battery E i) (d i) := by
  obtain ⟨d,t,g⟩ := temper_rows hw (h.slot ⊥).tends
  refine ⟨d,t,?_⟩
  filter_upwards [eventually_all.mpr (fun v => slot_rows_at (h.slot v) hw pad g),
    hw.iff.mp h.paves, hw.iff.mp h.diamond] with i l p e
  exact ⟨l,p,e⟩

lemma packed_swell (h : Packed s f A m x E c) (v : Vtx n) :
    Swell M s (x v) ((strideBox f A E).obj v) (fun _ => x v) m c :=
  swell_slot (h.slot v)

end

/-! ## Road: readiness for flight way packing -/

open Stereo

variable {I : Type} {n : ℕ} {M : Machine I} {s : Station I}
    {x y : Qty} {A : I → Tokens} {m : I → Marker} {φ : Flight M n}

lemma way_paves (h : φ.Valid s y) (d : ∀ᶠ i in s.U.f, Disjoint (A i) (φ.all i)) :
    ∀ᶠ i in s.U.f, Paves (fun j => φ.Y j i) (fun v => φ.way A v i) := by
  filter_upwards [d, h.gain, h.performs] with i di gain pe
  have key (v) : deg (φ.way A v i) = deg (A i) + (φ.q i).gain v := by
    rw [gain]
    exact (CatWords.add ⟨di.mono_right (φ.fill_sub v i), rfl⟩).symm
  intro v t e
  apply deg_cat
  rw [key, key, (pe v t e).choose, add_assoc, add_sub_cancel]

lemma way_fee (h : φ.Valid s y) (d : ∀ᶠ i in s.U.f, Disjoint (A i) (φ.all i))
    (fee : ∀ᶠ i in s.U.f, (A i).width = x) (v) :
    ∀ᶠ i in s.U.f, (φ.way A v i).width = x + level v • y := by
  filter_upwards [d, fee, eventually_all.mpr h.setup.pay, h.setup.disj] with i di fe fy disj
  rw [Flight.way, Tokens.width_union (di.mono_right (φ.fill_sub v i)), fe]
  congr 1
  funext c
  rw [Tokens.width, fill, Finset.sum_biUnion (by exact fun _ _ _ _ ne => disj ne),
    Pi.smul_apply]
  rw [Finset.sum_filter, level, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  split
  · rw [one_smul]; exact congrFun (fy j) c
  · rw [zero_smul]

lemma white_add (F : Face) (wx : F.White x) (y0 : 0 ≤ y) (ys : F.supports y)
    (l : ℕ) : F.White (x + l • y) where
  supports c h := by rw [Pi.add_apply, Pi.smul_apply, wx.supports _ h, ys _ h, smul_zero, zero_add]
  nonneg := add_nonneg wx.nonneg (nsmul_nonneg y0 _)
  positive r hr := by
    obtain ⟨k,h⟩ := wx.positive r hr
    exact ⟨k, add_pos_of_pos_of_nonneg h (nsmul_nonneg y0 l (r,k))⟩

lemma way_lit (hs : s.Adjusted)
    (h : φ.Valid s y) (steps : ∀ j, ∀ᶠ i in s.U.f, (φ.Y j i).Steps)
    (lit : Sticker.Lit ⟨A,m,x⟩ s)
    (fee : ∀ᶠ i in s.U.f, (A i).width = x) (fit : Fits s A m φ.all) (v) :
    Sticker.Lit ⟨φ.way A v, m, x + level v • y⟩ s := by
  have use := h.setup.usage.mono (Eventually.of_forall (φ.fill_sub v))
  refine sticker_union hs lit (white_add _ lit.white h.setup.nonneg h.setup.approaches.supports _)
    (way_fee h fit.disj fee v) ?_ ?_ use.toAllowed use.spare.roleSpare
  · filter_upwards [eventually_all.mpr steps] with i hi t ht
    obtain ⟨j,_,hjt⟩ := Finset.mem_biUnion.mp ht
    exact hi j t hjt
  · exact fit.before.mono fun _ g => g.mono (φ.fill_sub v _) le_rfl

structure Road (s : Station I) (φ : Flight M n)
    (A : I → Tokens) (m : I → Marker) (x : Qty) (E : Battery M) (c : ℝ) : Prop where
  lit : Sticker.Lit ⟨A,m,x⟩ s
  fee : ∀ᶠ i in s.U.f, (A i).width = x
  fits : Fits s A m φ.all
  tends : Tendsto (Mass s m E) s.U.f (𝓝 c)

namespace Road

variable {E : Battery M} {c : ℝ}

lemma swell (r : Road s φ A m x E c) :
    Swell M s x (.word A E) (fun _ => x) m c :=
  sticker_swell r.lit r.fee r.tends

lemma exists_of (pin : Placeable s m) (hs : s.Adjusted)
    (h : φ.Valid s y)
    (before : ∀ᶠ i in s.U.f, (s.K i).Before (φ.all i) (m i).word)
    (white : s.F.White x) (c0 : 0 ≤ c) :
    ∃ A E, Road s φ A m x E c := by
  obtain ⟨A,l,f,g⟩ := pin.place hs white h.setup.usage.spare.roleSpare before
  obtain ⟨E,t⟩ := mass_exists M s m c0
  exact ⟨A,E,l,f,g,t⟩

lemma packed (r : Road s φ A m x E c)
    (hs : s.Adjusted) (v : Viewer M)
    (h : φ.Valid s y) (steps : ∀ j, ∀ᶠ i in s.U.f, (φ.Y j i).Steps) :
    Packed s φ.f (φ.way A) m (fun t => x + level t • y) E c where
  slot t :=
    { lit := way_lit hs h steps r.lit r.fee r.fits t
      fare := way_fee h r.fits.disj r.fee t
      tends := mass_tensor r.tends h.setup.rank }
  paves := way_paves h r.fits.disj
  diamond := Flight.diamond_way _ v h r.fits.disj E

lemma placed (r : Road s φ A m x E c) : Wage.Placed s φ m x c (.word A E) := by
  refine ⟨⟨_,r.swell⟩, ?_, r.fits.before⟩
  rw [Batch.use_word]
  exact r.fits.disj

end Road

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
