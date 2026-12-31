module

public import OAI.NumberTheory.Langlands.Recording.Tests
import OAI.NumberTheory.Langlands.Transverse.Stir
import OAI.NumberTheory.Langlands.TransverseWire
import OAI.NumberTheory.Langlands.TransverseWeight
import OAI.NumberTheory.Langlands.OfCategoryIndependent
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# A rectangular mixer for recording

The transverse stirrer works at once, uniformly for any cut, in particular
the pair consisting of range and kernel of any arrow d. When the ambient
object is a tensor product, the booster and every stir summand factor across
the two sides.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.Transverse.Stir
open scoped Ac
open Recording

variable {C : Ac.{0}} [Tensor C]

local notation "c" => fun X : C => cell X (tUnit C)
local notation "s" => fun (X : C) {n : ℕ} => @seat C _ X (tUnit C) n

variable (X Y : C)

def zip : ∀ n, IsoA (c X n ⊗ₒ c Y n) (c (X ⊗ₒ Y) n)
  | 0 => tLUnit _
  | n+1 => (tInterchange ..).trans ((zip n).tensor (.refl _))

def unzip (n : ℕ) :
    IsoA ((X ⊗ₒ c X n) ⊗ₒ (Y ⊗ₒ c Y n)) ((X ⊗ₒ Y) ⊗ₒ c (X ⊗ₒ Y) n) :=
  (tInterchange ..).trans ((IsoA.refl _).tensor (zip X Y n))

omit [Tensor C] in
theorem slide {A B D : C} {e : IsoA A B} {f : IsoA B D} {g : IsoA A D}
    (h : e.trans f = g) : f = e.symm.trans g := by
  rw [← h]; exact IsoA.ext (by simp)

set_option backward.isDefEq.respectTransparency.types false in
theorem seat_zip : ∀ {n} (i : Fin n), seat (X ⊗ₒ Y) (tUnit C) i =
    (unzip X Y (n-1)).symm.trans (((s X i).tensor (s Y i)).trans (zip X Y n))
  | 0, i => Fin.elim0 i
  | 1, i => by
    dsimp only
    rw [zip, seat, seat, seat]
    apply slide
    unfold unzip tInterchange
    strings!
  | n+2, i => by
    dsimp only
    simp only [seat]
    rw [zip]
    split
    · rw [seat_zip]
      unfold unzip
      erw [zip.eq_2 X Y n]
      unfold tInterchange
      strings!
    · apply slide
      unfold unzip tInterchange
      strings!

open bipro

abbrev L (n : ℕ) := base X (tUnit C) n
abbrev R (n : ℕ) := small X (tUnit C) n

def concat (n : ℕ) : IsoA (L X n ⊗ₒ R Y n) (L (X ⊗ₒ Y) n) :=
  ((tRight _).biproIso _).trans (bipro.iso fun _ => zip X Y _)

variable {n : ℕ}

theorem concat_proj (i : Fin n) :
    (concat X Y n).hom ≫ₐ proj _ i =
      proj _ i ▷ₐ _ ≫ₐ (zip X Y _).hom := by
  dsimp only [concat, IsoA.trans_hom, bipro.iso_hom]
  rw [Mor.seq_assoc, map_proj, AF.biproIso_hom_proj_seq]
  rfl

theorem incl_concat (i : Fin n) :
    incl _ i ≫ₐ (concat X Y n).inv =
      (zip X Y _).inv ≫ₐ incl (fun _ => R X n) i ▷ₐ _ := by
  dsimp only [concat, IsoA.trans_inv, bipro.iso_inv]
  rw [← Mor.seq_assoc, incl_map, Mor.seq_assoc, AF.incl_biproIso_inv]
  rfl

def hub (n : ℕ) : IsoA
    ((X ⊗ₒ L X n) ⊗ₒ (Y ⊗ₒ R Y n))
    ((X ⊗ₒ Y) ⊗ₒ L (X ⊗ₒ Y) n) :=
  (tInterchange ..).trans ((IsoA.refl _).tensor (concat X Y _))

theorem hub_take (e : Fin n → Fin (n+n)) (i : Fin n) :
    (hub X Y n).hom ≫ₐ take _ _ e i =
      take X (tUnit C) e i ⊗ₐ (s Y (e i)).hom ≫ₐ (zip X Y _).hom := by
  have h : (hub X Y n).hom ≫ₐ _ ◁ₐ proj _ i =
      (X ◁ₐ proj _ i) ▷ₐ _ ≫ₐ (unzip X Y _).hom := by
    dsimp only [hub, IsoA.trans_hom, IsoA.tensor]
    rw [Mor.seq_assoc, ← tMap_seq, concat_proj]
    unfold unzip tInterchange
    strings!
  rw [take, ← Mor.seq_assoc, h, Mor.seq_assoc, seat_zip, IsoA.trans_hom, IsoA.symm_hom,
    IsoA.hom_inv_seq]
  unfold take
  strings!

theorem give_hub (e : Fin n → Fin (n+n)) (i : Fin n) :
    give _ _ e i ≫ₐ (hub X Y n).inv =
      (zip X Y _).inv ≫ₐ give X (tUnit C) e i ⊗ₐ (s Y (e i)).inv := by
  have h : _ ◁ₐ incl _ i ≫ₐ (hub X Y n).inv =
      (unzip X Y _).inv ≫ₐ (X ◁ₐ incl (fun _ => R X n) i) ▷ₐ _ := by
    dsimp only [hub, IsoA.trans_inv, IsoA.tensor]
    rw [← Mor.seq_assoc, ← tMap_seq, incl_concat]
    unfold unzip tInterchange
    strings!
  rw [give, Mor.seq_assoc, h, seat_zip, IsoA.trans_inv, IsoA.symm_inv, Mor.seq_assoc,
    IsoA.hom_inv_seq]
  unfold give
  strings!

def boost {I : Type} (A : Room I C) (n : ℕ) : A.Boost where
  extra := ⟨fun i => L (A.left i) n, fun j => R (A.right j) n⟩
  target := ⟨fun i => A.left i ⊗ₒ L (A.left i) n,
    fun j => A.right j ⊗ₒ R (A.right j) n⟩
  left _ := IsoA.refl _
  right _ := IsoA.refl _

def turn [QLinear C] (n : ℕ) :=
  (hub X Y n).hom ≫ₐ stir _ _ n ≫ₐ (hub X Y n).inv

def left [QLinear C] (i j : Fin n) :=
  transfer n j i • (take X (tUnit C) high i ≫ₐ give X (tUnit C) low j)

def right (i j : Fin n) :=
  (s X (high i)).hom ≫ₐ (s X (low j)).inv

theorem qmap [QLinear C] {B D E F : C} (q : ℚ) (f : Mor B D) (g : Mor E F) :
    (q • f) ⊗ₐ g = q • (f ⊗ₐ g) := by
  have split (k : Mor B D) : k ⊗ₐ g = (tRight E).map k ≫ₐ D ◁ₐ g := by
    change _ = k ▷ₐ E ≫ₐ _
    strings
  rw [split, split f, AF.map_qsmul, Mor.qsmul_seq]

theorem turn_sum [QLinear C] (n : ℕ) : turn X Y n =
    ∑ i, ∑ j, left X i j ⊗ₐ right Y i j := by
  simp only [turn, expand, Mor.sum_seq, Mor.seq_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Mor.qsmul_seq, Mor.seq_qsmul, left, right, qmap, Mor.seq_assoc (take ..),
    ← Mor.seq_assoc, hub_take, give_hub, Mor.seq_assoc, IsoA.hom_inv_seq,
    ← tMap_seq]

variable {I : Type} (A : Room I C)

def mixing [QLinear C] (n : ℕ) : (boost A n).target.End :=
  fun i j => turn (A.left i) (A.right j) n

theorem rect [QLinear C] (n : ℕ) :
    (boost A n).target.RectSum _ (mixing A n) (n * n) := by
  refine ⟨Fin n × Fin n, inferInstance,
    fun ij x => left (A.left x) ij.1 ij.2,
    fun ij y => right (A.right y) ij.1 ij.2, by simp, ?_⟩
  funext x y
  simp only [mixing, turn_sum, Finset.sum_apply, Fintype.sum_prod_type]
  rfl

theorem boost_map (D : A.End) (i j : I) (n : ℕ) :
    let e := hub (A.left i) (A.right j) n
    (boost A n).map D i j =
      e.hom ≫ₐ D i j ▷ₐ _ ≫ₐ e.inv := by
  dsimp only [Room.Boost.map]
  let z := concat (A.left i) (A.right j) n
  have h : D i j ▷ₐ (boost A n).extra.pair i j =
      D i j ⊗ₐ (z.hom ≫ₐ z.inv) := by rw [z.hom_inv]; rfl
  rw [h]
  dsimp only [Room.Boost.pairIso, boost, hub]
  strings!

variable {X} {ε : ℝ}

theorem loss [QLinear C] (S : WireSys C) [S.Independent] (d : Mor X X)
    (hx : 0 < S.mass X) (he : √n ≤ ε * n) :
    let f := d ▷ₐ L X n
    S.len.rank f - S.len.rank (f ≫ₐ stir _ _ _ ≫ₐ f) ≤ ε * S.mass (X ⊗ₒ L X n) := by
  intro f
  unfold RawPP.Length.rank
  rw [S.map_seq]
  apply sub_le_iff_le_add.mpr
  refine (S.len.add (_ ≫ₐ f) _).le.trans (add_le_add_left ?_ _)
  unfold f
  rw [S.pre_seq]
  rw [← S.ten.cyl_top (L X n) (X := X), ← S.ten.cyl_map,
    ← S.ten.cyl_bot (L X n) (X := X), ← S.ten.cyl_pre]
  let a := S.map d ⊤
  let t := rk a / S.mass X
  have bal (p : S.pred X) : Balanced S.mass S.ten S.len p (rk p) 0 :=
    WireSys.Flat.balanced fun _ q => S.rk_rect p q
  have eq : t * S.mass X = rk a := div_mul_cancel₀ _ hx.ne'
  apply transverse _ S.weighting S.eval_mass (t := t) _ _ _ _ he
  · exact div_nonneg (S.eval_mass.nonneg a) hx.le
  · exact (div_le_one hx).mpr (S.rk_le_mass a)
  · rw [eq]
    exact bal a
  · have h : S.mass X = rk (S.pre d ⊥) + rk a := by
      have h := S.len.add d ⊤
      rw [top_inf_eq] at h
      exact h
    rw [sub_mul, one_mul, eq, h, add_sub_cancel_right]
    exact bal _

variable [Abel C] [Measured C] [TensorMeasured C]

theorem cell_pos (hx : 0 < len C X) (k : ℕ) : 0 < len C (c X k) := by
  induction k with
  | zero => simp [cell]
  | succ k ih =>
    simp only [cell, len_tObj]
    exact mul_pos ih hx

theorem pos (hn : 0 < n) (ha : A.Pos) : (boost A n).extra.Pos := by
  refine ⟨fun i => ?_, fun j => cell_pos (ha.2 j) _⟩
  change 0 < len C (bipro (fun _ : Fin n => R _ _))
  rw [(weighting_len C).copies, Fintype.card_fin]
  exact mul_pos (Nat.cast_pos.mpr hn) (cell_pos (ha.1 i) _)

theorem loss_len [QLinear C] (d : Mor X X) {W : C}
    (e : IsoA W (X ⊗ₒ L X n)) (hx : 0 < len C X) (he : √n ≤ ε * n) :
    let t := e.hom ≫ₐ stir _ _ _ ≫ₐ e.inv
    let g := e.hom ≫ₐ d ▷ₐ L X n ≫ₐ e.inv
    (len C).rk g - (len C).rk (g ≫ₐ t ≫ₐ g) ≤ ε * len C W := by
  have h := loss (WireSys.ofCategory C) d (by simpa using hx) he
  dsimp only
  simp only [Mor.seq_assoc, IsoA.inv_hom_seq,
    (len C).rk_epic_seq e.hom_epic]
  rw [← Mor.seq_assoc (stir ..), ← Mor.seq_assoc (_ ▷ₐ _) (_ ≫ₐ _),
    Length.rk_seq_monic _ _ e.inv_monic, Length.rk_seq_monic _ _ e.inv_monic,
    (len C).iso e, ← Length.toPP_rank, ← Length.toPP_rank]
  dsimp only at h
  rw [WireSys.mass_ofCategory] at h
  exact h

public theorem hasMixer : HasMixer := by
  constructor
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (ε ^ 2)⁻¹
  have np := lt_trans (by positivity) hn
  have he : √n ≤ ε * n := by
    apply Real.sqrt_le_iff.mpr
    rw [mul_pow]
    refine ⟨by positivity, ?_⟩
    have h := (inv_lt_iff_one_lt_mul₀' (sq_pos_of_pos hε)).mp hn
    rw [pow_two (n : ℝ), ← mul_assoc]
    exact le_mul_of_one_le_left np.le h.le
  use n * n
  intro I C _ _ _ _ _ A D ha
  refine ⟨boost A n, mixing A n, pos A (Nat.cast_pos.mp np) ha, rect A n, fun i j => ?_⟩
  rw [boost_map]
  exact loss_len _ (hub ..) (by
    rw [len_tObj]
    exact mul_pos (ha.1 _) (ha.2 _)) he

end OAI.NumberTheory.Langlands.Transverse.Stir
