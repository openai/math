module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.SegreLB
public import OAI.NumberTheory.Transcendence.Geo.Gauge.Ordinary
public import OAI.NumberTheory.Transcendence.Geo.Betti.ProjectiveCup
import OAI.NumberTheory.Transcendence.Geo.Betti.CupFlip
import OAI.NumberTheory.Transcendence.MixedTate.Cell.Vanish
import OAI.NumberTheory.Transcendence.Geo.Betti.Units

/-!
# Projective hyperplane package

Betti preparation and operations for the Segre argument:

* Choose compatible generators of projective cohomology. With no normalization
  needed here, choose any nonzero rational degree-two generator on the projective
  line; extend compatibly to all projective spaces. Use Künneth with one projective
  factor. `HP` packages complex generators at every degree (powers in even
  nonnegative degrees; zero outside cohomological support).
* For a bundle Cell A, `HP.phi` is external product with such a generator
  from the ground cohomology G(A) to projective cohomology P(A). The definition
  uses a large-rank stabilization trick. In bounded degree, projective space
  of a bundle E maps to projective space of E ⊕ trivial, whose cohomology is
  isomorphic by restriction to projective space of trivial (by Cell induction).
  Thus we have a zig-zag between the original and trivial cases. As we have
  operations in the trivial case using external products, we obtain them on
  P(A) by transport.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry PSpace Cell Function LB MonoidalCategory
open Betti (ProjectiveRanks ProjectiveData ProjectiveCup cupH)

variable {k : Type} [Field k] (s : k →+* ℂ)

abbrev HS (X : SchFT k) := H s (single X)

variable {X Y Z : SchFT k} {i j d n : ℤ}

abbrev pb (i : ℤ) (f : X ⟶ Y) : HS s Y i →ₗ[ℂ] HS s X i :=
  res s i (singleMap f)

abbrev ordinary (X : SchFT k) (i : ℤ) :=
  singleB (Sp.pt s) ℂ i X

lemma ordinary_pb (f : X ⟶ Y) (x) :
    ordinary s X i (pb s i f x) =
      Betti.pullH ℂ (f.an (Sp.pt s)) i (ordinary s Y i x) :=
  singleB_pullB ..

lemma pb_pb (f : X ⟶ Y) (g : Y ⟶ Z) (x) :
    pb s i f (pb s i g x) = pb s i (f ≫ g) x := by
  unfold pb; rw [singleMap_comp, res_comp]

lemma pb_id (x : HS s X i) : pb s i (𝟙 X) x = x := by
  unfold pb; rw [singleMap_id, res_id]

def scalarOne (X : SchFT k) : HS s X 0 :=
  (ordinary s X 0).symm (Betti.constClass _ 1)

lemma ordinary_scalarOne (X : SchFT k) :
    ordinary s X 0 (scalarOne s X) = Betti.constClass _ 1 :=
  LinearEquiv.apply_symm_apply _ _

lemma pb_scalarOne (f : X ⟶ Y) :
    pb s 0 f (scalarOne s Y) = scalarOne s X := by
  apply (ordinary ..).injective
  rw [ordinary_pb, ordinary_scalarOne, Betti.pullH_constClass, ordinary_scalarOne]

def cup (e : i+j=d) : HS s X i →ₗ[ℂ] HS s X j →ₗ[ℂ] HS s X d :=
  ((cupH e).compl₁₂ (ordinary s X i).toLinearMap (ordinary s X j).toLinearMap).compr₂
    (ordinary s X d).symm.toLinearMap

lemma ordinary_cup (e : i+j=d) (x y) :
    ordinary s X d (cup s e x y) = cupH e (ordinary s X i x) (ordinary s X j y) := by
  simp [cup]

lemma pb_cup (f : X ⟶ Y) (e : i+j=d) (x y) :
    pb s d f (cup s e x y) = cup s e (pb s i f x) (pb s j f y) := by
  apply (ordinary ..).injective
  simp only [ordinary_pb, ordinary_cup, Betti.pullH_cupH]

lemma scalarOne_cup (x : HS s X i) : cup s (zero_add i) (scalarOne s X) x = x := by
  apply (ordinary ..).injective
  rw [ordinary_cup, ordinary_scalarOne, Betti.one_cupH]

lemma cup_scalarOne (x : HS s X i) : cup s (add_zero i) x (scalarOne s X) = x := by
  apply (ordinary ..).injective
  rw [ordinary_cup, ordinary_scalarOne, Betti.cupH_one]

lemma cup_assoc {l p : ℤ} (h : i+j=p) (g : j+l=d) (e : p+l=n)
    (x : HS s X i) (y z) :
    cup s e (cup s h x y) z = cup s (show i+d=n by omega) x (cup s g y z) := by
  apply (ordinary ..).injective
  simp only [ordinary_cup]
  exact Betti.cupH_assoc ..

lemma cup_comm (e : i+j=d) (hi : Even i) (x : HS s X i) (y) :
    cup s e x y = cup s (show j+i=d by omega) y x := by
  apply (ordinary ..).injective
  rw [ordinary_cup, ordinary_cup, Betti.cupH_comm]
  obtain ⟨t,h⟩ := hi.mul_right j
  rw [h, Cx.sign_add]
  simp

lemma act_cup [HBFinite] (g : Gauge s) (e : i+j=d) (x : HS s X i) (y) :
    act g _ _ (cup s e x y) = cup s e (act g _ _ x) (act g _ _ y) := by
  apply (ordinary ..).injective
  have aux (j) (z) : ordinary s X j (act g _ _ z) = g.ordinary X j (ordinary s X j z) :=
    (g.ordinary_singleB z).symm
  rw [aux, ordinary_cup, ordinary_cup, g.ordinary_cup, aux, aux]

lemma act_scalarOne [HBFinite] (g : Gauge s) :
    act g _ _ (scalarOne s X) = scalarOne s X := by
  apply (ordinary ..).injective
  exact (g.ordinary_singleB _).symm.trans (by
    change g.ordinary X 0 (ordinary s X 0 _) = _
    rw [ordinary_scalarOne, g.ordinary_const])

def μiso (X Y : SchFT k) : single X ⊗ single Y ≅ single (X.prod Y) :=
  tensorSingleIso (MonoidalCategory.tensor _) X Y

lemma cross_prod (e : i+j=d) (x y) :
    res s d (μiso X Y).inv (cross s e x y) =
      cup s e (pb s i (SFT.fst X Y) x) (pb s j (SFT.snd X Y) y) := by
  apply (ordinary ..).injective
  rw [ordinary_cup, ordinary_pb, ordinary_pb]
  exact singleB_crossB ..

lemma prod_cross (e : i+j=d) (x y) :
    res s d (μiso X Y).hom (cup s e (pb s i (SFT.fst X Y) x) (pb s j (SFT.snd X Y) y)) =
      cross s e x y := by
  rw [← cross_prod, ← res_comp, Iso.hom_inv_id, res_id]

def Slot (r : ℕ) (d : ℤ) : Prop := 0 ≤ d ∧ Even d ∧ d < 2*r

lemma slot_even (r j : ℕ) : Slot r (2*j) ↔ j < r := by
  simp only [Slot, even_two_mul, true_and]; omega

lemma Slot.exists_nat {r : ℕ} (h : Slot r d) : ∃ j : Fin r, d = 2*j.val := by
  rcases h with ⟨h,⟨t,e⟩,l⟩
  exact ⟨⟨t.toNat,by omega⟩,by dsimp; omega⟩

structure HP where
  hp (ι : Type) [Finite ι] (i : ℤ) : H s (PS k ι) i
  zero (ι : Type) [Finite ι] : hp ι 0 = scalarOne s (projSp k ι)
  next (ι : Type) [Finite ι] {i d : ℤ} (hi : 0 ≤ i) (e : i+2=d) :
    hp ι d = cup s e (hp ι i) (hp ι 2)
  natural {ι κ : Type} [Finite ι] [Finite κ] (e : ι ↪ κ) (i : ℤ) :
    res s i (PSMap k e) (hp κ i) = hp ι i
  ne (ι : Type) [Finite ι] (i : ℤ) : hp ι i ≠ 0 ↔ Slot (Nat.card ι) i
  span {ι : Type} [Finite ι] {i : ℤ} (x : H s (PS k ι) i) : ∃ c : ℂ, c • hp ι i = x

lemma embed_fin {ι : Type} [Finite ι] (n : ℕ) (h : n ≤ Nat.card ι) :
    Nonempty (Fin n ↪ ι) := by
  let := Fintype.ofFinite ι
  exact Embedding.nonempty_of_card_le (by simpa [Nat.card_eq_fintype_card] using h)

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

end
end

noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry PSpace Cell Function LB Betti

variable {k : Type} [Field k] (s : k →+* ℂ) {ι κ : Type} [Finite ι] [Finite κ]

namespace Construct

abbrev Coh (ι : Type) [Finite ι] := cohom ℚ ((projSp k ι).pt (Sp.pt s))

abbrev smaller (e : ι ↪ κ) (i) : Coh s κ i →ₗ[ℚ] Coh s ι i :=
  pullH ℚ ((relEmb (Sp k) e).an (Sp.pt s)) i

def power (x : Coh s ι 2) (i : ℤ) : Coh s ι i :=
  if _two : 2 ≤ i then cupH (sub_add_cancel i 2) (power x (i-2)) x
  else if zero : i = 0 then zero.symm ▸ constClass _ 1 else 0
termination_by i.toNat

lemma power_zero (x : Coh s ι 2) : power s x 0 = constClass _ 1 := by rw [power]; rfl

lemma power_next (x : Coh s ι 2) {i d : ℤ} (hi : 0 ≤ i) (e : i+2=d) :
    power s x d = cupH e (power s x i) x := by
  obtain rfl : i = d-2 := by omega
  rw [power, dite_eq_left (by omega)]

lemma power_two (x : Coh s ι 2) : power s x 2 = x := by
  rw [power_next s x le_rfl (zero_add _), power_zero, one_cupH]

lemma smaller_power (e : ι ↪ κ) (x : Coh s κ 2) (i : ℤ) :
    smaller s e i (power s x i) = power s (smaller s e 2 x) i := by
  induction h : i.toNat using Nat.strong_induction_on generalizing i with
  | h _ ih =>
  by_cases two : 2 ≤ i
  · rw [power_next s x _ (sub_add_cancel i 2), power_next s _ _ (sub_add_cancel i 2)]
    · rw [← ih _ (show (i-2).toNat < _ by omega) _ rfl]
      exact pullH_cupH ..
    all_goals omega
  · by_cases z : i=0
    · subst i; rw [power_zero, power_zero]; exact pullH_constClass ..
    · rw [power, dite_eq_right two, dite_eq_right z, map_zero, power, dite_eq_right two, dite_eq_right z]

variable (r : ProjectiveData (Sp.pt s))

include r in
lemma exists_ne (i : ℤ) (h : Slot (Nat.card ι) i) : ∃ x : Coh s ι i, x ≠ 0 := by
  have rank : Module.finrank ℚ (Coh s ι i) = 1 := (r.finrank ι i).trans (ite_eq_left h)
  have : Nontrivial (Coh s ι i) := Module.nontrivial_of_finrank_pos (R := ℚ) (by omega)
  exact _root_.exists_ne 0

include r in
lemma power_ne (c : ProjectiveCup) (x : Coh s ι 2)
    (hx : 2 ≤ Nat.card ι → x ≠ 0) (i) :
    power s x i ≠ 0 ↔ Slot (Nat.card ι) i := by
  constructor
  · intro h
    by_contra ns
    exact h ((r.subsingleton i ns).elim ..)
  · intro h
    obtain ⟨⟨j,hj⟩,rfl⟩ := h.exists_nat
    clear h
    change power s x (2*j) ≠ 0
    induction j with
    | zero =>
      rw [Nat.cast_zero, mul_zero, power_zero]
      intro hz
      obtain ⟨z,hz'⟩ := exists_ne s r (ι := ι) 0 ⟨le_rfl,Even.zero,by omega⟩
      exact hz' ((cupH_one z).symm.trans (by rw [hz,map_zero]))
    | succ j ih =>
      rw [power_next s x (show 0 ≤ (2*j : ℤ) by omega) (by omega)]
      exact c _ _ (by omega) (ih (by omega)) (hx (by omega))

include r in
lemma compatible_one (x : Coh s (Fin 2) 2) (ι : Type) [Finite ι] :
    ∃ z : Coh s ι 2, ∀ e : Fin 2 ↪ ι, smaller s e 2 z = x := by
  cases isEmpty_or_nonempty (Fin 2 ↪ ι)
  · exact ⟨0,fun e => isEmptyElim e⟩
  · rename_i h
    obtain ⟨e⟩ := h
    obtain ⟨z,hz⟩ := r.surjective e 2 x
    exact ⟨z,fun f => (DFunLike.congr_fun (r.pull_eq f e 2) z).trans hz⟩

variable [HBFinite]

include r in
lemma dim (ι : Type) [Finite ι] (i : ℤ) :
    Module.finrank ℂ (H s (PS k ι) i) =
      if 0 ≤ i ∧ Even i ∧ i < 2 * Nat.card ι then 1 else 0 :=
  ((PS k ι).isBaseChange_castB (Sp.pt s) i ℚ ℂ).finrank_eq.trans
    ((singleB (Sp.pt s) ℚ i (projSp k ι)).finrank_eq.trans (r.finrank ι i))

end Construct

open Construct

public lemma hyper_exists [HBFinite] (r : ProjectiveRanks) (c : ProjectiveCup) :
    Nonempty (HP s) := by
  have r := r (Sp.pt s)
  obtain ⟨x,hx⟩ := Construct.exists_ne s r (ι := Fin 2) 2
    ⟨by decide,by decide,by simp⟩
  choose z hz using compatible_one s r x
  have zn (ι) [Finite ι] (h : 2 ≤ Nat.card ι) : z ι ≠ 0 := by
    obtain ⟨e⟩ := embed_fin _ h
    intro eq
    apply hx
    rw [← hz ι e, eq, map_zero]
  have nat (ι κ) [Finite ι] [Finite κ] (e : ι ↪ κ) :
      smaller s e 2 (z κ) = z ι := by
    by_cases h : 2 < 2 * (Nat.card ι : ℤ)
    · obtain ⟨a⟩ := embed_fin (ι := ι) 2 (by omega)
      apply (r.bijective a 2 (by simp)).1
      change smaller s a 2 _ = smaller s a 2 _
      rw [hz, ← hz _ (a.trans e)]
      unfold smaller
      rw [relEmb_trans, SFT.comp_an, pullH_comp_apply]
    · exact (r.subsingleton 2 (fun k => h k.2.2)).elim ..
  let hp (ι) [Finite ι] (i) : H s (PS k ι) i :=
    (ordinary s (projSp k ι) i).symm (extendH ℚ ℂ _ _ (power s (z ι) i))
  have ord (ι) [Finite ι] (i) : ordinary s (projSp k ι) i (hp ι i) =
      extendH ℚ ℂ _ _ (power s (z ι) i) :=
    LinearEquiv.apply_symm_apply _ _
  have ne (ι) [Finite ι] (i) : hp ι i ≠ 0 ↔ Slot (Nat.card ι) i := by
    rw [← map_ne_zero_iff _ (ordinary s (projSp k ι) i).injective, ord,
      map_ne_zero_iff _ (extendH_injective ..)]
    exact power_ne s r c _ (zn _) i
  refine ⟨hp,?_,?_,?_,ne,?_⟩
  · intro ι _
    apply (ordinary ..).injective
    rw [ord,power_zero,extendH_constClass,map_one,ordinary_scalarOne]
  · intro ι _ i d hi e
    apply (ordinary ..).injective
    rw [ord,power_next s _ hi e,extendH_cupH,ordinary_cup,ord,ord,power_two]
  · intro ι κ _ _ e i
    apply (ordinary ..).injective
    change ordinary s _ i (pb s i (relEmb _ e) _) = _
    rw [ordinary_pb,ord,ord,← extendH_pullH]
    congr 1
    exact (smaller_power ..).trans (by rw [nat])
  · intro ι _ i y
    have d := dim s r ι i
    by_cases h : Slot (Nat.card ι) i
    · exact (finrank_eq_one_iff_of_nonzero' _ ((ne _ _).mpr h)).mp (d.trans (ite_eq_left h)) y
    · exact ⟨0,((Module.finrank_zero_iff (R := ℂ)).mp (d.trans (ite_eq_right h))).elim ..⟩

@[expose] public section

namespace HP

variable {s} (p : HP s) {i j d n : ℤ}

lemma mul (hi : 0 ≤ i) (hj : 0 ≤ j) (even : Even j) (e : i+j=d) (ι : Type) [Finite ι] :
    cup s e (p.hp ι i) (p.hp ι j) = p.hp ι d := by
  induction hn : j.toNat using Nat.strong_induction_on generalizing j d with
  | h m ih =>
  by_cases z : j = 0
  · subst j
    obtain rfl : d = i := by omega
    rw [p.zero, cup_scalarOne]
  obtain ⟨t,h⟩ := even
  have j2 : 0 ≤ j-2 := by omega
  rw [p.next ι j2 (sub_add_cancel ..)]
  have ed : i+(j-2)=d-2 := by omega
  rw [← cup_assoc s ed _ (sub_add_cancel ..),
    ih _ (show (j-2).toNat < m by omega) j2 ⟨t-1, by omega⟩ ed rfl]
  exact (p.next _ (by omega) _).symm

lemma hp_zero (h : ¬ Slot (Nat.card ι) i) : p.hp ι i = 0 :=
  not_not.mp (mt (p.ne _ _).mp h)

include p

lemma van (h : ¬ Slot (Nat.card ι) i) : Subsingleton (H s (PS k ι) i) := by
  constructor
  intro x y
  obtain ⟨a,rfl⟩ := p.span x
  obtain ⟨b,rfl⟩ := p.span y
  rw [p.hp_zero h,smul_zero,smul_zero]

lemma surjective (e : ι ↪ κ) (i : ℤ) :
    Surjective (res s i (PSMap k e)) := by
  intro x
  obtain ⟨a,rfl⟩ := p.span x
  exact ⟨a • p.hp κ i,by rw [map_smul,p.natural]⟩

lemma injective (e : ι ↪ κ) (hi : i < 2 * Nat.card ι) :
    Injective (res s i (PSMap k e)) := by
  rw [injective_iff_map_eq_zero ..]
  intro x z
  obtain ⟨a,rfl⟩ := p.span x
  rw [map_smul,p.natural,smul_eq_zero] at z
  rw [smul_eq_zero]
  refine z.imp id (fun hz => p.hp_zero (fun h => ?_))
  exact (p.ne ι i).mpr ⟨h.1,h.2.1,hi⟩ hz

variable [HBFinite]

lemma fixed (g : Gauge s)
    (line : ∀ x, act g (PS k (Fin 2)) 2 x = x)
    (ι : Type) [Finite ι] (i : ℤ) :
    act g _ _ (p.hp ι i) = p.hp ι i := by
  by_cases h : Slot (Nat.card ι) i
  swap
  · rw [p.hp_zero h, map_zero]
  obtain ⟨⟨j,hj⟩,rfl⟩ := h.exists_nat
  clear h
  change act g _ _ (p.hp ι (2*j)) = p.hp ι (2*j)
  induction j with
  | zero =>
    rw [Nat.cast_zero,mul_zero,p.zero,act_scalarOne]
  | succ j ih =>
    rw [p.next ι (show 0 ≤ (2*j : ℤ) by omega) (by omega), act_cup, ih (by omega)]
    congr 1
    obtain ⟨e⟩ := embed_fin (ι := ι) 2 (by omega)
    apply p.injective e (by simp)
    rw [← act_res,line]

end HP

open MonoidalCategory

variable {A B : Cell (SchFT k)} {i j d n : ℤ}

abbrev Floors (A : Cell (SchFT k)) (r : ℕ) (d : ℤ) :=
  ∀ j : Fin r, H s A (d - 2*j.val)

namespace HP

variable {s} (p : HP s)

variable (ι) in
def withHP (e : i+j=d) : H s A i →ₗ[ℂ] H s (A ⊗ PS k ι) d :=
  (Segre.cross s e).flip (p.hp ι j)

lemma withHP_apply (e : i+j=d) (x : H s A i) :
    p.withHP ι e x = Segre.cross s e x (p.hp ι j) := rfl

lemma res_withHP (e : i+j=d) (b : ι ↪ κ) (x : H s A i) :
    res s d (𝟙 A ⊗ₘ PSMap k b) (p.withHP κ e x) = p.withHP ι e x := by
  rw [withHP_apply,withHP_apply,res_cross,res_id,p.natural]

variable (ι) in
lemma withHP_nat (e : i+j=d) (f : A ⟶ B) (x) :
    res s d (f ⊗ₘ 𝟙 _) (p.withHP ι e x) = p.withHP ι e (res s i f x) := by
  rw [withHP_apply,withHP_apply,res_cross,res_id]

variable (ι) in
def kun (A : Cell (SchFT k)) (r : ℕ) (d : ℤ) :
    Floors s A r d →ₗ[ℂ] H s (A ⊗ PS k ι) d where
  toFun x := ∑ j, p.withHP ι (sub_add_cancel ..) (x j)
  map_add' _ _ := by simp [Finset.sum_add_distrib]
  map_smul' _ _ := by simp [Finset.smul_sum]

variable {r : ℕ}

lemma kun_apply (x : Floors s A r d) :
    p.kun ι A r d x = ∑ j, p.withHP ι (sub_add_cancel ..) (x j) := rfl

lemma kun_single (j : Fin r) (x : H s A (d-2*j.val)) :
    p.kun ι A r d (Pi.single j x) = p.withHP ι (sub_add_cancel ..) x := by
  rw [kun_apply,Finset.sum_eq_single j]
  · rw [Pi.single_eq_same]
  · intro a _ ne; rw [Pi.single_eq_of_ne ne, map_zero]
  · simp

variable [KunB]

lemma kun_injective (h : r ≤ Nat.card ι) : Injective (p.kun ι A r d) := by
  rw [injective_iff_map_eq_zero ..]
  intro x hx
  funext j
  have hj : Slot (Nat.card ι) (2*j.val) := (slot_even ..).mpr (by omega)
  have eq := congrArg (kunπB _ ℂ A (PS k ι) (sub_add_cancel d (2*j.val))) hx
  rw [map_zero, kun_apply, map_sum, Finset.sum_eq_single j] at eq
  · rw [withHP_apply, Segre.cross, kunπB_crossB, TensorProduct.tmul_eq_zero_of_field] at eq
    exact eq.resolve_right ((p.ne ι _).mpr hj)
  · intro a _ ne
    rw [withHP_apply, Segre.cross, kunπB_crossB_ne _ _ _ _ (by omega)]
  · simp

lemma kun_surjective
    (big : ∀ j : ℕ, r ≤ j → j < Nat.card ι → Subsingleton (H s A (d-2*j))) :
    Surjective (p.kun ι A r d) := by
  intro x
  induction x using crossB_induction with
  | zero => exact ⟨0,map_zero _⟩
  | add x y hx hy =>
    obtain ⟨x,rfl⟩ := hx; obtain ⟨y,rfl⟩ := hy
    exact ⟨x+y,map_add ..⟩
  | cross a b e x y =>
    by_cases s : Slot (Nat.card ι) b
    swap
    · rw [(p.van s).elim y 0,map_zero]
      exact ⟨0,map_zero _⟩
    obtain ⟨j,rfl⟩ := s.exists_nat
    obtain rfl : a = d-2*j.val := by omega
    by_cases h : r ≤ j.val
    · rw [(big _ h j.isLt).elim x 0,map_zero,LinearMap.zero_apply]
      exact ⟨0,map_zero _⟩
    · obtain ⟨c,rfl⟩ := p.span y
      exact ⟨c • Pi.single (⟨j.val,by omega⟩ : Fin r) x, by
        rw [map_smul,map_smul,kun_single]; rfl⟩

lemma kun_bijective (h : r = Nat.card ι) : Bijective (p.kun ι A r d) :=
  ⟨p.kun_injective (by omega),p.kun_surjective (fun _ _ _ => by omega)⟩

include p in
lemma res_bijective (b : ι ↪ κ)
    (big : ∀ j : ℕ, Nat.card ι ≤ j → Subsingleton (H s A (d-2*j))) :
    Bijective (res s d (𝟙 A ⊗ₘ PSMap k b)) := by
  have hi : Bijective (p.kun κ A (Nat.card ι) d) :=
    ⟨p.kun_injective (Nat.card_le_card_of_injective b b.injective),
     p.kun_surjective (fun _ h _ => big _ h)⟩
  have he : res s d (𝟙 A ⊗ₘ PSMap k b) ∘ (p.kun κ A (Nat.card ι) d) =
      p.kun ι A (Nat.card ι) d := by
    funext x
    simp only [comp_apply, kun_apply, map_sum, res_withHP]
  rw [← hi.of_comp_iff,he]
  exact p.kun_bijective rfl

end HP

lemma low_van (h : ∀ t, i < A.deg t) : Subsingleton (H s A i) :=
  vanish (P := Betti.via (SFT.anFunctor (Sp.pt s)) ℂ) A fun t =>
    cohom_subsingleton_neg (sub_neg.mpr (h t))

end

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

end

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre

open CategoryTheory AlgebraicGeometry Cell LB Function MonoidalCategory

variable {k : Type} [Field k] (s : k →+* ℂ)
variable {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
variable {A B C : BundleCell k} {X Y : Cell (SchFT k)} {i j d : ℤ}

abbrev G (A : BundleCell k) := H s (ground A)
abbrev P (A : BundleCell k) := H s (project A)
abbrev resG (i : ℤ) (f : A ⟶ B) : G s B i →ₗ[ℂ] G s A i := res s i (groundMap f)
abbrev resP (i : ℤ) (f : A ⟶ B) : P s B i →ₗ[ℂ] P s A i := res s i (projectMap f)

lemma res_iso (e : X ≅ Y) (i : ℤ) : Bijective (res s i e.hom) := (isoH s i e).bijective

lemma resG_iso (e : A ≅ B) (i : ℤ) : Bijective (resG s i e.hom) :=
  res_iso s (mapIso (base k) e) i

lemma resP_iso (e : A ≅ B) (i : ℤ) : Bijective (resP s i e.hom) :=
  res_iso s (mapIso (proj k) e) i

lemma resP_comp (f : A ⟶ B) (g : B ⟶ C) (x) :
    resP s i (f ≫ g) x = resP s i f (resP s i g x) := by
  unfold resP projectMap; rw [mapMap_comp,res_comp]

lemma resG_comp (f : A ⟶ B) (g : B ⟶ C) (x) :
    resG s i (f ≫ g) x = resG s i f (resG s i g x) := by
  unfold resG groundMap; rw [mapMap_comp,res_comp]

lemma bijective_resP_comp {f : A ⟶ B} {g : B ⟶ C} :
    Bijective (resP s i (f ≫ g)) ↔ Bijective (resP s i f ∘ resP s i g) :=
  iff_of_eq (congrArg Bijective (funext (resP_comp s f g)))

namespace HP

variable {s} (p : HP s)

variable (ι) in
def plainHP (e : i+j=d) :
    H s X i →ₗ[ℂ] P s (trivialize ι X) d :=
  res s d (plainFrame ι X).hom ∘ₗ p.withHP ι e

lemma plainHP_apply (e : i+j=d) (x : H s X i) :
    p.plainHP ι e x = res s d (plainFrame ι X).hom (p.withHP ι e x) := rfl

lemma plain_wider (e : i+j=d) (b : ι ↪ κ) (x) :
    resP s d (plainWider X b) (p.plainHP κ e x) = p.plainHP ι e x := by
  rw [plainHP_apply,resP,← res_comp,plainFrame_wider,res_comp,res_withHP,plainHP_apply]

variable (ι) in
lemma plain_nat (e : i+j=d) (f : X ⟶ Y) (x) :
    resP s d (trivializeMap ι f) (p.plainHP ι e x) = p.plainHP ι e (res s i f x) := by
  rw [plainHP_apply,resP,← res_comp,plainFrame_nat,res_comp,withHP_nat,plainHP_apply]

variable [KunB]

include p in
lemma plainWider_bijective (e : ι ↪ κ)
    (h : ∀ t, d - 2 * Fintype.card ι < X.deg t) :
    Bijective (resP s d (plainWider X e)) := by
  let a := res s d (plainFrame ι X).hom
  let b := res s d (plainFrame κ X).hom
  have hz : Bijective b := res_iso ..
  apply (hz.of_comp_iff _).mp
  have eqn : resP s d (plainWider X e) ∘ b = a ∘ res s d (𝟙 X ⊗ₘ PSMap k e) := by
    funext x
    simp only [Function.comp_apply,resP,a,b]
    rw [← res_comp,plainFrame_wider,res_comp]
  rw [eqn]
  apply (res_iso ..).comp
  refine p.res_bijective e (fun j hj => low_van s (fun t => ?_))
  rw [Nat.card_eq_fintype_card] at hj
  have := h t
  omega

include p in
lemma side_plain_bijective
    (h : ∀ t, d - 2 * Fintype.card κ < X.deg t) :
    Bijective (resP s d (side κ (trivialize ι X))) := by
  rw [← (resP_iso s (plainHigh ι κ X) d).of_comp_iff, ← bijective_resP_comp,
    side_plainHigh, bijective_resP_comp]
  exact (resP_iso s (mapIso (plain k κ) (groundPlain ι X)) d).comp
    (p.plainWider_bijective _ h)

open Filter

include p in
lemma side_bijective_eventually (A : BundleCell k) (d : ℤ) :
    ∀ᶠ l : ℕ in atTop, Bijective (resP s d (side (Fin l) A)) := by
  let F (l : ℕ) := ConeCoh.via s
    ((mapDG (up k (Fin l))).comp (mapDG (proj k))) d
  let T (l : ℕ) := ConeCoh.via s
    (((mapDG (base k)).comp (mapDG (plain k (Fin l)))).comp (mapDG (proj k))) d
  let t (l : ℕ) (X) : (F l).obj X →ₗ[ℂ] (T l).obj X := resP s d (side (Fin l) X)
  have nat (l) {X Y} (f : X ⟶ Y) (x) :
      (T l).pull f (t l Y x) = t l X ((F l).pull f x) := by
    change resP s d (trivializeMap (Fin l) (groundMap f)) (resP s d (side _ Y) x) =
      resP s d (side _ X) (resP s d (highMap _ f) x)
    rw [← resP_comp, ← resP_comp, side_nat]
  refine rank_induction (fun _ => True)
    (fun X => ∀ᶠ l in atTop, Bijective (resP s d (side (Fin l) X)))
    ?_ ⟨0,trivial⟩ ?_ ?_ A (fun _ => trivial)
  · intro ι _ _ _ X
    obtain ⟨m,hm⟩ := (Set.finite_range X.deg).bddBelow
    filter_upwards [eventually_ge_atTop (d-m+1).toNat] with l hl
    apply p.side_plain_bijective
    intro i
    have := hm (Set.mem_range_self i)
    rw [Fintype.card_fin]
    omega
  · intro X Y e h
    filter_upwards [h] with l b
    exact ConeCoh.transport (F l) (T l) (t l) (nat l) e b
  · intro X Y f a b c g
    filter_upwards [a,b,c,g] with l a b c g
    exact ConeCoh.step (F l) (T l) (t l) (nat l) f a b c g

lemma exists_phi (A : BundleCell k) (e : i+j=d) :
    ∃ φ : G s A i →ₗ[ℂ] P s A d, ∀ᶠ l : ℕ in atTop,
      ∀ x y, resP s d (side (Fin l) A) y = p.plainHP (Fin l) e x →
        resP s d (enterHigh (Fin l) A) y = φ x := by
  obtain ⟨m,b⟩ := (p.side_bijective_eventually A d).exists
  let σ := LinearEquiv.ofBijective _ b
  refine ⟨resP s d (enterHigh (Fin m) A) ∘ₗ σ.symm.toLinearMap ∘ₗ p.plainHP (Fin m) e, ?_⟩
  filter_upwards [eventually_ge_atTop m] with l hl x y hy
  let f := Fin.castLEEmb hl
  rw [← enterHigh_wider A f,resP_comp]
  apply congrArg (resP s d (enterHigh (Fin m) A))
  refine σ.eq_symm_apply.mpr ?_
  change resP s d (side _ A) _ = _
  rw [← resP_comp, side_wider, resP_comp, hy, p.plain_wider]

/-- Operation ℙ-bundle class of degree j. Defined by its image in large rank. -/
def phi (e : i+j=d) : G s A i →ₗ[ℂ] P s A d :=
  (p.exists_phi A e).choose

lemma phi_prop (A : BundleCell k) (e : i+j=d) :
    ∀ᶠ l : ℕ in atTop, ∀ x y,
      resP s d (side (Fin l) A) y = p.plainHP (Fin l) e x →
        resP s d (enterHigh (Fin l) A) y = p.phi e x :=
  (p.exists_phi A e).choose_spec

lemma phi_nat (f : A ⟶ B) (e : i+j=d) (x) :
    resP s d f (p.phi e x) = p.phi e (resG s i f x) := by
  obtain ⟨l,bl,ha,hb⟩ := ((p.side_bijective_eventually B d).and
    ((p.phi_prop A e).and (p.phi_prop B e))).exists
  obtain ⟨y,hy⟩ := bl.2 (p.plainHP (Fin l) e x)
  rw [← hb _ _ hy,← resP_comp,enterHigh_nat,resP_comp]
  apply ha
  rw [← resP_comp, ← side_nat,resP_comp,hy]
  exact p.plain_nat ..

variable (ι) in
lemma phi_plain (e : i+j=d) (x : H s X i) :
    p.phi (A := trivialize ι X) e (res s i (groundPlain ι X).hom x) =
      p.plainHP ι e x := by
  obtain ⟨l,h⟩ := (p.phi_prop (trivialize ι X) e).exists
  rw [← h _ (resP s d (plainHigh ι (Fin l) X).hom (p.plainHP _ e x))]
  · rw [← resP_comp, enterHigh_plainHigh, plain_wider]
  rw [← resP_comp,side_plainHigh,resP_comp,plain_wider,plain_nat]

lemma phi_plain_zero (e : i+j=d) (h : ¬ Slot (Nat.card ι) j)
    (x : G s (trivialize ι X) i) :
    p.phi e x = 0 := by
  obtain ⟨x,rfl⟩ := (res_iso s (groundPlain ι X) i).2 x
  rw [phi_plain, plainHP_apply, withHP_apply, p.hp_zero h, map_zero, map_zero]

end HP

section

variable [HBFinite] {s}

def FixLine (g : Gauge s) : Prop :=
  ∀ x, act g (PS k (Fin 2)) 2 x = x

lemma act_resP (g : Gauge s) (f : A ⟶ B) (x) :
    act g _ _ (resP s d f x) = resP s d f (act g _ _ x) := act_res ..

lemma act_resG (g : Gauge s) (f : A ⟶ B) (x) :
    act g _ _ (resG s d f x) = resG s d f (act g _ _ x) := act_res ..

lemma HP.act_phi [KunB] (p : HP s) {g : Gauge s} (hg : FixLine g) (e : i+j=d)
    (x : G s A i) :
    act g _ _ (p.phi e x) = p.phi e (act g _ _ x) := by
  obtain ⟨l,b,h⟩ := ((p.side_bijective_eventually A d).and (p.phi_prop A e)).exists
  obtain ⟨y,hy⟩ := b.2 (p.plainHP (Fin l) e x)
  rw [← h _ _ hy,act_resP]
  apply h
  rw [← act_resP,hy,plainHP_apply,act_res,withHP_apply,act_cross,p.fixed g hg]
  rfl

end

end OAI.NumberTheory.Transcendence.MixedTate.Modular.Segre
