module

public import OAI.NumberTheory.Transcendence.Geo.Cx.BackTower
public import OAI.NumberTheory.Transcendence.Geo.Cx.TowerExact
public import OAI.NumberTheory.Transcendence.Geo.Cx.Cart

/-!
# Exactness criteria for backward towers; cartesian criteria for towers

Backward-tower counterparts of `TowerExact`, with cokernel instead
of kernel edge formulas, and no completeness assumption needed because
we use direct sums.

Also `Tower.Hom.isCart_tot`, `BackTower.Hom.isCart_tot`: a columnwise
cartesian square induces a cartesian square on totalizations.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

namespace BackTower

variable {X : ℕ → Cx} {Y : ℕ → Cx} {T : BackTower X} {U : BackTower Y}
  {i j k : ℤ} {p q : ℕ} {x y : T.tot.E i}

/-! ## Clearing high columns -/

/-- Supported in columns strictly below p. -/
def Below (p : ℕ) (x : T.tot.E i) : Prop := ∀ q, p ≤ q → eval q x = 0

lemma Below.mono (h : Below p x) (hle : p ≤ q) : Below q x :=
  fun _ hq => h _ (hle.trans hq)

lemma below_iff : Below p x ↔ Below (p+1) x ∧ eval p x = 0 := by
  refine ⟨fun h => ⟨h.mono (by omega), h p le_rfl⟩, ?_⟩
  rintro ⟨h,e⟩ q hq
  obtain rfl|hne := eq_or_ne q p
  · exact e
  · exact h _ (by omega)

lemma exists_below (x : T.tot.E i) : ∃ p, Below p x :=
  Filter.eventually_atTop.mp (finite x)

@[simp] lemma below_zero : Below p (0 : T.tot.E i) := fun _ _ => map_zero _

lemma below_bot : Below 0 x ↔ x = 0 :=
  ⟨fun h => tot_ext fun _ => h _ (by omega), fun e => e ▸ below_zero⟩

lemma Below.add (hx : Below p x) (hy : Below p y) : Below p (x+y) :=
  fun q hq => by rw [map_add, hx q hq, hy q hq, add_zero]

lemma Below.sub (hx : Below p x) (hy : Below p y) : Below p (x-y) :=
  fun q hq => by rw [map_sub, hx q hq, hy q hq, sub_zero]

lemma below_entry (T : BackTower X) (p : ℕ) (h : j = bdeg i p) (x : (X p).E j) :
    Below (p+1) (T.entry p h x) :=
  fun _ _ => eval_entry_ne (by omega) h x

lemma Below.leading_d (hx : Below (p+1) x) (h : i+1=j) :
    eval p (T.tot.d h x) = sign p • (X p).d (by bomega) (eval p x) := by
  simp [hx (p+1)]

lemma Below.d (hx : Below p x) (h : i+1=j) : Below p (T.tot.d h x) :=
  fun q hq => by rw [(hx.mono (by omega)).leading_d, hx q hq, map_zero, smul_zero]

lemma Below.cycle (hx : Below (p+1) x) (h : i+1=j) (hd : Below p (T.tot.d h x)) :
    (X p).Cycle (eval p x) := by
  rw [cycle_iff (by bomega : bdeg i p+1 = bdeg j p), ← sign_smul_eq_zero (i := p),
    ← hx.leading_d h]
  exact hd p le_rfl

lemma bdry_eval_d (h : i+1=j) (x : T.tot.E i) (p : ℕ) :
    (X p).Bdry (eval p (T.tot.d h x) -
      (X p).reindex (by bomega) ((T.d p).f _ (eval (p+1) x))) := by
  rw [eval_d, add_sub_cancel_left]
  exact (bdry_d ..).zsmul _

lemma Below.leading_class (hx : Below (p+2) x) (h : i+1=j) (hd : Below p (T.tot.d h x)) :
    (T.d p).H _ ((X (p+1)).cl (eval (p+1) x)) = 0 := by
  have hc := hx.cycle h (hd.mono (by omega))
  rw [Cx.Hom.H_cl _ hc, cl_eq_zero (hc.map _)]
  have e := (bdry_eval_d h x p).neg
  rw [hd p le_rfl, zero_sub, neg_neg, bdry_reindex] at e
  exact e

lemma Below.clear (hx : Below (p+1) x) (hb : (X p).Bdry (eval p x)) (g : j+1=i) :
    ∃ z, Below p (x - T.tot.d g z) := by
  obtain ⟨a,ha⟩ := hb.exists_d_eq (by bomega : bdeg j p+1 = _)
  refine ⟨_, below_iff.mpr ⟨hx.sub ((below_entry _ _ rfl (sign p • a)).d g), ?_⟩⟩
  simp [ha]

/-- Exact at column p+1 after vertical cohomology in degree i. -/
def HExact (T : BackTower X) (p : ℕ) (i : ℤ) : Prop :=
  Function.Exact ((T.d (p+1)).H i) ((T.d p).H i)

lemma Below.clear_succ (hx : Below (p+2) x) (h : i+1=j) (hd : Below p (T.tot.d h x))
    (he : T.HExact p (bdeg i (p+1))) (g : k+1=i) :
    ∃ z, Below (p+1) (x - T.tot.d g z) := by
  obtain ⟨b,hb⟩ := (he _).mp (hx.leading_class h hd)
  obtain ⟨a,ha,rfl⟩ := cl_surj b
  rw [Cx.Hom.H_cl _ ha, eq_comm, cl_eq_cl (hx.cycle h (hd.mono (by omega))) (ha.map _)] at hb
  obtain ⟨z,hz⟩ := (hx.sub (below_entry _ _ rfl ((T.d (p+1)).f _ a))).clear (by simpa) g
  refine ⟨T.entry (p+2) (by bomega) a + z, ?_⟩
  rw [map_add, ← sub_sub, d_entry_succ, ha.d_zero, map_zero, smul_zero, sub_zero]
  exact hz

lemma reduce (h : i+1=j) (hd : Below p (T.tot.d h x))
    (he : ∀ q ≥ p, T.HExact q (bdeg i (q+1))) (g : k+1=i) :
    ∃ z, Below (p+1) (x - T.tot.d g z) := by
  obtain ⟨n,hn⟩ := exists_below x
  have hx : Below (p+1+n) x := hn.mono (by omega)
  clear hn
  induction n generalizing x with
  | zero => exact ⟨0, by simpa⟩
  | succ n ih =>
    rw [show p+1+(n+1) = p+n+2 by omega] at hx
    obtain ⟨w,hw⟩ := hx.clear_succ h (hd.mono (by omega)) (he _ (by omega)) g
    rw [show p+n+1 = p+1+n by omega] at hw
    obtain ⟨z,hz⟩ := ih (by simpa) hw
    exact ⟨w+z, by rwa [map_add, ← sub_sub]⟩

/-! ## Edge -/

lemma injective_ι (T : BackTower X) (i : ℤ) : Function.Injective (T.ι.f i) := by
  intro x y h
  apply (bijective_reindex (by bomega : i = bdeg i 0)).1
  simpa using congrArg (eval 0) h

lemma below_one_iff : Below 1 x ↔ x ∈ Set.range (T.ι.f i) := by
  constructor
  · intro hx
    refine ⟨(X 0).reindex (by bomega) (eval 0 x), ?_⟩
    ext p
    cases p <;> simp
    exact (hx _ (by omega)).symm
  · rintro ⟨_,rfl⟩
    rw [ι_f_apply]
    exact below_entry _ _ _ _

variable (T)

lemma edge_surjective (i : ℤ) (he : ∀ q, T.HExact q (bdeg i (q+1))) :
    Function.Surjective (T.ι.H i) := by
  rw [Cx.Hom.H_surj_iff]
  intro x hx
  obtain ⟨z,hz⟩ := reduce (p := 0) rfl (below_bot.mpr hx) (fun q _ => he q) (sub_add_cancel i 1)
  obtain ⟨a,ha⟩ := below_one_iff.mp hz
  refine ⟨a, T.injective_ι _ ?_, ?_⟩
  · rw [← Cx.Hom.comm, ha, map_sub, hx.d_zero, Cx.d_d, sub_zero, map_zero]
  · rw [ha, sub_right_comm, sub_self, zero_sub]
    exact (bdry_d ..).neg

lemma edge_exact (i : ℤ) (he : ∀ q ≥ 1, T.HExact q (bdeg (i-1) (q+1))) :
    Function.Exact ((T.d 0).H i) (T.ι.H i) := by
  intro c
  constructor
  · obtain ⟨a,ha,rfl⟩ := cl_surj c
    rw [Cx.Hom.H_cl _ ha, cl_eq_zero (ha.map _)]
    rintro ⟨x,hx⟩
    have h := sub_add_cancel i 1
    obtain ⟨z,hz⟩ := reduce h (below_one_iff.mpr ⟨a,hx.symm⟩) he (sub_add_cancel (i-1) 1)
    let y := x - T.tot.d (sub_add_cancel (i-1) 1) z
    have hy : T.tot.d h y = T.ι.f i a := by simp [y,hx]
    let b := (X 1).reindex (by bomega : _ = i) (eval 1 y)
    have hb : (X 1).Cycle b :=
      (cycle_reindex ..).mpr (hz.cycle h (below_one_iff.mpr ⟨_,hy.symm⟩))
    refine ⟨(X 1).cl b, ?_⟩
    rw [Cx.Hom.H_cl _ hb, eq_comm, cl_eq_cl ha (hb.map _),
      ← bdry_reindex (by bomega : i = bdeg i 0)]
    simpa [hy,b] using bdry_eval_d h y 0
  · rintro ⟨_,rfl⟩; simp

lemma edge_high (i : ℤ) (he : ∀ q j, i < j → T.HExact q j) :
    Function.Surjective (T.ι.H i) ∧ Function.Exact ((T.d 0).H i) (T.ι.H i) :=
  ⟨T.edge_surjective i (fun _ => he _ _ (by bomega)),
   T.edge_exact i (fun _ _ => he _ _ (by bomega))⟩

lemma hExact_subsingleton (p : ℕ) (h : Subsingleton ((X (p+1)).H i)) : T.HExact p i :=
  fun _ => ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, by rintro ⟨_,rfl⟩; simp⟩

lemma exact_of_columns (i : ℤ) (h : ∀ p, Subsingleton ((X p).H (bdeg i p))) :
    Subsingleton (T.tot.H i) := by
  have h₀ := h 0
  rw [show bdeg i 0 = i by bomega] at h₀
  exact (T.edge_surjective i (fun _ => T.hExact_subsingleton _ (h _))).subsingleton

lemma acyclic_of_columns (h : ∀ p, (X p).Acyclic) : T.tot.Acyclic :=
  fun i => T.exact_of_columns i (fun p => h p _)

lemma coker_bijective_iff {A B C D : Type*}
    [AddCommGroup C] [AddCommGroup D]
    {u : A → B} {v : B → C} {w : B → D} {f : C →+ D}
    (hs : Function.Surjective v) (he : Function.Exact u v) (h : ∀ x, f (v x) = w x) :
    Function.Bijective f ↔ Function.Surjective w ∧ Function.Exact u w := by
  constructor
  · rintro ⟨hi,hf⟩
    constructor
    · intro y
      obtain ⟨z,rfl⟩ := hf y
      obtain ⟨x,rfl⟩ := hs z
      exact ⟨x, (h x).symm⟩
    · intro x
      rw [← h, ← map_zero f, hi.eq_iff, he x]
  · rintro ⟨hw,hex⟩
    constructor
    · rw [injective_iff_map_eq_zero]
      intro z
      obtain ⟨x,rfl⟩ := hs z
      rw [h, he x, hex x]
      exact id
    · intro y
      obtain ⟨x,rfl⟩ := hw y
      exact ⟨_, h x⟩

lemma bijective_aug_H_iff {Z : Cx} (a : X 0 ⟶ₖ Z) (w : a.comp (T.d 0) = 0)
    (i : ℤ) (he : ∀ q j, i < j → T.HExact q j) :
    Function.Bijective ((T.aug a w).H i) ↔
      Function.Surjective (a.H i) ∧ Function.Exact ((T.d 0).H i) (a.H i) :=
  coker_bijective_iff (T.edge_high i he).1 (T.edge_high i he).2
    (fun x => by simpa [-aug_ι] using Cx.Hom.congr_H (aug_ι a w) x)

lemma qiso_aug_of_column_cohomology {Z : Cx} (a : X 0 ⟶ₖ Z) (w : a.comp (T.d 0) = 0)
    (hs : ∀ i, Function.Surjective (a.H i))
    (hz : ∀ i, Function.Exact ((T.d 0).H i) (a.H i))
    (he : ∀ p i, T.HExact p i) : (T.aug a w).Qiso := fun i =>
  (T.bijective_aug_H_iff a w i (fun _ _ _ => he _ _)).mpr ⟨hs i,hz i⟩

variable {T}

lemma Hom.qiso_tot (f : T.Hom U) (h : ∀ p, (f.app p).Qiso) : f.tot.Qiso := by
  rw [← Cx.fiber.acyclic_iff]
  intro i
  have := f.fiber.acyclic_of_columns (fun p => Cx.fiber.acyclic_iff.mpr (h p)) i
  exact ⟨fun _ _ => (iso_qiso f.totFiber i).1 (Subsingleton.elim ..)⟩

/-! ## Clearing low columns -/

/-- Supported from p up. -/
def From (p : ℕ) (x : T.tot.E i) : Prop := ∀ q, q < p → eval q x = 0

lemma From.mono (h : From p x) (hle : q ≤ p) : From q x :=
  fun _ hq => h _ (hq.trans_le hle)

lemma from_succ : From (p+1) x ↔ From p x ∧ eval p x = 0 := by
  refine ⟨fun h => ⟨h.mono (by omega), h p (by omega)⟩, ?_⟩
  rintro ⟨h,e⟩ q hq
  obtain rfl|hne := eq_or_ne q p
  · exact e
  · exact h _ (by omega)

@[simp] lemma from_bot : From 0 x := fun _ _ => by omega
@[simp] lemma from_zero : From p (0 : T.tot.E i) := fun _ _ => map_zero _

lemma From.add (hx : From p x) (hy : From p y) : From p (x+y) :=
  fun q hq => by rw [map_add, hx q hq, hy q hq, add_zero]

lemma From.sub (hx : From p x) (hy : From p y) : From p (x-y) :=
  fun q hq => by rw [map_sub, hx q hq, hy q hq, sub_zero]

lemma from_entry (T : BackTower X) (p : ℕ) (h : j = bdeg i p) (x : (X p).E j) :
    From p (T.entry p h x) :=
  fun _ hq => eval_entry_ne hq.ne h x

lemma From.d (hx : From (p+1) x) (h : i+1=j) : From p (T.tot.d h x) := by
  intro q hq
  simp [hx q (by omega), hx (q+1) (by omega)]

lemma From.leading (hx : From (p+1) x) (hc : T.tot.Cycle x) :
    (T.d p).f _ (eval (p+1) x) = 0 := by
  simpa [hx p] using congrArg (eval p) (hc.d_zero rfl)

lemma From.clear (hx : From p x) (he : eval p x ∈ Set.range ((T.d p).f _)) (g : j+1=i) :
    ∃ z, From (p+1) z ∧ From (p+1) (x - T.tot.d g z) := by
  obtain ⟨a,ha⟩ := he
  have hz := T.from_entry (p+1) (by bomega : bdeg i p = bdeg j (p+1)) a
  refine ⟨_, hz, from_succ.mpr ⟨hx.sub (hz.d g), ?_⟩⟩
  simp [ha]

lemma From.clear_high (hx : From p x) (hc : T.tot.Cycle x)
    (hp : eval p x ∈ Set.range ((T.d p).f _))
    (he : ∀ q ≥ p, Function.Exact ((T.d (q+1)).f (bdeg i (q+1))) ((T.d q).f _))
    (g : j+1=i) (n : ℕ) :
    ∃ z, From (p+1) z ∧ From (p+n+1) (x - T.tot.d g z) := by
  induction n with
  | zero => exact hx.clear hp g
  | succ n ih =>
    obtain ⟨w,hw,hy⟩ := ih
    obtain ⟨z,hz,e⟩ := hy.clear ((he _ (by omega) _).mp (hy.leading (hc.sub (cycle_d ..)))) g
    exact ⟨w+z, hw.add (hz.mono (by omega)), by rw [map_add, ← sub_sub]; exact e⟩

def FiniteDiagonal (X : ℕ → Cx) (i : ℤ) : Prop :=
  ∃ b, ∀ p > b, Subsingleton ((X p).E (bdeg i p))

lemma finiteDiagonal_of_isLE {b : ℤ} (hb : ∀ p, (X p).IsLE b) (i : ℤ) : FiniteDiagonal X i :=
  ⟨(b-i).toNat, fun _ _ => hb _ _ (by bomega)⟩

lemma From.primitive (hx : From p x) (hc : T.tot.Cycle x) (hf : FiniteDiagonal X i)
    (hp : eval p x ∈ Set.range ((T.d p).f _))
    (he : ∀ q ≥ p, Function.Exact ((T.d (q+1)).f (bdeg i (q+1))) ((T.d q).f _))
    (g : j+1=i) : ∃ z, From (p+1) z ∧ T.tot.d g z = x := by
  obtain ⟨b,hb⟩ := hf
  obtain ⟨z,hz,e⟩ := hx.clear_high hc hp he g b
  refine ⟨z,hz, (sub_eq_zero.mp ?_).symm⟩
  ext q
  obtain h|h := lt_or_ge q (p+b+1)
  · rw [e q h, map_zero]
  · exact (hb q (by omega)).allEq ..

lemma exact_of_rows (T : BackTower X) (i : ℤ) (hf : FiniteDiagonal X i)
    (hs : Function.Surjective ((T.d 0).f i))
    (he : ∀ q, Function.Exact ((T.d (q+1)).f (bdeg i (q+1))) ((T.d q).f _)) :
    Subsingleton (T.tot.H i) := by
  rw [exact_iff]
  intro x hx
  rw [← show bdeg i 0 = i by bomega] at hs
  obtain ⟨z,_,e⟩ := from_bot.primitive hx hf (hs _) (fun _ _ => he _) (sub_add_cancel i 1)
  exact ⟨z,e⟩

/-! ## Horizontal augmentations -/

section
variable {Z : Cx} (a : X 0 ⟶ₖ Z) (w : a.comp (T.d 0) = 0)

lemma surjective_aug (hs : Function.Surjective (a.f i)) :
    Function.Surjective ((T.aug a w).f i) := by
  intro z
  obtain ⟨x,rfl⟩ := hs z
  exact ⟨_, Cx.Hom.congr_f (aug_ι a w) x⟩

lemma exact_aug (g : j+1=i) (hc : T.tot.Cycle x) (hz : (T.aug a w).f i x = 0)
    (hf : FiniteDiagonal X i) (h : Function.Exact ((T.d 0).f i) (a.f i))
    (he : ∀ q, Function.Exact ((T.d (q+1)).f (bdeg i (q+1))) ((T.d q).f _)) :
    ∃ z, T.tot.d g z = x ∧ (T.aug a w).f j z = 0 := by
  rw [aug_f_apply, reindex_eq_zero] at hz
  rw [← show bdeg i 0 = i by bomega] at h
  obtain ⟨z,hz,e⟩ := from_bot.primitive hc hf ((h _).mp hz) (fun _ _ => he _) g
  exact ⟨z,e, by simp [hz 0]⟩

end
end BackTower

/-- If surjective in degree i with kernel exact in degree i+1, then
surjective on H in degree i and injective on H in degree i+1. -/
lemma Hom.surj_inj_of_ker {A : Cx} {B : Cx} (f : A ⟶ₖ B) {i j : ℤ} (g : i+1=j)
    (hs : Function.Surjective (f.f i))
    (he : ∀ x, A.Cycle x → f.f j x = 0 → ∃ z, A.d g z = x ∧ f.f i z = 0) :
    Function.Surjective (f.H i) ∧ Function.Injective (f.H j) := by
  rw [H_surj_iff, H_inj_iff]
  constructor
  · intro y hy
    obtain ⟨x,rfl⟩ := hs y
    obtain ⟨z,hz,e⟩ := he _ (cycle_d g x) (by rw [← f.comm]; exact hy.d_zero g)
    exact ⟨x-z, (cycle_iff g _).mpr (by simp [hz]), by simp [e]⟩
  · intro x hx hb
    obtain ⟨y,hy⟩ := hb.exists_d_eq g
    obtain ⟨w,rfl⟩ := hs y
    obtain ⟨z,hz,_⟩ := he _ (hx.sub (cycle_d g w)) (by rw [map_sub, ← f.comm, hy, sub_self])
    exact (bdry_iff g _).mpr ⟨z+w, by simp [hz]⟩

namespace BackTower

variable {X : ℕ → Cx} {T : BackTower X} {Z : Cx} (a : X 0 ⟶ₖ Z) (w : a.comp (T.d 0) = 0)

lemma qiso_aug_finite (hf : ∀ i, FiniteDiagonal X i)
    (hs : ∀ i, Function.Surjective (a.f i))
    (hz : ∀ i, Function.Exact ((T.d 0).f i) (a.f i))
    (he : ∀ p i, Function.Exact ((T.d (p+1)).f i) ((T.d p).f i)) :
    (T.aug a w).Qiso := by
  have pair {i j : ℤ} (g : i+1=j) := (T.aug a w).surj_inj_of_ker g (surjective_aug a w (hs i))
    (fun _ hc hx => exact_aug a w g hc hx (hf j) (hz j) (fun _ => he _ _))
  exact fun i => ⟨(pair (sub_add_cancel i 1)).2, (pair rfl).1⟩

lemma qiso_aug {b : ℤ} (hb : ∀ p, (X p).IsLE b)
    (hs : ∀ i, Function.Surjective (a.f i))
    (hz : ∀ i, Function.Exact ((T.d 0).f i) (a.f i))
    (he : ∀ p i, Function.Exact ((T.d (p+1)).f i) ((T.d p).f i)) :
    (T.aug a w).Qiso :=
  qiso_aug_finite a w (finiteDiagonal_of_isLE hb) hs hz he

end BackTower

/-! ## Cartesian squares -/

namespace Tower.Hom

variable {A : ℕ → Cx} {B : ℕ → Cx} {C : ℕ → Cx} {D : ℕ → Cx}
  {T : Tower A} {U : Tower B} {V : Tower C} {W : Tower D}
  {t : T.Hom U} {l : T.Hom V} {r : U.Hom W} {b : V.Hom W}

lemma square_app (sq : b.comp l = r.comp t) (p : ℕ) :
    (b.app p).comp (l.app p) = (r.app p).comp (t.app p) :=
  congrArg (fun f => f.app p) sq

lemma square_tot (sq : b.comp l = r.comp t) :
    b.tot.comp l.tot = r.tot.comp t.tot := by rw [← tot_comp, ← tot_comp, sq]

def fiberMap (sq : b.comp l = r.comp t) : t.fiber.Hom b.fiber where
  app p := Cx.fiber.map _ _ (square_app sq p)
  comm _ := by ext <;> simp

@[simp] lemma fiberMap_app (sq : b.comp l = r.comp t) (p : ℕ) :
    (fiberMap sq).app p = Cx.fiber.map _ _ (square_app sq p) := rfl

lemma totFiber_naturality (sq : b.comp l = r.comp t) :
    (fiberMap sq).tot.comp t.totFiber.hom =
      Cx.Hom.comp b.totFiber.hom (Cx.fiber.map _ _ (square_tot sq)) := by
  ext <;> simp

lemma isCart_tot (t : T.Hom U) (l : T.Hom V) (r : U.Hom W) (b : V.Hom W)
    (h : ∀ p, IsCart (t.app p) (l.app p) (r.app p) (b.app p)) :
    IsCart t.tot l.tot r.tot b.tot := by
  have sq : b.comp l = r.comp t := ext fun p => (h p).comm.symm
  exact ⟨(square_tot sq).symm,
    (qiso_iff_square (totFiber_naturality sq) (iso_qiso _) (iso_qiso _)).mpr
      ((fiberMap sq).qiso_tot (fun p => (h p).qiso))⟩

end Tower.Hom

namespace BackTower.Hom

variable {A : ℕ → Cx} {B : ℕ → Cx} {C : ℕ → Cx} {D : ℕ → Cx}
  {T : BackTower A} {U : BackTower B} {V : BackTower C} {W : BackTower D}
  {t : T.Hom U} {l : T.Hom V} {r : U.Hom W} {b : V.Hom W}

lemma square_app (sq : b.comp l = r.comp t) (p : ℕ) :
    (b.app p).comp (l.app p) = (r.app p).comp (t.app p) :=
  congrArg (fun f => f.app p) sq

lemma square_tot (sq : b.comp l = r.comp t) :
    b.tot.comp l.tot = r.tot.comp t.tot := by rw [← tot_comp, ← tot_comp, sq]

def fiberMap (sq : b.comp l = r.comp t) : t.fiber.Hom b.fiber where
  app p := Cx.fiber.map _ _ (square_app sq p)
  comm _ := by ext <;> simp

@[simp] lemma fiberMap_app (sq : b.comp l = r.comp t) (p : ℕ) :
    (fiberMap sq).app p = Cx.fiber.map _ _ (square_app sq p) := rfl

lemma totFiber_naturality (sq : b.comp l = r.comp t) :
    (fiberMap sq).tot.comp t.totFiber.hom =
      Cx.Hom.comp b.totFiber.hom (Cx.fiber.map _ _ (square_tot sq)) := by
  ext <;> simp

lemma isCart_tot (t : T.Hom U) (l : T.Hom V) (r : U.Hom W) (b : V.Hom W)
    (h : ∀ p, IsCart (t.app p) (l.app p) (r.app p) (b.app p)) :
    IsCart t.tot l.tot r.tot b.tot := by
  have sq : b.comp l = r.comp t := ext fun p => (h p).comm.symm
  exact ⟨(square_tot sq).symm,
    (qiso_iff_square (totFiber_naturality sq) (iso_qiso _) (iso_qiso _)).mpr
      ((fiberMap sq).qiso_tot (fun p => (h p).qiso))⟩

end BackTower.Hom
end OAI.NumberTheory.Transcendence.Cx
