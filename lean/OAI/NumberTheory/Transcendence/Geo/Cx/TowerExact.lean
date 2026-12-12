module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Tower

/-!
# Exactness and quasi-isomorphisms for product totalizations

* `Tower.exact_of_columns`, `Hom.qiso_tot` -- no boundedness hypotheses.
* `Tower.edge_low` -- if column cohomology vanishes below n, total
  cohomology in degree n maps isomorphically to the kernel of
  `HColumn 0 → HColumn 1`.
* More generally `edge_injective`, `edge_exact` under diagonal
  exactness on column cohomology.
* `qiso_aug_of_column_cohomology` -- exact augmented rows on column cohomology.
* `qiso_aug` -- exact augmented rows, columns uniformly bounded below.

For the first results we use completeness for the decreasing filtration
by columns. For the last we instead clear from high columns to low.
-/

@[expose] public section
noncomputable section

universe u v

namespace OAI.NumberTheory.Transcendence.Cx.Tower

variable {X : ℕ → Cx.{u}} {Y : ℕ → Cx.{v}}
  {T : Tower X} {U : Tower Y}
  {i j k : ℤ} {p q : ℕ}

/-! ## Clearing low columns -/

/-- Supported in columns `p` and above. -/
def InFil (p : ℕ) (x : T.tot.E i) : Prop := ∀ q, q < p → eval q x = 0

variable {x y : T.tot.E i}

lemma InFil.mono (h : InFil p x) (hle : q ≤ p) : InFil q x :=
  fun _ hq => h _ (hq.trans_le hle)

lemma inFil_succ : InFil (p+1) x ↔ InFil p x ∧ eval p x = 0 := by
  refine ⟨fun h => ⟨h.mono (by omega), h p (by omega)⟩, ?_⟩
  rintro ⟨h,e⟩ q hq
  obtain rfl|hne := eq_or_ne q p
  · exact e
  · exact h _ (by omega)

@[simp] lemma inFil_bot : InFil 0 x := fun _ _ => by omega
@[simp] lemma inFil_zero : InFil p (0 : T.tot.E i) := fun _ _ => map_zero _

lemma InFil.add (hx : InFil p x) (hy : InFil p y) : InFil p (x+y) :=
  fun q hq => by rw [map_add, hx q hq, hy q hq, add_zero]

lemma InFil.sub (hx : InFil p x) (hy : InFil p y) : InFil p (x-y) :=
  fun q hq => by rw [map_sub, hx q hq, hy q hq, sub_zero]

lemma inFil_entry (T : Tower X) (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    InFil p (T.entry p h x) :=
  fun _ hq => eval_entry_ne hq.ne h x

lemma InFil.leading_d (hx : InFil p x) (h : i+1=j) :
    eval p (T.tot.d h x) = sign p • (X p).d (by vomega) (eval p x) := by
  cases p with
  | zero => simp
  | succ p => simp [hx p]

lemma InFil.d (hx : InFil p x) (h : i+1=j) : InFil p (T.tot.d h x) := by
  intro q hq
  rw [(hx.mono hq.le).leading_d, hx q hq, map_zero, smul_zero]

lemma InFil.cycle (hx : InFil p x) (hc : T.tot.Cycle x) :
    (X p).Cycle (eval p x) := by
  have e := hx.leading_d rfl
  rw [hc.d_zero, map_zero, eq_comm, sign_smul_eq_zero] at e
  exact (cycle_iff (by vomega : vdeg i p+1 = vdeg (i+1) p) _).mpr e

lemma bdry_d_eval (hc : T.tot.Cycle x) (p : ℕ) :
    (X (p+1)).Bdry ((T.d p).f _ (eval p x)) := by
  have e := congrArg (eval (p+1)) (hc.d_zero rfl)
  rw [eval_succ_d, map_zero, sub_eq_zero] at e
  rw [← bdry_reindex (by vomega : vdeg i p = vdeg (i+1) (p+1)), e]
  exact (bdry_d ..).zsmul _

lemma InFil.leading_class (hx : InFil p x) (hc : T.tot.Cycle x) :
    (T.d p).H _ ((X p).cl (eval p x)) = 0 := by
  have hy := hx.cycle hc
  rw [Cx.Hom.H_cl _ hy, cl_eq_zero (hy.map _)]
  exact bdry_d_eval hc p

lemma d_entry_cycle (T : Tower X) (g : i+1=k)
    (h : j = vdeg i p) {a : (X p).E j} (ha : (X p).Cycle a) :
    T.tot.d g (T.entry p h a) = T.entry (p+1) (by vomega) ((T.d p).f _ a) := by
  simp [d_entry, ha.d_zero]

lemma InFil.clear (hx : InFil p x) (hb : (X p).Bdry (eval p x)) (g : j+1=i) :
    ∃ z, InFil p z ∧ InFil (p+1) (x - T.tot.d g z) := by
  obtain ⟨a,ha⟩ := hb.exists_d_eq (by vomega : vdeg j p + 1 = _)
  have hz := inFil_entry T p (i := j) rfl (sign p • a)
  refine ⟨_, hz, inFil_succ.mpr ⟨hx.sub (hz.d g), ?_⟩⟩
  rw [map_sub, hz.leading_d]
  simp [ha]

/-- Clearing the leading column, using exactness after vertical cohomology.
Costs one column of precision in the primitive. -/
lemma InFil.clear_succ (hx : InFil (p+1) x) (hc : T.tot.Cycle x)
    (he : Function.Exact ((T.d p).H (vdeg i (p+1))) ((T.d (p+1)).H _)) (g : j+1=i) :
    ∃ z, InFil p z ∧ InFil (p+2) (x - T.tot.d g z) := by
  obtain ⟨a,ha⟩ := (he _).mp (hx.leading_class hc)
  obtain ⟨b,hb,rfl⟩ := cl_surj a
  rw [Cx.Hom.H_cl _ hb, eq_comm, cl_eq_cl (hx.cycle hc) (hb.map _)] at ha
  let w := T.entry p (by vomega : vdeg i (p+1) = vdeg j p) b
  have dw : T.tot.d g w = T.entry (p+1) rfl ((T.d p).f _ b) := d_entry_cycle T g _ hb
  obtain ⟨z,hz,e⟩ := (hx.sub (inFil_entry _ _ (i := i) rfl ((T.d p).f _ b))).clear
    (by simpa) g
  refine ⟨w+z, (inFil_entry _ _ _ _).add (hz.mono (by omega)), ?_⟩
  rw [map_add, ← sub_sub, dw]
  exact e

/-- Completeness. -/
lemma complete (p : ℕ) (z : ℕ → T.tot.E i) (h : ∀ n, InFil (p+n) (z (n+1)-z n)) :
    ∃ y, ∀ n, InFil (p+n) (y - z n) := by
  have aux (n q : ℕ) (hq : q < p+n) (m : ℕ) (hm : n ≤ m) :
      eval q (z m) = eval q (z n) := by
    induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m _ ih =>
      rw [← ih, ← sub_eq_zero, ← map_sub]
      exact h m q (by omega)
  refine ⟨T.pack (fun q => eval q (z (q+1))), ?_⟩
  intro n q hq
  rw [map_sub, eval_pack, sub_eq_zero,
    ← aux n q hq (max n (q+1)) (by omega),
    aux (q+1) q (by omega) (max n (q+1)) (by omega)]

lemma separated (p : ℕ) (h : ∀ n, InFil (p+n) x) : x = 0 := by
  ext q
  rw [h (q+1) q (by omega), map_zero]

lemma InFil.primitive (hx : InFil (p+1) x) (hc : T.tot.Cycle x)
    (he : ∀ q ≥ p, Function.Exact ((T.d q).H (vdeg i (q+1))) ((T.d (q+1)).H _))
    (g : j+1=i) :
    ∃ z, InFil p z ∧ T.tot.d g z = x := by
  let S (n : ℕ) := {z : T.tot.E j // InFil (p+n+1) (x - T.tot.d g z)}
  let s0 : S 0 := ⟨0, by simpa⟩
  have step (n : ℕ) (s : S n) : ∃ t : S (n+1), InFil (p+n) (t.1 - s.1) := by
    obtain ⟨w,hw,h⟩ := s.2.clear_succ (hc.sub (cycle_d ..)) (he _ (by omega)) g
    refine ⟨⟨s.1+w, ?_⟩, by simpa⟩
    rw [map_add, ← sub_sub]
    exact h
  choose f hf using step
  let z (n : ℕ) : S n := Nat.rec s0 f n
  obtain ⟨y,hy⟩ := complete p (fun n => (z n).1) (fun n => hf n (z n))
  refine ⟨y, ?_, ?_⟩
  · have h : InFil p (y-0) := hy 0
    simpa using h
  · symm
    rw [← sub_eq_zero]
    apply separated p
    intro n
    have h := ((z n).2.mono (Nat.le_succ _)).sub ((hy n).d g)
    rw [map_sub, sub_sub_sub_cancel_right] at h
    exact h

lemma InFil.primitive' (hx : InFil p x) (hc : T.tot.Cycle x)
    (hb : (X p).Bdry (eval p x))
    (he : ∀ q ≥ p, Function.Exact ((T.d q).H (vdeg i (q+1))) ((T.d (q+1)).H _))
    (g : j+1=i) :
    ∃ z, InFil p z ∧ T.tot.d g z = x := by
  obtain ⟨w,hw,h⟩ := hx.clear hb g
  obtain ⟨z,hz,e⟩ := h.primitive (hc.sub (cycle_d ..)) he g
  exact ⟨z+w, hz.add hw, by rw [map_add, e, sub_add_cancel]⟩

lemma lift_leading (T : Tower X) {p : ℕ} (h : j = vdeg i p)
    {a : (X p).E j} (ha : (X p).Cycle a) (hb : (X (p+1)).Bdry ((T.d p).f _ a))
    (he : ∀ q ≥ p+1, Function.Exact ((T.d q).H (vdeg (i+1) (q+1))) ((T.d (q+1)).H _)) :
    ∃ x : T.tot.E i, InFil p x ∧ T.tot.Cycle x ∧ eval p x = (X p).reindex h a := by
  have e := T.d_entry_cycle rfl h ha
  have hy : InFil (p+1) (T.tot.d rfl (T.entry p h a)) := e ▸ inFil_entry _ _ _ _
  obtain ⟨z,hz,ez⟩ := hy.primitive' (cycle_d ..) (by simpa [e]) he (rfl (a := i+1))
  refine ⟨T.entry p h a - z, (inFil_entry _ _ _ _).sub (hz.mono (by omega)), ?_, ?_⟩
  · rw [Cycle, map_sub, ez, sub_self]
  · simp [hz p (by omega)]

/-! ## Edge and column criteria -/

variable (T)

lemma edge_injective (i : ℤ)
    (he : ∀ q, Function.Exact ((T.d q).H (vdeg i (q+1))) ((T.d (q+1)).H _)) :
    Function.Injective (T.π.H i) := by
  rw [Cx.Hom.H_inj_iff]
  intro x hx hb
  rw [π_f_apply, bdry_reindex] at hb
  obtain ⟨z,_,e⟩ := inFil_bot.primitive' hx hb (fun q _ => he q) (sub_add_cancel i 1)
  exact ⟨z,e⟩

lemma edge_exact (i : ℤ)
    (he : ∀ q ≥ 1, Function.Exact ((T.d q).H (vdeg (i+1) (q+1))) ((T.d (q+1)).H _)) :
    Function.Exact (T.π.H i) ((T.d 0).H i) := by
  intro a
  constructor
  · obtain ⟨b,hb,rfl⟩ := cl_surj a
    rw [Cx.Hom.H_cl _ hb, cl_eq_zero (hb.map _)]
    intro h
    obtain ⟨x,_,hx,e⟩ := T.lift_leading (by vomega : i = vdeg i 0) hb h he
    exact ⟨T.tot.cl x, by simp [hx,e]⟩
  · rintro ⟨_,rfl⟩; simp

lemma exact_H_subsingleton (p : ℕ) (h : Subsingleton ((X (p+1)).H i)) :
    Function.Exact ((T.d p).H i) ((T.d (p+1)).H i) :=
  fun _ => ⟨fun _ => ⟨0, Subsingleton.elim ..⟩, by rintro ⟨_,rfl⟩; simp⟩

lemma edge_low (i : ℤ) (h : ∀ p j, j < i → Subsingleton ((X p).H j)) :
    Function.Injective (T.π.H i) ∧ Function.Exact (T.π.H i) ((T.d 0).H i) :=
  ⟨T.edge_injective i (fun _ => T.exact_H_subsingleton _ (h _ _ (by vomega))),
   T.edge_exact i (fun _ _ => T.exact_H_subsingleton _ (h _ _ (by vomega)))⟩

lemma exact_of_columns (i : ℤ) (h : ∀ p, Subsingleton ((X p).H (vdeg i p))) :
    Subsingleton (T.tot.H i) := by
  have h0 := h 0
  rw [show vdeg i 0 = i by vomega] at h0
  exact ⟨fun _ _ => T.edge_injective i (fun _ => T.exact_H_subsingleton _ (h _))
    (Subsingleton.elim ..)⟩

lemma acyclic_of_columns (h : ∀ p, (X p).Acyclic) : T.tot.Acyclic :=
  fun i => T.exact_of_columns i (fun p => h p _)

lemma qiso_aug_of_column_cohomology {Z : Cx} (a : Z ⟶ₖ X 0) (w : (T.d 0).comp a = 0)
    (hi : ∀ i, Function.Injective (a.H i))
    (hz : ∀ i, Function.Exact (a.H i) ((T.d 0).H i))
    (hs : ∀ p i, Function.Exact ((T.d p).H i) ((T.d (p+1)).H i)) :
    (T.aug a w).Qiso := by
  intro i
  have e x : T.π.H i ((T.aug a w).H i x) = a.H i x := by
    simpa [-π_aug] using Cx.Hom.congr_H (π_aug a w) x
  constructor
  · intro x y h
    exact hi i (by rw [← e, ← e, h])
  · intro y
    obtain ⟨x,hx⟩ := (hz i _).mp (T.d_π_H y)
    exact ⟨x, T.edge_injective i (fun _ => hs _ _) ((e x).trans hx)⟩

variable {T}

lemma Hom.qiso_tot (f : T.Hom U) (h : ∀ p, (f.app p).Qiso) : f.tot.Qiso := by
  rw [← Cx.fiber.acyclic_iff]
  intro i
  have := f.fiber.acyclic_of_columns (fun p => Cx.fiber.acyclic_iff.mpr (h p)) i
  exact ⟨fun _ _ => (iso_qiso f.totFiber i).1 (Subsingleton.elim ..)⟩

/-! ## Clearing high columns -/

/-- Supported in columns 0 to p. -/
def Ends (p : ℕ) (x : T.tot.E i) : Prop := ∀ q, p < q → eval q x = 0

lemma Ends.mono (hx : Ends p x) (hle : p ≤ q) : Ends q x :=
  fun _ h => hx _ (hle.trans_lt h)

lemma ends_iff : Ends p x ↔ Ends (p+1) x ∧ eval (p+1) x = 0 := by
  refine ⟨fun h => ⟨h.mono (by omega), h _ (by omega)⟩, ?_⟩
  rintro ⟨h,e⟩ q hq
  obtain rfl|hne := eq_or_ne q (p+1)
  · exact e
  · exact h _ (by omega)

@[simp] lemma ends_zero : Ends p (0 : T.tot.E i) := fun _ _ => map_zero _

lemma Ends.sub (hx : Ends p x) (hy : Ends p y) : Ends p (x-y) :=
  fun q hq => by rw [map_sub, hx q hq, hy q hq, sub_zero]

lemma ends_entry (T : Tower X) (p : ℕ) (h : j = vdeg i p) (x : (X p).E j) :
    Ends p (T.entry p h x) :=
  fun _ hq => eval_entry_ne hq.ne' h x

lemma Ends.d (hx : Ends p x) (g : i+1=j) : Ends (p+1) (T.tot.d g x) := by
  intro q hq
  cases q with
  | zero => omega
  | succ q => simp [hx q (by omega), hx (q+1) (by omega)]

lemma Ends.leading (hx : Ends p x) (g : i+1=j) (hd : Ends p (T.tot.d g x)) :
    (T.d p).f _ (eval p x) = 0 := by
  simpa [hx (p+1)] using hd (p+1) (by omega)

lemma Ends.clear (hx : Ends (p+1) x) (hd : Ends (p+1) (T.tot.d rfl x))
    (he : Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) (g : j+1=i) :
    ∃ z, Ends p z ∧ Ends p (x - T.tot.d g z) := by
  obtain ⟨a,ha⟩ := (he _).mp (hx.leading _ hd)
  have hz := T.ends_entry p (by vomega : vdeg i (p+1) = vdeg j p) a
  refine ⟨_, hz, ends_iff.mpr ⟨hx.sub (hz.d g), ?_⟩⟩
  simp [ha]

lemma Ends.reduce (hx : Ends q x) (hd : Ends p (T.tot.d rfl x))
    (he : ∀ r ≥ p, Function.Exact ((T.d r).f (vdeg i (r+1))) ((T.d (r+1)).f _)) (g : j+1=i) :
    ∃ z, Ends p (x - T.tot.d g z) := by
  induction q generalizing x with
  | zero =>
    exact ⟨0, by simpa using hx.mono (Nat.zero_le p)⟩
  | succ q ih =>
    rcases le_or_gt p q with h|h
    · obtain ⟨w,_,hw⟩ := hx.clear (hd.mono (by omega)) (he q h) g
      obtain ⟨z,hz⟩ := ih hw (by simpa)
      exact ⟨w+z, by rwa [map_add, ← sub_sub]⟩
    · exact ⟨0, by simpa using hx.mono h⟩

def FiniteDiagonal (X : ℕ → Cx) (i : ℤ) : Prop :=
  ∃ b, ∀ p > b, Subsingleton ((X p).E (vdeg i p))

lemma FiniteDiagonal.ends (hf : FiniteDiagonal X i) (x : T.tot.E i) : ∃ p, Ends p x := by
  obtain ⟨b,hb⟩ := hf
  exact ⟨b, fun _ h => (hb _ h).allEq ..⟩

lemma finiteDiagonal_of_isGE {b : ℤ} (hb : ∀ p, (X p).IsGE b) (i : ℤ) : FiniteDiagonal X i :=
  ⟨(i-b).toNat, fun _ _ => hb _ _ (by vomega)⟩

lemma exact_of_rows (T : Tower X) (i : ℤ) (hf : FiniteDiagonal X i)
    (hz : Function.Injective ((T.d 0).f i))
    (he : ∀ p, Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) :
    Subsingleton (T.tot.H i) := by
  rw [exact_iff]
  intro x hx
  obtain ⟨p,hp⟩ := hf.ends x
  obtain ⟨z,hy⟩ := hp.reduce (p := 0) (by rw [hx.d_zero]; exact ends_zero)
    (fun p _ => he p) (sub_add_cancel i 1)
  refine ⟨z, (sub_eq_zero.mp ?_).symm⟩
  ext q
  rw [map_zero]
  cases q with
  | zero =>
    rw [← show vdeg i 0 = i by vomega] at hz
    apply hz
    rw [hy.leading rfl (by simp [hx.d_zero]), map_zero]
  | succ q => exact hy _ (by omega)

/-! ## Horizontal augmentations -/

section
variable {Z : Cx} (a : Z ⟶ₖ X 0) (w : (T.d 0).comp a = 0)

lemma injective_aug (hi : Function.Injective (a.f i)) : Function.Injective ((T.aug a w).f i) := by
  intro b c e
  apply hi
  rw [← π_aug a w, Cx.Hom.comp_f, AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, e]

lemma ends_aug (b : Z.E i) : Ends 0 ((T.aug a w).f i b) := by rw [aug_f_apply]; exact ends_entry _ _ _ _

lemma lift_aug (hd : Ends 0 (T.tot.d rfl x)) (hf : FiniteDiagonal X i)
    (hz : Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p, Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) :
    ∃ b, T.tot.Bdry (x - (T.aug a w).f i b) := by
  obtain ⟨p,hp⟩ := hf.ends x
  obtain ⟨z,hy⟩ := hp.reduce hd (fun p _ => he p) (sub_add_cancel i 1)
  let y := x - T.tot.d (sub_add_cancel i 1) z
  have e := hy.leading rfl (by simpa)
  obtain ⟨b,hb⟩ := (hz (T.π.f i y)).mp (by rw [π_f_apply, Cx.Hom.f_reindex, e, map_zero])
  have hy' : (T.aug a w).f i b = y := by
    ext q
    cases q with
    | zero => simp [hb]
    | succ q => rw [ends_aug a w b _ (by omega), hy _ (by omega)]
  exact ⟨b, z, by rw [hy']; simp [y]⟩

lemma surj_aug_H (i : ℤ) (hf : FiniteDiagonal X i)
    (hi : Function.Injective (a.f (i+1))) (hz : Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p, Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) :
    Function.Surjective ((T.aug a w).H i) := by
  rw [Cx.Hom.H_surj_iff]
  intro x hx
  obtain ⟨b,hb⟩ := lift_aug a w (x := x) (by simp [hx.d_zero]) hf hz he
  refine ⟨b, ?_, by simpa using hb.neg⟩
  have e := hb.cycle.d_zero rfl
  rw [map_sub, hx.d_zero, (T.aug a w).comm, sub_eq_zero] at e
  exact injective_aug a w hi (by rw [← e, map_zero])

lemma inj_aug_H (g : i+1=j) (hf : FiniteDiagonal X i)
    (hi : Function.Injective (a.f j)) (hz : Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p, Function.Exact ((T.d p).f (vdeg i (p+1))) ((T.d (p+1)).f _)) :
    Function.Injective ((T.aug a w).H j) := by
  subst j
  rw [Cx.Hom.H_inj_iff]
  intro b _ hb
  obtain ⟨x,hx⟩ := hb.exists_d_eq rfl
  obtain ⟨c,hc⟩ := lift_aug a w (x := x) (by rw [hx]; exact ends_aug a w b) hf hz he
  have e := hc.cycle.d_zero rfl
  rw [map_sub, hx, (T.aug a w).comm, sub_eq_zero] at e
  exact (bdry_iff rfl _).mpr ⟨c, injective_aug a w hi e.symm⟩

lemma qiso_aug_finite (hf : ∀ i, FiniteDiagonal X i)
    (hi : ∀ i, Function.Injective (a.f i))
    (hz : ∀ i, Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p i, Function.Exact ((T.d p).f i) ((T.d (p+1)).f i)) :
    (T.aug a w).Qiso := fun i =>
  ⟨inj_aug_H a w (sub_add_cancel i 1) (hf _) (hi _) (hz _) (fun _ => he _ _),
   surj_aug_H a w i (hf _) (hi _) (hz _) (fun _ => he _ _)⟩

lemma qiso_aug {b : ℤ} (hb : ∀ p, (X p).IsGE b)
    (hi : ∀ i, Function.Injective (a.f i))
    (hz : ∀ i, Function.Exact (a.f i) ((T.d 0).f i))
    (he : ∀ p i, Function.Exact ((T.d p).f i) ((T.d (p+1)).f i)) :
    (T.aug a w).Qiso :=
  qiso_aug_finite a w (finiteDiagonal_of_isGE hb) hi hz he

end

/-! ## Horizontal and vertical homotopies -/

/-- A row-wise homotopy by vertical cochain maps. -/
structure RowHomotopy (f g : T.Hom U) where
  s (p : ℕ) : X (p+1) ⟶ₖ Y p
  zero : (s 0).comp (T.d 0) = f.app 0 - g.app 0
  succ (p : ℕ) : (s (p+1)).comp (T.d (p+1)) =
    f.app (p+1) - g.app (p+1) - (U.d p).comp (s p)

/-- A column-wise homotopy compatible with horizontal transitions. -/
structure ColHomotopy (f g : T.Hom U) where
  app (p : ℕ) : Homotopy (f.app p) (g.app p)
  comm (p : ℕ) (i : ℤ) (x : (X p).E i) :
    (app (p+1)).s i ((T.d p).f i x) = (U.d p).f _ ((app p).s i x)

variable {f g : T.Hom U}

def RowHomotopy.tot (H : RowHomotopy f g) : Homotopy f.tot g.tot where
  s _ := U.packAdd fun p => ((Y p).reindex (by vomega)).comp
    (((H.s p).f _).comp (eval (p+1)))
  s_d h x := by
    ext p
    cases p with
    | zero =>
      have e := Cx.Hom.congr_f H.zero (eval 0 x)
      simp at e
      simp [e, ← Cx.Hom.comm]
    | succ p =>
      have e := Cx.Hom.congr_f (H.succ p) (eval (p+1) x)
      simp at e
      simp [e, ← Cx.Hom.comm]
      rw [sub_sub_eq_add_sub, sub_add_eq_add_sub]

def ColHomotopy.tot (H : ColHomotopy f g) : Homotopy f.tot g.tot where
  s _ := U.packAdd fun p => sign p • (((Y p).reindex (by vomega)).comp
    (((H.app p).s _).comp (eval p)))
  s_d h x := by
    ext p
    cases p <;> simp [H.comm, Homotopy.s_d, smul_sub]
    rw [sub_right_comm, sub_sub]

@[simp] lemma RowHomotopy.eval_tot_s (H : RowHomotopy f g) (p : ℕ) (x : T.tot.E i) :
    eval p (H.tot.s _ x) =
      (Y p).reindex (by vomega) ((H.s p).f _ (eval (p+1) x)) := rfl

@[simp] lemma ColHomotopy.eval_tot_s (H : ColHomotopy f g) (p : ℕ) (x : T.tot.E i) :
    eval p (H.tot.s _ x) =
      sign p • (Y p).reindex (by vomega) ((H.app p).s _ (eval p x)) := rfl

/-! ## Splittings -/

variable {Z : Cx}

/-- Horizontal splitting of an augmented tower; use in conjunction with
`w : (T.d 0).comp a = 0`. -/
structure Splitting (T : Tower X) (a : Z ⟶ₖ X 0) where
  r : X 0 ⟶ₖ Z
  s (p : ℕ) : X (p+1) ⟶ₖ X p
  retract : r.comp a = Cx.Hom.id _
  zero : (s 0).comp (T.d 0) = Cx.Hom.id _ - a.comp r
  succ (p : ℕ) : (s (p+1)).comp (T.d (p+1)) = Cx.Hom.id _ - (T.d p).comp (s p)

/-- Tower map from edge of source into augmentation of target. -/
def edgeMap (a : X 0 ⟶ₖ Y 0) (w : (U.d 0).comp a = 0) : T.Hom U where
  app
    | 0 => a
    | _+1 => 0
  comm
    | 0 => w.trans (Cx.Hom.zero_comp _).symm
    | _+1 => (Cx.Hom.comp_zero _).trans (Cx.Hom.zero_comp _).symm

@[simp] lemma edgeMap_app_zero (a : X 0 ⟶ₖ Y 0) (w : (U.d 0).comp a = 0) :
    (edgeMap (T := T) a w).app 0 = a := rfl
@[simp] lemma edgeMap_app_succ (a : X 0 ⟶ₖ Y 0) (w : (U.d 0).comp a = 0) (p : ℕ) :
    (edgeMap (T := T) a w).app (p+1) = 0 := rfl

lemma tot_edgeMap (a : X 0 ⟶ₖ Y 0) (w : (U.d 0).comp a = 0) :
    (edgeMap a w).tot = (U.aug a w).comp T.π := by
  ext i x p
  cases p <;> simp

namespace Splitting

variable {a : Z ⟶ₖ X 0} (H : T.Splitting a) (w : (T.d 0).comp a = 0)

def retractTot : T.tot ⟶ₖ Z := H.r.comp T.π

@[simp] lemma retractTot_aug : H.retractTot.comp (T.aug a w) = Cx.Hom.id _ := by
  rw [retractTot, Cx.Hom.comp_assoc, π_aug, H.retract]

def rowHomotopy (w : (T.d 0).comp a = 0) :
    RowHomotopy (Hom.id T) (edgeMap (a.comp H.r)
     (by rw [← Cx.Hom.comp_assoc, w, Cx.Hom.zero_comp])) where
  s := H.s
  zero := H.zero
  succ p := by simp [H.succ]

def homotopy :
    Homotopy (Cx.Hom.id _) ((T.aug a w).comp H.retractTot) :=
  (H.rowHomotopy w).tot.trans (Homotopy.ofEq (by
    rw [tot_edgeMap, retractTot]
    ext; simp))

@[simp] lemma eval_homotopy_s (p : ℕ) (x : T.tot.E i) :
    eval p ((H.homotopy w).s _ x) =
      (X p).reindex (by vomega) ((H.s p).f _ (eval (p+1) x)) := by
  simp [homotopy, Homotopy.trans, Homotopy.ofEq, rowHomotopy]

include H

lemma qiso_aug : (T.aug a w).Qiso := by
  intro i
  refine Function.bijective_iff_has_inverse.mpr ⟨H.retractTot.H i, ?_, ?_⟩
  · intro z
    simpa [-retractTot_aug] using Cx.Hom.congr_H (H.retractTot_aug w) z
  · intro x
    simpa using DFunLike.congr_fun ((H.homotopy w).H_eq i).symm x

lemma injective (i : ℤ) : Function.Injective (a.f i) :=
  Function.LeftInverse.injective (g := H.r.f i) fun z => Cx.Hom.congr_f H.retract z

include w in
lemma exact_zero (i : ℤ) : Function.Exact (a.f i) ((T.d 0).f i) := by
  intro x
  constructor
  · intro hx
    refine ⟨H.r.f _ x, (sub_eq_zero.mp ?_).symm⟩
    simpa [hx] using Cx.Hom.congr_f H.zero.symm x
  · rintro ⟨z,rfl⟩
    exact Cx.Hom.congr_f w z

lemma exact_succ (p : ℕ) (i : ℤ) : Function.Exact ((T.d p).f i) ((T.d (p+1)).f i) := by
  intro x
  constructor
  · intro hx
    refine ⟨(H.s p).f _ x, (sub_eq_zero.mp ?_).symm⟩
    simpa [hx] using Cx.Hom.congr_f (H.succ p).symm x
  · rintro ⟨_,rfl⟩; simp

end Splitting
end OAI.NumberTheory.Transcendence.Cx.Tower
