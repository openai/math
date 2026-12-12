module

public import OAI.NumberTheory.Transcendence.Geo.Cx.FilteredColimit
public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber

/-!
# Vanishing and fibers in directed colimits

`HDies f n`, for a directed system of complexes with maps f, means all n-th
cohomology classes eventually die. We apply this to fibers to test `IsHColim`:
see `IsHColim.iff_fiberDies`, and `IsHColim.comp_iff` for a more general version.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.Cx

variable {I : Type*} [Preorder I]
variable {X : I → Cx} {Y : I → Cx} {Z : I → Cx}

/-- Notation for transition arrows. The order of composition for transition
identities matches `IsEColim.step_trans`: `f (h.trans k) = (f k).comp (f h)`. -/
abbrev Stepping (X : I → Cx) := ∀ ⦃i j : I⦄, i ≤ j → (X i ⟶ₖ X j)

namespace Stepping

/-- The transition arrows compose strictly. -/
abbrev Trans (f : Stepping X) : Prop :=
  ∀ {i j k : I} (h : i ≤ j) (e : j ≤ k), f (h.trans e) = (f e).comp (f h)

/-- A family of arrows is natural. -/
abbrev Comm (f : Stepping X) (g : Stepping Y) (a : ∀ i, X i ⟶ₖ Y i) : Prop :=
  ∀ {i j : I} (h : i ≤ j), (a j).comp (f h) = (g h).comp (a i)

variable {f : Stepping X} {g : Stepping Y} {a : ∀ i, X i ⟶ₖ Y i}

theorem Trans.H (t : Trans f) {i j k : I} (h : i ≤ j) (e : j ≤ k) {n : ℤ} (x) :
    (f (h.trans e)).H n x = (f e).H n ((f h).H n x) := by rw [t h e, Hom.comp_H]; rfl

theorem Comm.H (w : Comm f g a) {i j : I} (h : i ≤ j) {n : ℤ} (x) :
    (a j).H n ((f h).H n x) = (g h).H n ((a i).H n x) := by
  simpa using congrArg (fun l => l.H n x) (w h)

theorem Trans.fiber (tf : Trans f) (tg : Trans g) (w : Comm f g a) :
    Trans (fun _ _ h => fiber.map _ _ (w h)) := by
  intro i j k h e
  rw [fiber.map_comp]
  ext
  · simp [tf h e]
  · simp [tg h e]

end Stepping

/-- Every cohomology class of degree n eventually dies. -/
def HDies (f : Stepping X) (n : ℤ) : Prop :=
  ∀ (i : I) (x : (X i).H n), ∃ (j : I) (h : i ≤ j), (f h).H n x = 0

variable {f : Stepping X} {g : Stepping Y} {s : Stepping Z} {n : ℤ}

namespace HDies

theorem of_subsingleton (h : ∀ i, Subsingleton ((X i).H n)) : HDies f n :=
  fun i _ => ⟨i, le_rfl, (h i).elim ..⟩

theorem iff_cycle :
    HDies f n ↔ ∀ (i : I) (x : (X i).E n), (X i).Cycle x →
      ∃ (j : I) (h : i ≤ j), (X j).Bdry ((f h).f n x) := by
  constructor
  · intro d i x hx
    obtain ⟨j, h, e⟩ := d i ((X i).cl x)
    rw [Hom.H_cl _ hx, cl_eq_zero (hx.map _)] at e
    exact ⟨j, h, e⟩
  · intro d i x
    obtain ⟨x, hx, rfl⟩ := cl_surj x
    obtain ⟨j, h, e⟩ := d i x hx
    exact ⟨j, h, by rwa [Hom.H_cl _ hx, cl_eq_zero (hx.map _)]⟩

theorem of_injective (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    (inj : ∀ i, Function.Injective ((a i).H n)) (d : HDies g n) :
    HDies f n := by
  intro i x
  obtain ⟨j, h, e⟩ := d i ((a i).H n x)
  exact ⟨j, h, inj j (by rw [w.H, map_zero, e])⟩

theorem of_surjective (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    (surj : ∀ i, Function.Surjective ((a i).H n)) (d : HDies f n) :
    HDies g n := by
  intro i y
  obtain ⟨x, rfl⟩ := surj i y
  obtain ⟨j, h, e⟩ := d i x
  exact ⟨j, h, by rw [← w.H, e, map_zero]⟩

theorem transfer_iff (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    (qiso : ∀ i, (a i).Qiso) : HDies f n ↔ HDies g n :=
  ⟨of_surjective a w (fun i => (qiso i n).surjective),
   of_injective a w (fun i => (qiso i n).injective)⟩

theorem of_exact (t : Stepping.Trans g) (a : ∀ i, X i ⟶ₖ Y i) (b : ∀ i, Y i ⟶ₖ Z i)
    (wa : Stepping.Comm f g a) (wb : Stepping.Comm g s b)
    (ex : ∀ i, Function.Exact ((a i).H n) ((b i).H n))
    (l : HDies f n) (r : HDies s n) :
    HDies g n := by
  intro i y
  obtain ⟨j, h, e⟩ := r i ((b i).H n y)
  rw [← wb.H, ex] at e
  obtain ⟨x, hx⟩ := e
  obtain ⟨k, p, q⟩ := l j x
  exact ⟨k, h.trans p, by rw [t.H h p, ← hx, ← wa.H, q, map_zero]⟩

theorem of_shortExact (t : Stepping.Trans g) (a : ∀ i, X i ⟶ₖ Y i) (b : ∀ i, Y i ⟶ₖ Z i)
    (wa : Stepping.Comm f g a) (wb : Stepping.Comm g s b)
    (ex : ∀ i, ShortExact (a i) (b i)) (l : HDies f n) (r : HDies s n) :
    HDies g n := of_exact t a b wa wb (fun i => (ex i).exact_mid _) l r

theorem shift {k m : ℤ} (e : n+k=m) (d : HDies f m) :
    HDies (fun _ _ h => (f h).shift k) n := by
  intro i x
  obtain ⟨j, h, w⟩ := d i (shift.HEquiv _ e x)
  exact ⟨j, h, (shift.HEquiv _ e).injective (by simpa using w)⟩

theorem fiber (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    (tf : Stepping.Trans f) (tg : Stepping.Trans g)
    (d : HDies f n) (d' : HDies g (n-1)) :
    HDies (fun _ _ h => fiber.map _ _ (w h)) n :=
  of_shortExact (tf.fiber tg w) (fun i => fiber.ι (a i)) (fun i => fiber.π (a i))
    (fun h => (fiber.map_ι _ _ (w h)).symm) (fun _ => rfl)
    (fun _ => fiber.shortExact _) (shift (by omega) d') d

section

variable [IsDirectedOrder I] {A : Type*} [Finite A] {W : A → I → Cx}
variable (t : ∀ a, Stepping (W a))

theorem of_jointly_detect
    (tr : ∀ a, Stepping.Trans (t a)) (p : ∀ a i, X i ⟶ₖ W a i)
    (w : ∀ a, Stepping.Comm f (t a) (p a))
    (detect : ∀ i x, (∀ a, (p a i).H n x = 0) → x = 0)
    (d : ∀ a, HDies (t a) n) :
    HDies f n := by
  intro i x
  choose j h hj using fun a => d a i ((p a i).H n x)
  have : Nonempty I := ⟨i⟩
  obtain ⟨k, b⟩ := ((Set.finite_range j).insert i).bddAbove
  refine ⟨k, b (Set.mem_insert ..), detect _ _ ?_⟩
  intro a
  have e : j a ≤ k := b (Set.mem_insert_of_mem _ (Set.mem_range_self a))
  rw [Stepping.Comm.H (w a), Stepping.Trans.H (tr a) (h a) e, hj, map_zero]

theorem pi (tr : ∀ a, Stepping.Trans (t a)) (d : ∀ a, HDies (t a) n) :
    HDies (fun _ _ h => pi.map (fun a => t a h)) n :=
  of_jointly_detect t tr (fun a _ => pi.π _ a) (fun _ => fun _ => rfl)
    (fun _ _ hx => pi.H_ext (fun a => (hx a).trans (map_zero _).symm)) d

end

end HDies

namespace IsHColim

variable {L : Cx} {t : ∀ i, Y i ⟶ₖ L}

private theorem comp_surj (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    (hy : IsHColim g t) (d : HDies (fun _ _ h => fiber.map _ _ (w h)) (n+1))
    (z : L.H n) :
    ∃ i x, ((t i).comp (a i)).H n x = z := by
  obtain ⟨i, y, rfl⟩ := (hy n).surj z
  obtain ⟨j, h, e⟩ := d i (fiber.δ (a i) rfl y)
  rw [← fiber.naturality, (fiber.les _).right] at e
  obtain ⟨x, hx⟩ := e
  exact ⟨j, x, by rw [Hom.comp_H, AddMonoidHom.comp_apply, hx]; exact (hy n).comm h y⟩

private theorem π_map_H (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    {i j} (h : i ≤ j) (x) :
    (fiber.π _).H n ((fiber.map _ _ (w h)).H n x) = (f h).H n ((fiber.π _).H n x) :=
  Stepping.Comm.H (show Stepping.Comm (fun _ _ h => fiber.map _ _ (w h)) f
      (fun i => fiber.π (a i))
    from fun _ => rfl) h x

private theorem comp_zero (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    (tf : Stepping.Trans f) (hy : IsHColim g t)
    (d : HDies (fun _ _ h => fiber.map _ _ (w h)) n)
    {i x} (e : ((t i).comp (a i)).H n x = 0) :
    ∃ (j : I) (h : i ≤ j), (f h).H n x = 0 := by
  rw [Hom.comp_H, AddMonoidHom.comp_apply] at e
  obtain ⟨j, h, e⟩ := (hy n).eq_zero e
  rw [← w.H, (fiber.les _).mid] at e
  obtain ⟨y, ey⟩ := e
  obtain ⟨k, p, q⟩ := d j y
  exact ⟨k, h.trans p, by rw [tf.H h p, ← ey, ← π_map_H a w, q, map_zero]⟩

theorem comp_of_fiberDies
    (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    (rf : ∀ i, f (le_refl i) = .id _) (tf : Stepping.Trans f)
    (hy : IsHColim g t) (d : ∀ n, HDies (fun _ _ h => fiber.map _ _ (w h)) n) :
    IsHColim f (fun i => (t i).comp (a i)) := by
  intro n
  refine IsDirectLimit.of_add ?_ (tf.H (n := n)) ?_ (comp_surj a w hy (d _))
    (comp_zero a w tf hy (d _))
  · intro i x; rw [rf, Hom.id_H]; rfl
  · intro i j h x; simp only [Hom.comp_H, AddMonoidHom.comp_apply, w.H]
    exact (hy n).comm h _

variable [IsDirectedOrder I]

theorem fiberDies_of_comp
    (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    (tf : Stepping.Trans f) (tg : Stepping.Trans g)
    (hy : IsHColim g t) (hx : IsHColim f (fun i => (t i).comp (a i))) (n : ℤ) :
    HDies (fun _ _ h => fiber.map _ _ (w h)) n := by
  intro i z
  have e : ((t i).comp (a i)).H n ((fiber.π _).H n z) = 0 := by
    rw [Hom.comp_H, AddMonoidHom.comp_apply,
      ((fiber.les _).mid n _).mpr ⟨z, rfl⟩, map_zero]
  obtain ⟨j, h, e⟩ := (hx n).eq_zero e
  rw [← π_map_H a w, (fiber.les _).left (sub_add_cancel n 1)] at e
  obtain ⟨y, ey⟩ := e
  obtain ⟨k, x, ex⟩ := (hx _).surj ((t j).H _ y)
  simp only [Hom.comp_H, AddMonoidHom.comp_apply] at ex
  obtain ⟨l, p, q, e⟩ := (hy _).eq_iff.mp ex
  refine ⟨l, h.trans q, ?_⟩
  rw [tf.fiber tg w h q, Hom.comp_H, AddMonoidHom.comp_apply, ← ey, ← fiber.naturality,
    (fiber.les _).right, ← e, ← w.H]
  exact ⟨_, rfl⟩

/-- For systems X → Y, the composite to a colimit of Y is a colimit of X
iff all fiber classes die. -/
theorem comp_iff
    (a : ∀ i, X i ⟶ₖ Y i) (w : Stepping.Comm f g a)
    (rf : ∀ i, f (le_refl i) = .id _) (tf : Stepping.Trans f) (tg : Stepping.Trans g)
    (hy : IsHColim g t) :
    IsHColim f (fun i => (t i).comp (a i)) ↔
      ∀ n, HDies (fun _ _ h => fiber.map _ _ (w h)) n :=
  ⟨fiberDies_of_comp a w tf tg hy, comp_of_fiberDies a w rf tf hy⟩

variable [Nonempty I]

omit [IsDirectedOrder I] in
theorem const (I : Type*) [Preorder I] [Nonempty I] (L : Cx) :
    IsHColim (I := I) (fun _ _ _ => .id L) (fun _ => .id L) :=
  of_qiso (fun _ => rfl) (fun _ => Hom.qiso_id)

/-- Colimit criterion via dying fiber classes. -/
theorem iff_fiberDies {ι : ∀ i, X i ⟶ₖ L}
    (refl : ∀ i, f (le_refl i) = .id _) (trans : Stepping.Trans f)
    (comm : ∀ {i j} (h : i ≤ j), (ι j).comp (f h) = ι i) :
    IsHColim f ι ↔
      ∀ n, HDies (fun i _ h => fiber.map (f := ι i) (g := ι _) (f h) (.id _) (comm h)) n :=
  comp_iff ι comm refl trans (fun _ _ => rfl) (const I L)

theorem fiberDies {ι : ∀ i, X i ⟶ₖ L} (d : IsHColim f ι)
    (trans : Stepping.Trans f)
    (comm : ∀ {i j} (h : i ≤ j), (ι j).comp (f h) = ι i) (n : ℤ) :
    HDies (fun i _ h => fiber.map (f := ι i) (g := ι _) (f h) (.id _) (comm h)) n :=
  fiberDies_of_comp ι comm trans (fun _ _ => rfl) (const I L) d n

omit [Nonempty I] in
theorem qiso_of_comm {M : Cx} {u : ∀ i, Y i ⟶ₖ M}
    (ht : IsHColim g t) (hu : IsHColim g u) (a : L ⟶ₖ M)
    (w : ∀ i, a.comp (t i) = u i) : a.Qiso := by
  intro m
  refine (ht m).bijective (a.H m) ?_
  have e : (fun i x => a.H m ((t i).H m x)) = (fun i x => (u i).H m x) := by
    funext i x; rw [← w, Hom.comp_H]; rfl
  rw [e]
  exact hu m

omit [IsDirectedOrder I] [Nonempty I] in
theorem post_iff {M : Cx} {u : ∀ i, Y i ⟶ₖ M}
    (a : L ⟶ₖ M) (w : ∀ i, a.comp (t i) = u i) (qa : a.Qiso) :
    IsHColim g t ↔ IsHColim g u :=
  transfer_iff (fun _ => .id _) a (fun _ => rfl) (fun i => (w i).symm)
    (fun _ => Hom.qiso_id) qa

end IsHColim

end OAI.NumberTheory.Transcendence.Cx
