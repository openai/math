module

public import OAI.NumberTheory.Transcendence.MixedTate.MT.Sheet
public import OAI.NumberTheory.Transcendence.MixedTate.PathSpan.Letters

/-! # Saturation by cyclic probes

We prove the saturation theorem for an alphabet of operators on framed
fibres (`Ink` on a `Sheet`). This step requires:

* An upper bound on the dimension of positive-weight Tate Ext (weight ≥2).
* Detection by low letters for nonsplit two-dimensional objects in
  adjacent grades.
* "Probes": single high-letter series (through its own weight) realized as
  word coefficients.

The proof uses dimension induction within induction on weight gaps.
The main point is to enlarge the induction sum by probes and purge the
middle weights by taking quotients. No Tannaka reconstruction or
freeness results are needed.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.MT

open CategoryTheory Category Limits Preadditive ZeroObject
open Matrix Groups
open Function (Injective Surjective Bijective Exact)
open Triangulated

open Sheet NumberField PathSpan

variable {C : Type*} [Category* C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
  {S : Sheet C} [S.Good] {X Y Z : S.Obj}
  [Linear ℚ C] {F J : Type} [Field F] [NumberField F]

abbrev Sheet.ExtOne (S : Sheet C) (a b : ℕ) :=
  (S.T a)⟦(-1:ℤ)⟧ ⟶ S.T b

theorem Sheet.pure_ext_bound {a b : ℕ} (h : a < b)
    [Module.Finite ℚ (S.ExtOne a b)] {x : X.V} (c : Cyclic x) (g : At X.d a x)
    (t : TVert Y.obj X.obj (S.T a)) (s : Pure Y b) :
    Y.dim ≤ Module.finrank ℚ (S.ExtOne a b) := by
  obtain ⟨i, _, t⟩ := t
  obtain ⟨d, p⟩ := t.left
  let L : Y.hom (S.line b) →ₗ[ℚ] S.ExtOne a b := Linear.comp _ _ _ d
  have inj : Injective L := by
    apply (injective_iff_map_eq_zero L).mpr
    intro f z
    obtain ⟨q, rfl⟩ := p.desc (show d ≫ f = 0 from z)
    rw [c _ q ((line_pure b).zero_vec (by omega) (g.act q)), comp_zero]
  choose f hf using pure_proj s
  have li : LinearIndependent ℚ f := by
    rw [Fintype.linearIndependent_iff]
    intro u e j
    let v := basisVec j
    let eval : Y.hom (S.line b) →ₗ[ℚ] (S.line b).V :=
      (LinearMap.applyₗ' ℚ v).comp (actLin _ _)
    apply_fun eval at e
    rw [map_sum, Finset.sum_eq_single j, map_smul, map_zero] at e
    · change u j • act (f j) (basisVec j) = 0 at e
      rw [hf, basisVec_self, one_smul] at e
      exact (smul_eq_zero.mp e).resolve_right (S.oneV_ne b)
    · intro k _ ne
      rw [map_smul]
      change u k • act (f k) (basisVec j) = 0
      rw [hf, basisVec, Pi.single_eq_of_ne ne, zero_smul, smul_zero]
    · simp
  exact (li.map' L (LinearMap.ker_eq_bot.mpr inj)).fintype_card_le_finrank

namespace Sheet

/-- Realize a biproduct on fibres. -/
structure PairIso (X Y Z : S.Obj) where
  iso : X.obj ⊞ Y.obj ≅ Z.obj

omit [Linear ℚ C] [IsTriangulated C] in
theorem exists_pairIso (X Y : S.Obj) : ∃ Z, Nonempty (PairIso X Y Z) := by
  obtain ⟨Z, e⟩ := Good.cover _ (X.heart.sum Y.heart)
  exact ⟨Z, ⟨⟨eqToIso e.symm⟩⟩⟩

namespace PairIso

variable (e : PairIso X Y Z) {x : X.V} {y : Y.V} {a : ℤ}

def l : X.hom Z := biprod.inl ≫ e.iso.hom
def r : Y.hom Z := biprod.inr ≫ e.iso.hom
def p : Z.hom X := e.iso.inv ≫ biprod.fst
def q : Z.hom Y := e.iso.inv ≫ biprod.snd

def pack (x : X.V) (y : Y.V) : Z.V := act e.l x + act e.r y

omit [Linear ℚ C] [IsTriangulated C] in
theorem point (h : Point X.d a x) (k : Point Y.d a y) : Point Z.d a (e.pack x y) :=
  (h.act _).add (k.act _)

omit [Linear ℚ C] [IsTriangulated C] in
theorem p_pack (x : X.V) (y : Y.V) : act e.p (e.pack x y) = x := by
  rw [pack, map_add, ← act_comp, ← act_comp, l, r, p,
    assoc, assoc biprod.inr, Iso.hom_inv_id_assoc, biprod.inl_fst,
    biprod.inr_fst, act_zero_apply, add_zero, act_id]

omit [Linear ℚ C] [IsTriangulated C] in
theorem q_pack (x : X.V) (y : Y.V) : act e.q (e.pack x y) = y := by
  rw [pack, map_add, ← act_comp, ← act_comp, l, r, q,
    assoc, assoc biprod.inr, Iso.hom_inv_id_assoc]
  rw [biprod.inl_snd, biprod.inr_snd, act_zero_apply, zero_add, act_id]

omit [IsTriangulated C] [S.Good] [Linear ℚ C] in
theorem total : e.p ≫ e.l + e.q ≫ e.r = 𝟙 _ := by
  rw [p, l, q, r, assoc, assoc, ← comp_add, ← assoc biprod.fst, ← assoc biprod.snd,
    ← add_comp, biprod.total, id_comp, Iso.inv_hom_id]

omit [IsTriangulated C] [Linear ℚ C] in
theorem pack_both (z : Z.V) : e.pack (act e.p z) (act e.q z) = z := by
  rw [pack, ← act_comp, ← act_comp, ← LinearMap.add_apply, ← act_add, total, act_id]

end PairIso

omit [Linear ℚ C] in
/-- A cyclic object simultaneously covering two inputs. The arrows
are jointly injective. -/
theorem common {x : X.V} {y : Y.V} {a : ℤ}
    (h : Point X.d a x) (k : Point Y.d a y) :
    ∃ (Z : S.Obj) (z : Z.V) (p : Z.hom X) (q : Z.hom Y),
      Cyclic z ∧ Point Z.d a z ∧ act p z = x ∧ act q z = y ∧
      ∀ v, act p v = 0 → act q v = 0 → v = 0 := by
  obtain ⟨W, ⟨e⟩⟩ := exists_pairIso X Y
  obtain ⟨Z, i, z, j, s, c⟩ := exists_cyclic (e.pack x y)
  refine ⟨Z, z, i ≫ e.p, i ≫ e.q, c, point_of_mono j (s.symm ▸ e.point h k),
    by rw [act_comp, s, e.p_pack], by rw [act_comp, s, e.q_pack], fun v l r => j ?_⟩
  rw [act_comp] at l r
  rw [map_zero, ← e.pack_both (act i v), l, r, PairIso.pack, map_zero, map_zero, add_zero]

end Sheet

/-- Alphabet of operators on a sheet. -/
structure Ink (S : Sheet C) (F J : Type) [Field F] where
  obs (X : S.Obj) (l : Letter F J) : Matrix X.ι X.ι ℂ
  grade (X : S.Obj) (l) (i j) : obs X l i j ≠ 0 → X.d i = X.d j + l.wt
  finite (X : S.Obj) (i j) : {l | obs X l i j ≠ 0}.Finite
  natural {X Y : S.Obj} (f : X.hom Y) (l) : mat f * obs X l = obs Y l * mat f
  low_rat (X : S.Obj) (j : J) : IsRationalPoint ℚ (obs X (.low j))

namespace Ink

variable (o : Ink S F J)
  {a b : ℕ} {x : X.V}

/-- Action of an observable word. -/
def play (w : List (Letter F J)) : Module.End ℂ X.V :=
  (w.map (o.obs X)).prod.mulVecLin

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
theorem play_eq (w : List (Letter F J)) (x : X.V) :
    o.play w x = (w.map (o.obs X)).prod *ᵥ x := rfl

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
theorem play_nil (x : X.V) : o.play [] x = x := one_mulVec x

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
theorem play_cons (l : Letter F J) (w) (x : X.V) :
    o.play (l :: w) x = o.obs X l *ᵥ o.play w x := (mulVec_mulVec ..).symm

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
theorem play_append (w v : List (Letter F J)) (x : X.V) :
    o.play (w ++ v) x = o.play w (o.play v x) := by
  rw [play_eq, play_eq, play_eq, mulVec_mulVec, List.map_append, List.prod_append]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
theorem play_act (w : List (Letter F J)) (f : X.hom Y) (x : X.V) :
    o.play w (act f x) = act f (o.play w x) := by
  induction w with
  | nil => rw [play_nil, play_nil]
  | cons l w ih =>
    rw [play_cons, play_cons, ih, act_eq, act_eq, mulVec_mulVec, mulVec_mulVec, natural]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
theorem play_at {w : List (Letter F J)} (g : At X.d a x) (h : a + weight w = b) :
    At X.d b (o.play w x) := by
  apply g.mulVec (r := weight w) _ (by omega)
  intro i j e
  by_contra ne
  have := prod_weight (o.grade X) ne
  omega

/-- Exact-weight words span the target grade (dual test). -/
def Sound (a b : ℕ) (x : X.V) : Prop :=
  ∀ L : X.V →ₗ[ℂ] ℂ, (∀ w, a + weight w = b → L (o.play w x) = 0) →
    ∀ v, At X.d b v → L v = 0

/-- Literality test: each high letter coefficient through that grade. -/
def Probe (a b : ℕ) (x : X.V) : Prop :=
  a + 2 ≤ b → ∀ r : InfinitePlace F, ∃ L : X.V →ₗ[ℂ] ℂ,
    ∀ w, a + weight w = b →
      L (o.play w x) = Finsupp.single [.high r (b-a-2)] 1 w

/-- Existence of probes. -/
def ProbeLaw : Prop :=
  ∀ a b : ℕ, a < b → ∃ (X : S.Obj) (x : X.V), Point X.d a x ∧ o.Probe a b x

/-- Detection on adjacent two-line extensions. -/
def Detects : Prop :=
  ∀ (a : ℕ) (X : S.Obj), TVert (S.T (a+1)) X.obj (S.T a) →
    (∀ j : J, o.obs X (.low j) = 0) →
    Nonempty (X.obj ≅ S.T (a+1) ⊞ S.T a)

/-- Dimension bound in higher weights. -/
def Bound (S : Sheet C) (F : Type) [Field F] [NumberField F] : Prop :=
  ∀ a b, a+2 ≤ b → Module.Finite ℚ (S.ExtOne a b) ∧
    Module.finrank ℚ (S.ExtOne a b) ≤ Fintype.card (InfinitePlace F)

def Attained (S : Sheet C) (F : Type) [Field F] [NumberField F] (a b : ℕ) : Prop :=
  a + 2 ≤ b → Module.finrank ℚ (S.ExtOne a b) = Fintype.card (InfinitePlace F)

/-- Saturation conclusion from probe law, detection and bound. -/
structure Saturated : Prop where
  sound (a b : ℕ) {X : S.Obj} {x : X.V} : Point X.d a x → Cyclic x → o.Sound a b x
  attained (a b : ℕ) : Attained S F a b

/-! ## The purge -/

variable {o}

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
theorem Probe.mono (i : X.hom Y) (h : o.Probe a b (act i x)) :
    o.Probe a b x := by
  intro t r
  obtain ⟨L, e⟩ := h t r
  exact ⟨L.comp (act i), fun w hw => by rw [LinearMap.comp_apply, ← play_act]; exact e w hw⟩

omit [IsTriangulated C] [Linear ℚ C] [NumberField F] in
theorem Sound.epi (s : o.Sound a b x) (q : X.hom Y) (e : Surjective (act q)) :
    o.Sound a b (act q x) := by
  intro L h v g
  obtain ⟨u, k, rfl⟩ := epi_at e g
  exact s (L.comp (act q))
    (fun w hw => by rw [LinearMap.comp_apply, ← play_act]; exact h w hw) u k

omit [Linear ℚ C] [IsTriangulated C] in
private theorem descend {i : Y.hom X} {q : X.hom Z} (t : TPair i q)
    (L : X.V →ₗ[ℂ] ℂ) (h : ∀ v, At Y.d b v → L (act i v) = 0) :
    ∃ M : Z.V →ₗ[ℂ] ℂ, ∀ v, At X.d b v → M (act q v) = L v := by
  obtain ⟨s, e⟩ := (act q).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (Good.seq t).2.1)
  refine ⟨L ∘ₗ part X.d b ∘ₗ s, fun v g => ?_⟩
  obtain ⟨u, hu⟩ := ((Good.seq t).2.2 (s (act q v) - v)).mp
    (by rw [map_sub, ← LinearMap.comp_apply, e, LinearMap.id_apply, sub_self])
  have z := h _ (at_part Y.d b u)
  rw [← part_act, hu, map_sub, g.part_self, map_sub] at z
  exact sub_eq_zero.mp z

/-- Identify a nonzero subobject whose grade `b` is spanned by longer words.
In adjacent grade, single letters suffice. -/
private def Waste (o : Ink S F J) (a b : ℕ) (x : X.V) : Prop :=
  ∃ (Y : S.Obj) (i : Y.hom X), Injective (act i) ∧ ¬ IsZero Y.obj ∧
    ∀ L : X.V →ₗ[ℂ] ℂ,
      (∀ w, a + weight w = b → (a+2 ≤ b → 2 ≤ w.length) → L (o.play w x) = 0) →
      ∀ v, At Y.d b v → L (act i v) = 0

omit [Linear ℚ C] [NumberField F] in
/-- If there's waste, quotient it out. -/
private theorem reduce (g : Point X.d a x) (c : Cyclic x) (p : o.Probe a b x)
    (h : o.Waste a b x) :
    ∃ (Z : S.Obj) (z : Z.V), Z.dim < X.dim ∧
      Point Z.d a z ∧ Cyclic z ∧ o.Probe a b z ∧ (o.Sound a b z → o.Sound a b x) := by
  obtain ⟨Y, i, j, nz, h⟩ := h
  obtain ⟨Z, q, t⟩ := cokernel i j
  have lt : Z.dim < X.dim := by
    rw [dim_eq t.vert]
    have : Y.dim ≠ 0 := mt (dim_zero_iff Y).mp nz
    omega
  refine ⟨Z, _, lt, g.act q, c.quot _ (Good.seq t).2.1, ?_, ?_⟩
  · intro d r
    obtain ⟨L, k⟩ := p d r
    obtain ⟨M, m⟩ := descend t L (h L (by
      intro w hw hw'
      rw [k w hw, Finsupp.single_eq_of_ne]
      intro e; subst w
      simpa using hw' d))
    exact ⟨M, fun w hw => by rw [play_act, m _ (o.play_at g.grade hw)]; exact k w hw⟩
  · intro s L k v gv
    obtain ⟨M, m⟩ := descend t L (h L (fun w hw _ => k w hw))
    rw [← m v gv]
    exact s M (fun w hw => by rw [play_act, m _ (o.play_at g.grade hw)]; exact k w hw)
      _ (gv.act q)

omit [Linear ℚ C] [NumberField F] in
/-- A point outside the two grades always witnesses waste, using only
saturation for smaller grade gaps. -/
private theorem waste_outer
    (ind : ∀ a' b' : ℕ, b'-a' < b-a → ∀ (X : S.Obj) (x : X.V),
      Point X.d a' x → Cyclic x → o.Sound a' b' x)
    (g : Point X.d a x) (c : Cyclic x)
    {m : ℕ} (ha : a < m) (hb : m ≠ b)
    {v : X.V} (gv : Point X.d m v) (nz : v ≠ 0) :
    o.Waste a b x := by
  obtain ⟨Y, i, y, j, rfl, cy⟩ := exists_cyclic v
  have gy := point_of_mono j gv
  refine ⟨Y, i, j, fun e => nz (by rw [zero_vec e y, map_zero]), fun L h u gu => ?_⟩
  rcases lt_or_gt_of_ne hb with hm | hm
  · apply ind m b (by omega) Y y gy cy (L.comp (act i)) _ u gu
    intro w hw
    rw [LinearMap.comp_apply, ← play_act]
    apply ind a m (by omega) X x g c (L.comp (o.play w)) _ _ gv.grade
    intro t ht
    rw [LinearMap.comp_apply, ← play_append]
    apply h _ (by rw [weight_append]; omega)
    cases w <;> cases t <;> simp only [weight_nil, List.length_append, List.length_cons, List.length_nil] at hw ht ⊢ <;> omega
  · rw [(cy.lower gy.grade).zero_vec (by omega) gu, map_zero, map_zero]

/-! ## Adjacent weights -/

omit [NumberField F] in
theorem Detects.on_input (h : o.Detects)
    (g : Point X.d a x) (c : Cyclic x)
    (t : TVert (S.T (a+1)) X.obj (S.T a)) :
    ∃ j : J, o.play [.low j] x ≠ 0 := by
  by_contra! z
  have s : Support X (fun n => n = a ∨ n = (a:ℤ)+1) := .ext t
    ((Support.line_iff _).mpr (.inr (by omega))) ((Support.line_iff _).mpr (.inl rfl))
  have split := h a X t (fun j => by
    apply Matrix.ext_of_mulVec_single
    intro i
    rw [zero_mulVec, ← basisVec, ← o.play_nil (basisVec i), ← play_cons]
    have v := (point_basis X.d i).grade
    rcases s i with e | e
    · rw [e] at v
      obtain ⟨r, k⟩ := c.span g v
      rw [k, map_smul, z j, smul_zero]
    · have e' : X.d i = ((a+1:ℕ):ℤ) := by omega
      rw [e'] at v
      exact s.zero_vec (by omega) (o.play_at (b := a+2) v rfl))
  let r : PairIso (S.line (a+1)) (S.line a) X := ⟨split.some.symm⟩
  have p := c _ r.p ((line_pure _).zero_vec (by omega) (g.grade.act r.p))
  have k := r.p_pack (S.oneV _) 0
  rw [p, act_zero_apply] at k
  exact S.oneV_ne _ k.symm

omit [NumberField F] in
private theorem waste_low (h : o.Detects)
    (g : Point X.d a x) (c : Cyclic x)
    (t : TVert Y.obj X.obj (S.T a)) (s : Pure Y (a+1)) (nz : ¬ IsZero Y.obj) :
    o.Waste a (a+1) x := by
  obtain ⟨j, ne⟩ : ∃ j : J, o.play [.low j] x ≠ 0 := by
    obtain ⟨b, r, A, u, k⟩ := s.filt.top.resolve_left nz
    have : b = a+1 := by omega
    subst b
    obtain ⟨B, ⟨_, q, v⟩, w⟩ := assocTVert u t
    obtain ⟨K, rfl⟩ := Good.cover A k.heart
    obtain ⟨W, rfl⟩ := Good.cover B (.ext w (.line _ trivial) (.line _ trivial))
    obtain ⟨j, ne⟩ := h.on_input (g.act q) (c.quot q (Good.seq v).2.1) w
    exact ⟨j, fun e => ne (by rw [play_act, e, map_zero])⟩
  obtain ⟨K, i, y, inj, eq, cy⟩ := exists_cyclic (o.play [.low j] x)
  have gy : Point K.d ((a+1:ℕ):ℤ) y := by
    apply point_of_mono inj
    rw [eq]
    refine ⟨o.play_at g.grade rfl, ?_⟩
    rw [play_cons, play_nil]
    exact rat_mulVec (o.low_rat _ _) g.rat
  refine ⟨K, i, inj, fun e => ne (by rw [← eq, zero_vec e y, map_zero]), ?_⟩
  intro L l v gv
  obtain ⟨r, rfl⟩ := cy.span gy gv
  rw [map_smul, map_smul, eq, l _ rfl (by omega), smul_zero]

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
private theorem sound_trivial (s : ∀ v, At X.d b v → v = 0) : o.Sound a b x :=
  fun _ _ v g => by rw [s v g, map_zero]

/-! ## High probes -/

private def single (F J : Type) [Field F] (a b : ℕ) (r : InfinitePlace F) :
    List (Letter F J) :=
  [.high r (b-a-2)]

omit [NumberField F] in
private theorem degree (h : a+2 ≤ b) (r : InfinitePlace F) :
    a + weight (single F J a b r) = b := by
  simp only [single, weight_cons, weight_nil, Letter.wt_high]
  omega

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [Preadditive C] [HasShift C ℤ] in
private theorem Probe.nonzero (p : o.Probe a b x) (h : a+2 ≤ b) : x ≠ 0 := by
  obtain ⟨r⟩ : Nonempty (InfinitePlace F) := inferInstance
  obtain ⟨L, k⟩ := p h r
  have z := k _ (degree h r)
  intro e
  rw [e, map_zero, map_zero, single, Finsupp.single_eq_same] at z
  exact zero_ne_one z

private theorem high (bound : Bound S F) (h : a+2 ≤ b)
    (g : Point X.d a x) (c : Cyclic x) (p : o.Probe a b x)
    (t : TVert Y.obj X.obj (S.T a)) (s : Pure Y b) :
    o.Sound a b x ∧ Attained S F a b := by
  obtain ⟨i, q, t⟩ := t
  have lift (v : X.V) (gv : At X.d b v) : ∃ u, act i u = v :=
    ((Good.seq t).2.2 v).mp ((line_pure a).zero_vec (by omega) (gv.act q))
  choose u hu using fun r => lift _ (o.play_at g.grade (degree h r))
  have li : LinearIndependent ℂ u := by
    rw [Fintype.linearIndependent_iff]
    intro f e r
    obtain ⟨L, k⟩ := p h r
    apply_fun (L.comp (act i)) at e
    rw [map_sum, Finset.sum_eq_single r, map_smul, LinearMap.comp_apply, hu,
      k _ (degree h r), single, Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero] at e
    · exact e
    · intro r' _ ne
      rw [map_smul, LinearMap.comp_apply, hu, k _ (degree h r'), single,
        Finsupp.single_eq_of_ne (by simpa using ne), smul_zero]
    · simp
  obtain ⟨_, le⟩ := bound a b h
  have le' := pure_ext_bound (by omega) c g.grade t.vert s
  rw [Y.dim_eq] at le'
  have le'' := li.fintype_card_le_finrank
  have span := li.span_eq_top_of_card_eq_finrank (by omega)
  refine ⟨?_, fun _ => by omega⟩
  intro L k v gv
  obtain ⟨w, rfl⟩ := lift v gv
  have : ⊤ ≤ LinearMap.ker (L.comp (act i)) := by
    rw [← span, Submodule.span_le]
    rintro _ ⟨r, rfl⟩
    change L (act i (u r)) = 0
    rw [hu, k _ (degree h r)]
  exact this (show w ∈ (⊤ : Submodule ℂ Y.V) from trivial)

/-! ## Double induction -/

private def All (o : Ink S F J) (a b : ℕ) : Prop :=
  ∀ (X : S.Obj) (x : X.V), Point X.d a x → Cyclic x → o.Sound a b x

private theorem step_probe (bound : Bound S F) (det : o.Detects) (h : a < b)
    (ind : ∀ a' b', b'-a' < b-a → All o a' b')
    (g : Point X.d a x) (c : Cyclic x) (p : o.Probe a b x) :
    o.Sound a b x ∧ Attained S F a b := by
  induction X using dimInduction with
  | step X ih =>
    by_cases w : o.Waste a b x
    · obtain ⟨Z, z, lt, gz, cz, pz, pull⟩ := reduce g c p w
      obtain ⟨s, r⟩ := ih Z lt gz cz pz
      exact ⟨pull s, r⟩
    by_cases z : x = 0
    · exact ⟨sound_trivial (fun v _ => zero_vec (c.isZero z) v),
        fun d => (p.nonzero d z).elim⟩
    obtain ⟨K, ⟨i, q, t⟩, above⟩ := c.head g z
    have s : Pure K b := by
      intro j
      have := above j
      obtain ⟨m, e⟩ : ∃ m : ℕ, K.d j = m := ⟨(K.d j).toNat, by omega⟩
      rw [e]
      by_contra ne
      have v := (point_basis K.d j).act i
      rw [e] at v
      exact w (waste_outer ind g c (by omega) (by omega) v
        (fun l => basisVec_ne_zero j ((Good.seq t).1 (by rw [l, map_zero]))))
    by_cases d : a+2 ≤ b
    · exact high bound d g c p t.vert s
    have : b = a+1 := by omega
    subst b
    have kz : IsZero K.obj := by
      by_contra nz; exact w (waste_low det g c t.vert s nz)
    have := t.iso_g.mpr kz
    refine ⟨sound_trivial (fun v gv => (act_bijective q).1 ?_), fun d' => (d d').elim⟩
    rw [map_zero]
    exact (line_pure a).zero_vec (by omega) (gv.act q)

theorem saturate (bound : Bound S F) (det : o.Detects) (probes : o.ProbeLaw) :
    o.Saturated := by
  have all (n : ℕ) (a b : ℕ) (e : b-a = n) :
      All o a b ∧ Attained S F a b := by
    induction n using Nat.strong_induction_on generalizing a b with
    | h n ih =>
      rcases lt_or_ge a b with h | h
      · have ind (a' b') (l : b'-a' < b-a) : All o a' b' :=
          (ih _ (e ▸ l) _ _ rfl).1
        obtain ⟨Y, y, gy, py⟩ := probes a b h
        constructor
        · intro X x g c
          obtain ⟨Z, z, f, i, cz, gz, rfl, rfl, _⟩ := common g gy
          have s := (step_probe bound det h ind gz cz (py.mono i)).1
          exact s.epi _ (c.epi f z)
        · obtain ⟨Z, i, z, j, rfl, cz⟩ := exists_cyclic y
          exact (step_probe bound det h ind (point_of_mono j gy) cz (py.mono i)).2
      · refine ⟨?_, fun d => by omega⟩
        intro X x g c
        rcases lt_or_eq_of_le h with lt | rfl
        · exact sound_trivial fun _ gv => (c.lower g.grade).zero_vec (by omega) gv
        · intro L k v gv
          obtain ⟨r, rfl⟩ := c.span g gv
          have := k [] rfl
          rw [play_nil] at this
          rw [map_smul, this, smul_zero]
  exact ⟨fun a b X x => (all _ a b rfl).1 X x, fun a b => (all _ a b rfl).2⟩

/-- Consequently, words on a cyclic input span the fibre. -/
theorem Saturated.fill (s : o.Saturated) (g : Point X.d a x) (c : Cyclic x)
    (U : Submodule ℂ X.V) (h : ∀ w, o.play w x ∈ U) (v : X.V) : v ∈ U := by
  apply mem_of_basisVec
  intro i _
  obtain ⟨b, e⟩ : ∃ b : ℕ, X.d i = b :=
    ⟨(X.d i).toNat, (Int.toNat_of_nonneg (X.nonneg i)).symm⟩
  by_contra ne
  obtain ⟨L, n, k⟩ := Submodule.exists_dual_map_eq_bot_of_notMem ne inferInstance
  apply n
  apply s.sound a b g c L
  · intro w _
    rw [← Submodule.mem_bot ℂ, ← k]
    exact ⟨_, h w, rfl⟩
  · rw [← e]; exact (point_basis X.d i).grade

omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
theorem play_kill (h : ∀ l, o.obs X l *ᵥ x = 0) (l : Letter F J) (w) :
    o.play (l :: w) x = 0 := by
  induction w generalizing l with
  | nil => rw [play_cons, play_nil, h]
  | cons _ _ ih => rw [play_cons, ih, mulVec_zero]

/-- Every rational graded input killed by all letters comes from a line. -/
theorem Saturated.lift (s : o.Saturated) (g : Point X.d a x)
    (h : ∀ l, o.obs X l *ᵥ x = 0) :
    ∃ f : (S.line a).hom X, act f (S.oneV a) = x := by
  obtain ⟨Y, i, y, j, rfl, c⟩ := exists_cyclic x
  have gy := point_of_mono j g
  have r (v : Y.V) : At Y.d a v := by
    obtain ⟨z, rfl⟩ := Submodule.mem_span_singleton.mp (s.fill gy c (ℂ ∙ y)
      (by
        rintro (_|⟨l, w⟩)
        · rw [play_nil]
          exact Submodule.mem_span_singleton_self y
        · have e : o.play (l::w) y = 0 := j (by rw [map_zero, ← play_act, play_kill h])
          rw [e]; exact Submodule.zero_mem _) v)
    exact gy.grade.smul z
  have pure : Pure Y a :=
    fun k => by_contra fun ne => one_ne_zero ((basisVec_self k).symm.trans (r _ k ne))
  obtain ⟨f, e⟩ := pure_lift pure gy.rat
  exact ⟨f ≫ i, by rw [act_comp, e]⟩

end Ink

namespace Sheet

/-- A collection of framed motives, closed under sums and subquotients. -/
structure Closed (P : S.Obj → Prop) : Prop where
  zero (X : S.Obj) : IsZero X.obj → P X
  sum {X Y Z : S.Obj} : (Z.obj ≅ X.obj ⊞ Y.obj) → P X → P Y → P Z
  mono {X Y : S.Obj} (i : X.hom Y) : Injective (act i) → P Y → P X
  epi {X Y : S.Obj} (q : X.hom Y) : Surjective (act q) → P X → P Y

omit [Linear ℚ C] [IsTriangulated C] in
theorem Closed.of_cover {P : S.Obj → Prop} (p : Closed P)
    (h : ∀ i : X.ι, ∃ (Y : S.Obj) (f : Y.hom X), P Y ∧ basisVec i ∈ (act f).range) :
    P X := by
  have aux (s : Finset X.ι) :
      ∃ (Y : S.Obj) (f : Y.hom X), P Y ∧ ∀ i ∈ s, basisVec i ∈ (act f).range := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨Y, z⟩ := exists_zero S
      exact ⟨Y, 0, p.zero Y z, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨Y, f, hf, y, hy⟩ := h i
      obtain ⟨Z, g, hg, k⟩ := ih
      obtain ⟨W, ⟨e⟩⟩ := exists_pairIso Y Z
      refine ⟨W, e.p ≫ f + e.q ≫ g, p.sum e.iso.symm hf hg, ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | js
      · exact ⟨e.pack y 0, by
          rw [act_add, LinearMap.add_apply, act_comp, act_comp, e.p_pack, e.q_pack,
            map_zero, add_zero, hy]⟩
      · obtain ⟨z, hz⟩ := k j js
        exact ⟨e.pack 0 z, by
          rw [act_add, LinearMap.add_apply, act_comp, act_comp, e.p_pack, e.q_pack,
            map_zero, zero_add, hz]⟩
  obtain ⟨Y, f, hy, k⟩ := aux Finset.univ
  exact p.epi f (fun x => show x ∈ (act f).range from
    mem_of_basisVec fun i _ => k i (Finset.mem_univ _)) hy

end Sheet

namespace Ink

/-! ## Word span implies generation -/

variable (o : Ink S F J) {P : S.Obj → Prop}

/-- Predicate on series for fixed input. -/
def Writes (x : X.V) (t : List (Letter F J) →₀ ℂ) : Prop :=
  ∃ L : X.V →ₗ[ℂ] ℂ, ∀ w, L (o.play w x) = t w

variable {o} in
omit [HasZeroObject C] [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C] [S.Good] [Linear ℚ C] [NumberField F] [Preadditive C] [HasShift C ℤ] in
theorem Writes.mono {x : X.V} (i : X.hom Y) {t}
    (h : o.Writes (act i x) t) : o.Writes x t := by
  obtain ⟨L, k⟩ := h
  exact ⟨L.comp (act i), fun w => by rw [LinearMap.comp_apply, ← play_act, k]⟩

/-- Subspace of available word series in one input grade. -/
def words (p : Closed P) (a : ℕ) : Submodule ℂ (List (Letter F J) →₀ ℂ) where
  carrier := {t | ∃ (X : S.Obj) (x : X.V), P X ∧ Point X.d a x ∧ o.Writes x t}
  zero_mem' := by
    obtain ⟨X, z⟩ := exists_zero S
    exact ⟨X, 0, p.zero X z, .zero, 0, fun _ => rfl⟩
  smul_mem' := by
    rintro r t ⟨X, x, g, gx, L, h⟩
    exact ⟨X, x, g, gx, r • L, fun w => by rw [LinearMap.smul_apply, h, Finsupp.smul_apply]⟩
  add_mem' := by
    rintro s t ⟨X, x, hx, gx, h⟩ ⟨Y, y, hy, gy, k⟩
    obtain ⟨Z, ⟨e⟩⟩ := exists_pairIso X Y
    rw [← e.p_pack x y] at h
    rw [← e.q_pack x y] at k
    obtain ⟨L, l⟩ := h.mono e.p
    obtain ⟨M, m⟩ := k.mono e.q
    exact ⟨Z, _, p.sum e.iso.symm hx hy, e.point gx gy, L + M,
      fun w => by rw [LinearMap.add_apply, l, m, Finsupp.add_apply]⟩

def Spans (p : Closed P) : Prop := ∀ a, o.words p a = ⊤

variable {o} {p : Closed P}

omit [IsTriangulated C] [Linear ℚ C] [NumberField F] in
theorem Spans.finite (h : o.Spans p) (a : ℕ)
    {I : Type*} [Fintype I] (t : I → List (Letter F J) →₀ ℂ) :
    ∃ (X : S.Obj) (x : X.V), P X ∧ Point X.d a x ∧ ∀ i, o.Writes x (t i) := by
  classical
  have aux (s : Finset I) :
      ∃ (X : S.Obj) (x : X.V), P X ∧ Point X.d a x ∧ ∀ i ∈ s, o.Writes x (t i) := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨X, z⟩ := exists_zero S
      exact ⟨X, 0, p.zero X z, .zero, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨X, x, hx, gx, k⟩ := ih
      obtain ⟨Y, y, hy, gy, l⟩ : t i ∈ o.words p a := by rw [h]; trivial
      obtain ⟨Z, ⟨e⟩⟩ := exists_pairIso X Y
      refine ⟨Z, _, p.sum e.iso.symm hx hy, e.point gx gy, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | js
      · apply Writes.mono e.q
        rw [e.q_pack]; exact l
      · apply Writes.mono e.p
        rw [e.p_pack]; exact k j js
  simpa only [Finset.mem_univ, true_implies] using aux Finset.univ

omit [IsTriangulated C] [Linear ℚ C] in
theorem Spans.probes (h : o.Spans p) : o.ProbeLaw := by
  intro a b _
  obtain ⟨X, x, _, g, k⟩ := h.finite a (fun r => Finsupp.single (single F J a b r) 1)
  refine ⟨X, x, g, fun _ r => ?_⟩
  obtain ⟨L, l⟩ := k r
  exact ⟨L, fun w _ => l w⟩

/-- Generation follows from word span by saturation.

Given a basis input of X, choose an auxiliary input in an object Y
belonging to our closed collection P, with word series realizing all
those of the original input. Consider the pair in X ⊕ Y. Saturation
implies it generates a subobject Z contained in an ℂ-linear graph over
Y on fibres. Thus Z injects into Y, belongs to P, and maps to X reaching
the given input. Do this for all basis inputs; then X is in P. -/
theorem Spans.generate (h : o.Spans p) (s : o.Saturated) (X : S.Obj) : P X := by
  apply p.of_cover
  intro i
  obtain ⟨a, e⟩ : ∃ a : ℕ, X.d i = a :=
    ⟨(X.d i).toNat, (Int.toNat_of_nonneg (X.nonneg i)).symm⟩
  have gi := point_basis X.d i
  rw [e] at gi
  let t (j : X.ι) := Finsupp.ofSupportFinite _ (prod_support_finite (o.grade X) (o.finite X) j i)
  obtain ⟨Y, y, hy, gy, k⟩ := h.finite a t
  obtain ⟨Z, z, f, q, c, g, eq, rfl, inj⟩ := common gi gy
  refine ⟨Z, f, p.mono q ?_ hy, z, eq⟩
  rw [injective_iff_map_eq_zero]
  intro v hv
  apply inj v _ hv
  funext j
  obtain ⟨L, l⟩ := k j
  let D := LinearMap.proj j ∘ₗ act f - L ∘ₗ act q
  have : v ∈ LinearMap.ker D := by
    apply s.fill g c
    intro w
    change act f (o.play w z) j - L (act q (o.play w z)) = 0
    rw [← play_act, ← play_act, l, eq, play_eq, basisVec, mulVec_single_one]
    exact sub_self _
  change act f v j - L (act q v) = 0 at this
  rw [hv, map_zero, sub_zero] at this
  exact this

end Ink
end OAI.NumberTheory.Transcendence.MixedTate.MT
