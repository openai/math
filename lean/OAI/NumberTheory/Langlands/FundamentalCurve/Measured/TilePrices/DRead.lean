module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.Lattice
public import OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices.Fund
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.DSym

/-!
# Reading valuation symbols

As for harmonic sections, a valuation symbol at a wide evaluation has a
well-defined reading in the sequence lattice. Though we do not need to put
a real vector space structure on this lattice, the reading of a scalar
multiple satisfies the expected domination by an integer.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices

open CategoryTheory Filter Topology

variable {k : Type} [Field k] {R B C : CommAlgCat.{0} k} {P : Patch R} {A : Atlas R P}
  {s t u : P.Tile} (T : TilePrices A)

open Forms Sites

variable {I : Type} {l : Filter I}

/-- Entrywise morphism into the sequence lattice. -/
def relay (l : Filter I) (f : B ⟶ A.F s) : (I → Trop k B) →+ T.Space s l where
  toFun x := T.stamp s l (fun i => Trop.map f.hom (x i))
  map_zero' := by simp; exact map_zero _
  map_add' x y := by simp_rw [Pi.add_apply,map_add,← map_add (T.stamp s l)]; rfl

lemma relay_comp (i : B ⟶ C) (g : C ⟶ A.F s) (x) :
    T.relay l (i ≫ g) x = T.relay l g (fun n => Trop.map i.hom (x n)) :=
  congrArg (T.stamp s l) (funext (fun _ => Trop.map_comp ..))

lemma cut_relay (f : B ⟶ A.F s) (h : t ≤ s) (x) :
    T.cut h (T.relay l f x) = T.relay l (f ≫ A.res h) x :=
  (T.relay_comp ..).symm

lemma relay_abs (f : B ⟶ A.F s) (x) :
    T.relay l f |x| = |T.relay l f x| := by
  unfold relay; simp only [AddMonoidHom.coe_mk,ZeroHom.coe_mk,← stamp_abs]
  exact congrArg _ (funext (fun _ => Trop.map_abs ..))


lemma relay_le (f : B ⟶ A.F s) {x y} (h : ∀ᶠ i in l, x i ≤ y i) :
    T.relay l f x ≤ T.relay l f y :=
  T.stamp_le_of _ _ (h.mono (fun _ hi => Trop.map_mono _ hi))

lemma relay_mono (f : B ⟶ A.F s) : Monotone (T.relay l f) :=
  fun _ _ h => T.relay_le f (Eventually.of_forall h)

local notation "tail" => (atTop : Filter ℕ)

variable {d : Deco B} {f : B ⟶ A.F s}
  {c : Deco C} {g : C ⟶ A.F t} {i : B ⟶ C}

lemma le_loc (hf : Wide d f) {L : ∀ ⦃Y⦄, (Y ⟶ d.test) → Prop}
    (hL : Locally d.test L) {x y : T.Space s l}
    (loc : ∀ t (h : t ≤ s) (a : B) (g : away B a ⟶ A.F t)
      (_ : Wide (d.push (toAway B a)) g), toAway B a ≫ g = f ≫ A.res h →
      L (d.hom_push (toAway B a)).arrow → T.cut h x ≤ T.cut h y) : x ≤ y := by
  rw [← T.cut_id x, ← T.cut_id y]
  refine hf.tile_locally hL (fun t h => T.cut h x ≤ T.cut h y)
    (Subsingleton.elim ..).le ?_ loc
  intro _ _ _ _ d hx hy; exact T.glue_le d (by rwa [cut_cut,cut_cut]) (by rwa [cut_cut,cut_cut])

lemma eq_loc (hf : Wide d f) {L : ∀ ⦃Y⦄, (Y ⟶ d.test) → Prop}
    (hL : Locally d.test L) {x y : T.Space s l}
    (loc : ∀ t (h : t ≤ s) (a : B) (g : away B a ⟶ A.F t)
      (_ : Wide (d.push (toAway B a)) g), toAway B a ≫ g = f ≫ A.res h →
      L (d.hom_push (toAway B a)).arrow → T.cut h x = T.cut h y) : x = y := by
  rw [← T.cut_id x, ← T.cut_id y]
  refine hf.tile_locally hL (fun t h => T.cut h x = T.cut h y)
    (Subsingleton.elim ..) ?_ loc
  intro _ _ _ _ d hx hy; exact T.glue_eq d (by rwa [cut_cut,cut_cut]) (by rwa [cut_cut,cut_cut])

lemma relay_null (hf : Wide d f) {x} (hx : d.DNull x) :
    T.relay tail hf.mer x = 0 := by
  obtain ⟨_,⟨c,hc,hx⟩,ht⟩ := hx
  obtain ⟨M,hM,h⟩ := T.catalog hf hc
  have lim := (ht.const_mul c.bound).const_mul (2*M)
  rw [mul_zero,mul_zero] at lim
  refine T.stamp_zero.mpr (squeeze_zero (fun _ => (T.val _).nonneg (abs_nonneg _)) (fun n => ?_)
    lim)
  have hz := (hx n).post hf.mer
  rw [hf.mer_mer,Trop.map_abs] at hz
  exact hz.2.price_bound _ hM h

lemma cut_mer (hf : Wide d f) (h : t ≤ s) (hi : d.Hom c i)
    (hg : Wide c g) (sq : i ≫ g = f ≫ A.res h) (x) :
    T.cut h (T.relay tail hf.mer x) = T.relay tail hg.mer (hi.dSeq x) := by
  rw [cut_relay,hf.res_mer,← (hf.res h).map_mer hi hg sq,T.relay_comp]
  rfl

lemma relay_zero (hf : Wide d f) {x} (hx : d.DOk x) (he : d.dsym x = 0) :
    T.relay tail hf.mer x = 0 := by
  apply T.eq_loc hf (Deco.dsym_zero_locally hx he)
  intro _ h _ _ hg sq hy
  rw [T.cut_mer hf h (d.hom_push _) hg sq,map_zero]
  exact T.relay_null hg hy

lemma relay_eq (hf : Wide d f) {x y} (hx : d.DOk x) (hy : d.DOk y) (he : d.dsym x = d.dsym y) :
    T.relay tail hf.mer x = T.relay tail hf.mer y := by
  rw [← sub_eq_zero,← map_sub]
  exact T.relay_zero hf (hx.sub hy) (by rw [Deco.dsym_sub hx hy,he,sub_self])

/-- The constraint for a section value. -/
def DValue (f : B ⟶ A.F s) (x : d.DSym) (v : T.Space s tail) : Prop :=
  ∀ {t} (h : t ≤ s) {C : CommAlgCat.{0} k} {c : Deco C} {i} (hi : d.Hom c i)
    {g : C ⟶ A.F t} (hg : Wide c g), i ≫ g = f ≫ A.res h →
    ∀ e, c.DOk e → c.dsym e = hi.dmap x → T.cut h v = T.relay tail hg.mer e

variable {T} {x : d.DSym} {v : T.Space s tail}

lemma DValue.cut (hv : T.DValue f x v) (h : t ≤ s) (hi : d.Hom c i)
    (sq : i ≫ g = f ≫ A.res h) :
    T.DValue g (hi.dmap x) (T.cut h v) := by
  intro _ a _ _ _ hj _ hl e y oy hy
  rw [cut_cut]
  exact hv (a.trans h) (hi.comp hj) hl (by
    rw [Category.assoc,e,← Category.assoc,sq,Category.assoc,A.comp]) _ oy (by
      rw [hy,hi.dmap_comp])

lemma dvalue_glue {l r} (d : Split s l r)
    (hl : T.DValue (f ≫ A.res d.left) x (T.cut d.left v))
    (hr : T.DValue (f ≫ A.res d.right) x (T.cut d.right v)) :
    T.DValue f x v := by
  intro t h C c i hi g hg sq y oy hy

  have aux u (m : u ≤ s) (hv : T.DValue (f ≫ A.res m) x (T.cut m v)) :
      T.cut (show t ⊓ u ≤ t from inf_le_left) (T.cut h v) =
      T.cut inf_le_left (T.relay tail hg.mer y) := by
    rw [cut_relay,hg.res_mer,cut_cut,← T.cut_cut m inf_le_right]
    exact hv _ hi _ (by rw [← Category.assoc,sq,Category.assoc,Category.assoc,A.comp,A.comp]) y oy hy
  exact T.glue_eq (d.cut h) (aux _ _ hl) (aux _ _ hr)

lemma DValue.eq (hv : T.DValue f x v) (hf : Wide d f) {e} (oe : d.DOk e) (he : d.dsym e = x) :
    v = T.relay tail hf.mer e := by
  simpa using hv le_rfl d.hom_id hf (by rw [A.id]; rfl) _ oe (by rwa [Deco.dmap_id])

variable (T)

lemma one_dvalue (hf : Wide d f) {a} {p : away B a ⟶ A.F s}
    (ep : toAway B a ≫ p = f)
    {y} (oy : (d.push (toAway B a)).DOk y)
    (hy : (d.push (toAway B a)).dsym y = (d.hom_push _).dmap x) :
    ∃ v, T.DValue f x v := by
  refine ⟨T.relay tail (hf.away ep).mer y, ?_⟩
  intro t h C c i hi g hg sq z oz hz
  have hu : IsUnit ((i ≫ g) a) := by
    rw [sq,← ep,Category.assoc]
    exact (toAway_unit B a).map (p ≫ A.res h).hom
  obtain ⟨l,el⟩ := (principal_toAway C (i a)).exists_lift g hu
  have e : awayMap i a ≫ l = p ≫ A.res h := by
    rw [← cancel_epi (toAway B a),toAway_awayMap_assoc,el,sq,← Category.assoc _ p,ep]
  let j := c.hom_push (toAway C (i a))
  rw [T.cut_mer _ _ (hi.away a) (hg.away el) e,
    ← hg.map_mer j (hg.away el) el,T.relay_comp]
  refine T.relay_eq (y := j.dSeq z) _ (oy.map _) (oz.map j) ?_
  rw [← Deco.Hom.dmap_dsym _ oy,← j.dmap_dsym oz,hy,hz,
    ← Deco.Hom.dmap_comp,← Deco.Hom.dmap_comp]
  congr 2
  exact toAway_awayMap ..

lemma exists_dvalue (hf : Wide d f) (x : d.DSym) : ∃ v, T.DValue f x v := by
  rw [← Category.comp_id f,← A.id]
  apply hf.tile_locally (Deco.locally_dsym x) (fun t h => ∃ v, T.DValue (f ≫ A.res h) x v)
  · refine ⟨0, ?_⟩
    intro t h
    obtain rfl := le_bot_iff.mp h
    intros
    exact Subsingleton.elim ..
  · rintro t l r h d ⟨v,hv⟩ ⟨w,hw⟩
    obtain ⟨z,rfl,rfl⟩ := T.glue_space d v w
    exact ⟨z,dvalue_glue d (by rwa [Category.assoc,A.comp]) (by rwa [Category.assoc,A.comp])⟩
  · rintro t h a g _ sq ⟨y,oy,e⟩
    exact T.one_dvalue (hf.res h) sq oy e

lemma DValue.unique {T : TilePrices A} {v w}
    (hv : T.DValue f x v) (hf : Wide d f) (hw : T.DValue f x w) : v = w := by
  apply T.eq_loc hf (Deco.locally_dsym x)
  rintro t h a g hg sq ⟨y,oy,e⟩
  exact (hv h (d.hom_push _) hg sq y oy e).trans (hw h (d.hom_push _) hg sq y oy e).symm

/-- Reading. -/
def dread (hf : Wide d f) : d.DSym →+ T.Space s tail where
  toFun x := (T.exists_dvalue hf x).choose
  map_zero' := (DValue.eq (T.exists_dvalue hf 0).choose_spec hf .zero d.dsym_zero).trans (map_zero _)
  map_add' x y := by
    apply T.eq_loc hf ((Deco.locally_dsym x).and (Deco.locally_dsym y))
    rintro t h a g hg sq ⟨⟨u,ou,eu⟩,⟨v,ov,ev⟩⟩
    let j := d.hom_push (toAway B a)
    rw [map_add,(T.exists_dvalue hf x).choose_spec h j hg sq _ ou eu,
      (T.exists_dvalue hf y).choose_spec h j hg sq _ ov ev,← map_add]
    exact (T.exists_dvalue hf _).choose_spec h j hg sq _ (ou.add ov)
      ((Deco.dsym_add ou ov).trans ((congrArg₂ _ eu ev).trans (map_add j.dmap ..).symm))

lemma dread_dsym (hf : Wide d f) {x} (hx : d.DOk x) :
    T.dread hf (d.dsym x) = T.relay tail hf.mer x :=
  DValue.eq (T.exists_dvalue hf _).choose_spec hf hx rfl

lemma cut_dread (hf : Wide d f) (h : t ≤ s) (hi : d.Hom c i) (hg : Wide c g)
    (sq : i ≫ g = f ≫ A.res h) (x) :
    T.cut h (T.dread hf x) = T.dread hg (hi.dmap x) :=
  DValue.unique (DValue.cut (T.exists_dvalue hf x).choose_spec h hi sq)
    hg (T.exists_dvalue hg _).choose_spec

lemma cut_dread_self (hf : Wide d f) (h : t ≤ s) (x) :
    T.cut h (T.dread hf x) = T.dread (hf.res h) x := by
  simpa using T.cut_dread hf h d.hom_id (hf.res h) (by rw [Category.id_comp]) x

lemma map_dread (hf : Wide d f) (hi : d.Hom c i) {g : C ⟶ A.F s} (hg : Wide c g)
    (sq : i ≫ g = f) (x) :
    T.dread hf x = T.dread hg (hi.dmap x) := by
  simpa using T.cut_dread hf le_rfl hi hg (by rw [sq,A.id,Category.comp_id]) x

lemma dread_dom (hf : Wide d f) {x y} (hy : d.DOk y) (hx : |x| ≤ |y|) :
    |T.dread hf (d.dsym x)| ≤ |T.dread hf (d.dsym y)| := by
  rw [T.dread_dsym hf hy,T.dread_dsym hf (hy.mono hx),← relay_abs,← relay_abs]
  exact T.relay_mono _ hx

lemma dread_smul (hf : Wide d f) {r : ℝ} {n : ℕ} (hr : |r| < n) (x) :
    |T.dread hf (r • x)| ≤ n • |T.dread hf x| := by
  apply T.le_loc hf (Deco.locally_dsym x)
  rintro t h a g hg sq ⟨y,⟨e,hy⟩,ey⟩
  obtain ⟨q,hq⟩ := _root_.OAI.NumberTheory.Langlands.HeckeLFunctions.exists_fast r e
  change (d.push (toAway B a)).dsym y = (d.hom_push _).dmap x at ey
  rw [cut_abs,T.cut_dread hf h (d.hom_push _) hg sq,map_smul,map_nsmul,cut_abs,
    T.cut_dread hf h (d.hom_push _) hg sq,← ey,← Deco.dsym_fast hy hq,
    T.dread_dsym hg hy.ok,T.dread_dsym hg (hy.ok.scale q),← relay_abs,← relay_abs,← map_nsmul]
  refine T.relay_le _ ?_
  filter_upwards [hq.lim.abs.eventually (gt_mem_nhds hr)] with i hi
  change |q i • y i| ≤ n • |y i|
  apply (Deco.DPays.abs_smul_le ..).trans
  rw [← Nat.cast_smul_eq_nsmul ℚ]
  exact smul_le_smul_of_nonneg_right (by exact_mod_cast hi.le) (abs_nonneg _)

end OAI.NumberTheory.Langlands.FundamentalCurve.Measured.TilePrices
