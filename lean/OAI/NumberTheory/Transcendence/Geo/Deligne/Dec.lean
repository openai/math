module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.WDiag
public import OAI.NumberTheory.Transcendence.Geo.Cx.Subquot

/-!
# Décalage

Deligne décalage as an additive endofunctor on `WObj` and diagrams.

The defining subcomplex is `X.Dec w`; the shifted complex is `X.dec`.
-/

@[expose] public section
noncomputable section

open CategoryTheory Function

namespace OAI.NumberTheory.Transcendence.Deligne

open Cx

universe u

namespace WObj

variable (X : WObj) (m : ℤ)

abbrev S : X.tot.Subcomplex := (X.inc m).range

variable {i j : ℤ}

lemma mem_S (x : X.tot.E i) :
    x ∈ X.S m i ↔ ∃ y, (X.inc m).f i y = x := Iff.rfl

lemma mem_S_inc (x : (X.W m).E i) :
    (X.inc m).f i x ∈ X.S m i := ⟨x,rfl⟩

lemma S_step : X.S (m-1) ≤ X.S m := by
  rintro i _ ⟨x,rfl⟩
  exact ⟨_,X.inc_up m x⟩

lemma mono_S : Monotone X.S :=
  monotone_int_of_le_succ fun k => by simpa using X.S_step (k+1)

lemma π_eq_zero (x : (X.W m).E i) :
    (X.π m).f i x = 0 ↔ (X.inc m).f i x ∈ X.S (m-1) i := by
  rw [(X.exact m).exact i x]
  exact exists_congr fun y => by rw [← X.inc_up, (X.inj m i).eq_iff]

/-- The décalage subcomplex. -/
def Dec (w : ℤ) : X.tot.Subcomplex where
  obj i := X.S (w-i) i ⊓ (X.S (w-(i+1)) (i+1)).comap (X.tot.d rfl)
  d_mem := by
    rintro i _ rfl x ⟨_,hx⟩
    refine ⟨hx, ?_⟩
    change X.tot.d rfl (X.tot.d rfl x) ∈ X.S (w-(i+1+1)) _
    rw [d_d]
    exact AddSubgroup.zero_mem _

lemma mem_Dec (w : ℤ) (x : X.tot.E i) :
    x ∈ X.Dec w i ↔ x ∈ X.S (w-i) i ∧ X.tot.d rfl x ∈ X.S (w-(i+1)) (i+1) :=
  Iff.rfl

lemma mem_Dec' (w : ℤ) (e : m = w-i) (h : i+1=j) (x : X.tot.E i) :
    x ∈ X.Dec w i ↔ x ∈ X.S m i ∧ X.tot.d h x ∈ X.S (m-1) j := by
  subst j m
  rw [sub_sub]
  exact mem_Dec ..

lemma mono_Dec : Monotone X.Dec :=
  fun _ _ h _ _ hx =>
    ⟨X.mono_S (by omega) _ hx.1, X.mono_S (by omega) _ hx.2⟩

lemma mem_Dec_inc (w : ℤ) (e : m = w-i) (x : (X.W m).E i) :
    (X.inc m).f i x ∈ X.Dec w i ↔ (X.gr m).Cycle ((X.π m).f i x) := by
  rw [X.mem_Dec' m w e rfl, and_iff_right (X.mem_S_inc m x), Cx.Cycle,
    (X.inc m).comm, (X.π m).comm, π_eq_zero]

@[implicit_reducible] def dec : WObj where
  tot := X.tot
  W w := (X.Dec w).cx
  gr w := (X.Dec w).subquot (X.Dec (w-1))
  inc w := (X.Dec w).ι
  up _ := Subcomplex.inclusion (X.mono_Dec (by omega))
  π w := (X.Dec w).πsq _
  inj w _ := (X.Dec w).val_injective
  up_inc _ := rfl
  exact _ := Subcomplex.shortExact_subquot _

lemma dec_S (w : ℤ) : X.dec.S w = X.Dec w :=
  Subcomplex.ext fun _ x => ((X.Dec w).mem_iff x).symm

lemma mem_dec_S (w : ℤ) (x : X.tot.E i) :
    x ∈ X.dec.S w i ↔ x ∈ X.S (w-i) i ∧ X.tot.d rfl x ∈ X.S (w-(i+1)) (i+1) := by
  rw [dec_S]
  exact mem_Dec ..

lemma map_Dec (Y : WObj) (f : X.tot ⟶ₖ Y.tot)
    (h : ∀ m, f.MapsTo (X.S m) (Y.S m)) (w : ℤ) :
    f.MapsTo (X.Dec w) (Y.Dec w) := by
  intro i x
  rw [mem_Dec, mem_Dec, f.comm]
  exact fun hx => ⟨h _ hx.1, h _ hx.2⟩

variable {X} {Y : WObj}

lemma Hom.map_S (f : X ⟶ Y) (m : ℤ) :
    f.tot.MapsTo (X.S m) (Y.S m) := by
  rintro _ _ ⟨x,rfl⟩
  exact ⟨_,(f.inc_comm_apply m x).symm⟩

lemma Hom.map_Dec (f : X ⟶ Y) (w : ℤ) :
    f.tot.MapsTo (X.Dec w) (Y.Dec w) :=
  X.map_Dec Y f.tot f.map_S w

@[implicit_reducible] def Hom.dec (f : X ⟶ Y) : X.dec ⟶ Y.dec where
  tot := f.tot
  W w := f.tot.restrict (f.map_Dec w)
  gr w := f.tot.subquot (f.map_Dec w) (f.map_Dec _)
  inc_comm _ := rfl
  π_comm _ := rfl

@[implicit_reducible] def decF : WObj ⥤ WObj where
  obj := dec
  map := Hom.dec
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

instance : decF.Additive where map_add := Hom.ext rfl

lemma Positive.mem_S_low (h : X.Positive) {m : ℤ} (hm : m < 0) {x : X.tot.E i}
    (hx : x ∈ X.S m i) : x = 0 := by
  obtain ⟨x,rfl⟩ := hx
  have := h.bot m hm i
  rw [Subsingleton.elim x 0, map_zero]

lemma Positive.dec_low (h : X.Positive) (w i : ℤ) (hw : w < i ∨ i < 0) :
    Subsingleton ((X.dec.W w).E i) := by
  constructor
  intro x y
  apply (X.Dec w).val_ext
  rcases hw with hi|hi
  · exact (h.mem_S_low (by omega) ((X.Dec w).val_mem x).1).trans
      (h.mem_S_low (by omega) ((X.Dec w).val_mem y).1).symm
  · have := h.nonneg i hi
    exact Subsingleton.elim ..

lemma Positive.dec_bot (h : X.Positive) (w : ℤ) (hw : w < 0) (i : ℤ) :
    Subsingleton ((X.dec.W w).E i) :=
  h.dec_low w i (by omega)

lemma Positive.dec_high (h : X.Positive) (w i : ℤ) (hw : 2*i + 3 ≤ w) :
    Bijective ((X.dec.inc w).f i) :=
  ⟨X.dec.inj w i, fun x => (X.mem_dec_S w x).mpr
    ⟨h.top _ _ (by omega) _, h.top _ _ (by omega) _⟩⟩

end WObj

namespace WDiag

attribute [local implicit_reducible] WObj.totF WObj.WF WObj.grF

variable {J : Type*} [Category* J]

open CategoryTheory.Functor

@[implicit_reducible] def dec (X : WDiag J) : WDiag J where
  __ := unpack.obj (pack.obj X ⋙ WObj.decF)
  tot := X.tot

@[implicit_reducible] def Hom.dec {X Y : WDiag J} (f : X ⟶ Y) : X.dec ⟶ Y.dec where
  __ := unpack.map (whiskerRight (pack.map f) WObj.decF)
  tot := f.tot

@[implicit_reducible] def decF : WDiag J ⥤ WDiag J where
  obj := dec
  map := Hom.dec
  map_id _ := Hom.ext rfl
  map_comp _ _ := Hom.ext rfl

instance : (decF (J := J)).Additive where map_add := Hom.ext rfl

variable (X : WDiag J)

/-- Criterion to land in the shifted weight subcomplex. -/
lemma mem_dec (w : ℤ) (i : J) {n : ℤ} (x : (X.tot.obj i).E n) :
    x ∈ Set.range (((X.dec.inc w).app i).f n) ↔
      x ∈ Set.range (((X.inc (w-n)).app i).f n) ∧
      (X.tot.obj i).d rfl x ∈ Set.range (((X.inc (w-(n+1))).app i).f (n+1)) :=
  (X.obj i).mem_dec_S w x

variable {J' : Type*} [Category* J'] (Y : WDiag J')

lemma map_dec_over (F : J ⥤ J') (f : NatX X.tot (F ⋙ Y.tot))
    (h : ∀ m i n x,
      (f.app i).f n (((X.inc m).app i).f n x) ∈ Set.range (((Y.inc m).app (F.obj i)).f n))
    (w : ℤ) :
    ∃ g : NatX (X.dec.W w) (F ⋙ Y.dec.W w),
      ((Y.dec.inc w).whisker F).comp g = f.comp (X.dec.inc w) := by
  have k (i) : (f.app i).MapsTo ((X.obj i).Dec w) ((Y.obj (F.obj i)).Dec w) := by
    refine (X.obj i).map_Dec (Y.obj (F.obj i)) (f.app i) ?_ w
    rintro m n _ ⟨x,rfl⟩
    exact h m i n x
  exact ⟨{
    app i := (f.app i).restrict (k i)
    naturality e := Cx.Hom.ext fun n x => Subtype.ext
      (congrArg (fun a => Cx.Hom.f a n x.val) (f.naturality e)) }, rfl⟩

lemma map_dec (Y : WDiag J) (f : NatX X.tot Y.tot)
    (h : ∀ m i n x, (f.app i).f n (((X.inc m).app i).f n x) ∈ Set.range (((Y.inc m).app i).f n))
    (w : ℤ) :
    ∃ g : NatX (X.dec.W w) (Y.dec.W w),
      (Y.dec.inc w).comp g = f.comp (X.dec.inc w) :=
  X.map_dec_over Y (𝟭 J) f h w

private lemma pair_dec_aux (X : WObj) (Y : WObj) (Z : WObj)
    (p : Pairing X.tot Y.tot Z.tot)
    (h : ∀ a b c, a+b=c → p.MapsTo (X.S a) (Y.S b) (Z.S c)) (a b : ℤ) :
    p.MapsTo (X.Dec a) (Y.Dec b) (Z.Dec (a+b)) := by
  intro i j k e x y hx hy
  rw [WObj.mem_Dec] at *
  refine ⟨h _ _ _ (by omega) _ hx.1 hy.1, ?_⟩
  rw [p.leibniz _ rfl rfl]
  exact AddSubgroup.add_mem _ (h _ _ _ (by omega) _ hx.2 hy.1)
    (AddSubgroup.zsmul_mem _ (h _ _ _ (by omega) _ hx.1 hy.2) _)

lemma pair_dec (Y : WDiag J) (Z : WDiag J)
    (p : PairingF X.tot Y.tot Z.tot)
    (h : ∀ a b i {m n k : ℤ} (e : m+n=k) x y,
      (p.app i).f e (((X.inc a).app i).f m x) (((Y.inc b).app i).f n y)
        ∈ Set.range (((Z.inc (a+b)).app i).f k))
    (a b : ℤ) :
    ∃ q : PairingF (X.dec.W a) (Y.dec.W b) (Z.dec.W (a+b)),
      q.Maps p (X.dec.inc a) (Y.dec.inc b) (Z.dec.inc (a+b)) :=
  ⟨{
    app i := (p.app i).restrict (pair_dec_aux (X.obj i) (Y.obj i) (Z.obj i) (p.app i) (by
      rintro _ _ _ rfl _ _ _ e _ _ ⟨x,rfl⟩ ⟨y,rfl⟩
      exact h _ _ _ e x y) a b)

    naturality f _ _ _ e x y := Subtype.ext (p.naturality f e x.val y.val)
  }, fun _ _ _ _ _ _ _ => rfl⟩

end WDiag

end OAI.NumberTheory.Transcendence.Deligne
