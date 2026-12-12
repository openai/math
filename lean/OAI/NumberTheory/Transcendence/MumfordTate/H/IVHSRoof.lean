module

public import OAI.NumberTheory.Transcendence.Geo.Katz.CoeffJet
public import OAI.NumberTheory.Transcendence.Geo.Topos.AbShift
public import OAI.NumberTheory.Transcendence.Geo.Topos.GodExact
public import OAI.NumberTheory.Transcendence.Geo.Topos.Trunc

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS

namespace Roof
open Function

lemma qiso_of_kernel {X Y : Cx} (f : X ⟶ₖ Y)
    (s : ∀ i, Surjective (f.f i))
    (e : ∀ {i j} (h : i+1=j) x, X.Cycle x → f.f j x = 0 →
      ∃ y, f.f i y = 0 ∧ X.d h y = x) : f.Qiso := by
  rw [(f.shortExact_ker s).qiso_g_iff]
  intro j
  refine subsingleton_of_forall_eq 0 fun z => ?_
  obtain ⟨x, hx, rfl⟩ := Cx.cl_surj z
  rw [Cx.cl_eq_zero hx]
  obtain ⟨y, hy, e'⟩ := e (sub_add_cancel j 1) _ (hx.map f.ker.ι) x.2
  exact ⟨f.ker.sub y hy, f.ker.val_injective e'⟩

namespace Point

variable {A : CDGA} {B : CDGA} {D : A.JetData B}
  (g : D.Good) (p : ℤ)

def filtr : g.cx.Subcomplex where
  obj i := (A.cx.cut p i).prod (B.cx.cut (p - 1) i)
  d_mem {i j} h {x} hx := by
    refine ⟨fun hj => ?_, (B.cx.cut (p - 1)).d_mem h hx.2⟩
    have : x = 0 := Prod.ext (hx.1 (by omega)) (hx.2 (by omega))
    rw [this, map_zero]
    rfl

lemma mapsTo : g.p.MapsTo (filtr g p) (B.cx.cut p) :=
  fun {_ _} hx => Cx.cut.mapsTo D.π.cx p hx.1

-- Filtered version of Katz.Jet Regular.qiso
lemma qiso (r : D.Regular) :
    (g.p.restrict (mapsTo g p)).Qiso := by
  apply qiso_of_kernel
  · intro i y
    by_cases hi : p ≤ i
    · obtain ⟨x, eq⟩ := g.surj i y.1
      refine ⟨⟨(x, 0), fun h => (h hi).elim, fun _ => rfl⟩, Subtype.ext eq⟩
    · exact ⟨0, (map_zero _).trans (Subtype.ext (y.2 hi)).symm⟩
  · rintro i j e ⟨⟨x, y⟩, hx, hy⟩ hc hz
    obtain ⟨z, rfl⟩ := g.exists_incl_eq e x (congrArg Subtype.val hz)
    refine ⟨⟨(0, -z), fun _ => rfl, ?_⟩,
      Subtype.ext (map_zero (D.π.component i)), Subtype.ext (Prod.ext ?_ ?_)⟩
    · intro hi
      change -z = 0
      rw [neg_eq_zero, ← (r.inj e).eq_iff, map_zero]
      exact hx (by omega)
    · change A.diff e 0 - g.incl e (-z) = _
      rw [map_zero, map_neg, zero_sub, neg_neg]
    · change B.diff e (-z) = y
      rw [map_neg, ← (r.inj rfl).eq_iff, map_neg,
        ← g.diff_incl e rfl, ← sub_eq_zero]
      exact congrArg Prod.fst (congrArg Subtype.val hc)

end Point

variable {S T : Site}

/-- Hodge cut. -/
abbrev F (X : CxSh S) (p : ℤ) := (X.cut p).cx

def cutMap {X : CxSh S} {Y : CxSh T} (f : X.Arrow Y) (p : ℤ) :
    (F X p).Arrow (F Y p) := f.restrict (CxSh.cut.mapsTo f p)

def down (X : CxSh S) (p : ℤ) : (F X p).Hom (F X (p - 1)) :=
  CxSh.Subcomplex.inclusion (CxSh.cut.antitone (by omega))

variable {A B : CDGASh S} {D : A.JetData B}
  (g : D.Good) (p : ℤ)

def fst (i : ℤ) : (g.cx.term i).Hom (A.cx.term i) where
  app _ := .fst _ _
  map := by intro U s h; exact h.1

def filtr : g.cx.Subcomplex where
  stalk a := Point.filtr (g a) p
  isOpen i :=
    (((A.cx.cut p).isOpen i).preimage (fst g i).map).and
      (((B.cx.cut (p - 1)).isOpen i).preimage (g.q.map i))

abbrev J := (filtr g p).cx

def u : (J g p).Hom (F B.cx p) :=
  g.p.restrict (fun a => Point.mapsTo (g a) p)

lemma qiso (r : D.Regular) : (u g p).Qiso :=
  fun a => Point.qiso (g a) p (r a)

def v : (J g p).Hom (F B.cx (p - 1)) :=
  g.q.restrict (fun _ {_ _} h => h.2)

section
variable {V : Site}

/-- Hypercohomology of a composite. -/
lemma hcomp {X Y Z : CxSh S}
    (v : Y.Hom Z) (u : X.Hom Y) (n) (x) :
    (v.comp u).rg.H n x = v.rg.H n (u.rg.H n x) := by
  rw [CxSh.Hom.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

lemma acomp {X : CxSh S} {Y : CxSh T} {Z : CxSh V}
    (v : Y.Arrow Z) (u : X.Arrow Y) (n) (x) :
    (v.comp u).rg.H n x = v.rg.H n (u.rg.H n x) := by
  rw [CxSh.Arrow.rg_comp, Cx.Hom.comp_H, AddMonoidHom.comp_apply]

end

section
variable {X Y Z : CxSh S} (f : X.Hom Z) (b : Y.Hom Z)

def preimage : X.Subcomplex := (b.range.π.comp f).ker

lemma mem_preimage {a : S.pt} {i} (x) :
    x ∈ preimage f b a i ↔ ∃ y, (b.app a).f i y = (f.app a).f i x :=
  (b.range a).π_eq_zero _

lemma lift_preimage (hf : ∀ a i, Surjective ((f.app a).f i)) {n x y}
    (h : f.rg.H n x = b.rg.H n y) :
    ∃ z, (preimage f b).ι.rg.H n z = x := by
  have s := (b.range.π.comp f).shortExact_ker (fun a i =>
    (b.range.π_surjective a i).comp (hf a i))
  apply (s.rg.exact_mid n x).mp
  rw [hcomp, h, ← hcomp, b.range_comp, CxSh.Hom.rg_zero, Cx.Hom.zero_H]; rfl
end

lemma surjective_v (a : S.pt) (i) :
    Surjective (((v g p).app a).f i) :=
  fun y => ⟨⟨(0, y.1), fun _ => rfl, y.2⟩, rfl⟩

/-! ### Lifting jet classes -/

variable (t : (F B.cx (p - 1)).Hom (F B.cx (p - 1)))

lemma proj_down_short (X : CxSh S) (p : ℤ) :
    CxSh.ShortExact (down X p) (CxSh.cut.proj X (p - 1)) :=
  CxSh.cut.shortExact X (sub_add_cancel p 1)

/-- Pairs whose second component in degree p-1 is divisible by t. -/
def K : (J g p).Subcomplex :=
  let q := CxSh.cut.proj B.cx (p - 1)
  preimage (q.comp (v g p)) (q.comp t)

lemma lift_K {n j x y}
    (h : (v g p).rg.H n j = (down B.cx p).rg.H n x + t.rg.H n y) :
    ∃ z, (K g p t).ι.rg.H n z = j := by
  apply lift_preimage _ _ _ (y := y)
  · rw [hcomp, hcomp, h, map_add,
      ((proj_down_short B.cx p).rg.exact_mid n).apply_apply_eq_zero, zero_add]
  · exact fun a i => ((proj_down_short B.cx p a).surj i).comp (surjective_v g p a i)

lemma divisible_K {a : S.pt} {x} (h : x ∈ K g p t a (p - 1)) :
    ∃ y, (t.app a).f (p - 1) y = ((v g p).app a).f (p - 1) x := by
  obtain ⟨y, hy⟩ := (mem_preimage _ _ _).mp h
  exact ⟨y, Cx.cut.proj_bijective.injective hy⟩

/-! ### Restricting the leading absolute form -/

variable {C : CxSh T} (f : B.cx.Arrow C) {E : AbSh T}

/-- Restriction of absolute degree p forms. -/
structure Restricts (res : E.Hom (C.term p)) where
  k : (f.base.pullAb (A.cx.term p)).Hom E
  comm (a : T.pt) (x) :
    res.app a (k.app a x) = (f.app a).f p ((D.stalk (f.base a)).π.component p x)
  kills (a : T.pt) (y) :
    k.app a ((g (f.base a)).incl (sub_add_cancel p 1)
      (((t.app (f.base a)).f (p - 1) y).1)) = 0

namespace Restricts

variable {g p t f} {res : E.Hom (C.term p)}
  (r : Restricts g p t f res)

lemma lift_aux {X Y : CxSh S} (ff : Y.Arrow C) (b : X.Hom (F Y p))
    (a : (ff.base.pullAb (X.term p)).Hom E)
    (bd : ∀ s x, (X.stalk (ff.base s)).Bdry x → a.app s x = 0)
    (cm : ∀ s x,
      res.app s (a.app s x) = (ff.app s).f p (((b.app (ff.base s)).f p) x).1)
    (n : ℤ) (x) :
    ∃ y, (res.single p).rg.H n y =
      (CxSh.cut.proj C p).rg.H n ((cutMap ff p).rg.H n (b.rg.H n x)) := by
  let aa : (X.term p).Arrow E := ⟨ff.base, a.app, a.map⟩
  let l := aa.liftSingle bd
  refine ⟨l.rg.H n x, ?_⟩
  simp only [← CxSh.Hom.rg_arrow, ← acomp]
  suffices h : (res.single p).arrow.comp l =
      (CxSh.cut.proj C p).arrow.comp ((cutMap ff p).comp b.arrow) by rw [h]
  apply CxSh.Arrow.ext
  · change ff.base.comp (.id T) = ((Geom.id S).comp ff.base).comp (.id T)
    rw [Geom.id_comp]
  intro s
  apply heq_of_eq
  apply Cx.single.lift_ext (n := p)
  intro z
  change Cx.single.val (n := p) (((res.single p).app s).f p
      ((((aa.liftSingle bd).app s).f p) z)) =
    Cx.single.val (n := p) (((CxSh.cut.proj C p).app s).f p
      ((((cutMap ff p).app s).f p) (((b.app (ff.base s)).f p) z)))
  erw [AbSh.Hom.single_app (n := p), Cx.single.val_map (n := p) (i := p),
    AbSh.Arrow.liftSingle_app_f (n := p), AddMonoidHom.comp_apply, Cx.single.val_mk p,
    CxSh.cut.proj_app, Cx.cut.val_proj]
  exact cm s z

include r in
lemma lift {n j x y}
    (h : (v g p).rg.H n j = (down B.cx p).rg.H n x + t.rg.H n y) :
    ∃ z, (res.single p).rg.H n z =
      (CxSh.cut.proj C p).rg.H n ((cutMap f p).rg.H n ((u g p).rg.H n j)) := by
  obtain ⟨w, rfl⟩ := lift_K g p t h
  rw [← hcomp]
  let a := (fst g p).comp (((filtr g p).ι.comp (K g p t).ι).term p)
  apply lift_aux _ _ (r.k.comp (f.base.pullAbHom a))
  · -- the leading component on K kills boundaries
    rintro s _ ⟨x, rfl⟩
    have hx : x.1.1.1 = 0 := x.1.2.1 (by omega)
    change r.k.app s ((A.stalk _).diff (sub_add_cancel p 1) x.1.1.1 -
      (g _).incl (sub_add_cancel p 1)
        (((v g p).app (f.base s)).f (p - 1) x.1).1) = 0
    obtain ⟨y, hy⟩ := divisible_K _ _ _ x.2
    rw [hx, ← hy]
    refine (map_sub (r.k.app s) _ _).trans ?_
    rw [r.kills s y, sub_zero]
    exact (congrArg (r.k.app s) (map_zero _)).trans (map_zero _)
  · exact fun s x => r.comm s x.1.1.1

end Restricts

/-! ### Criterion -/

/-- From cut hypercohomology. -/
def inc (X : CxSh S) (p n : ℤ) : (F X p).Rsections.H n →+ X.Rsections.H n :=
  (X.cut p).ι.rg.H n

lemma inc_cutMap {X : CxSh S} {Y : CxSh T} (ff : X.Arrow Y) (p n : ℤ) (x) :
    inc Y p n ((cutMap ff p).rg.H n x) = ff.rg.H n (inc X p n x) := by
  unfold inc cutMap
  simp only [← CxSh.Hom.rg_arrow, ← acomp, CxSh.Arrow.ι_restrict]

lemma inc_inclusion (X : CxSh S) {p q n} (h : X.cut q ≤ X.cut p) (x) :
    inc X p n ((CxSh.Subcomplex.inclusion h).rg.H n x) = inc X q n x := by
  unfold inc
  rw [← hcomp, CxSh.Subcomplex.ι_inclusion]

lemma inc_down (X : CxSh S) (p n : ℤ) (x) :
    inc X (p - 1) n ((down X p).rg.H n x) = inc X p n x :=
  inc_inclusion X _ x

def Strict (X : CxSh S) : Prop :=
  ∀ p n, Injective (inc X p n)

lemma Strict.surjective {X : CxSh S} (s : Strict X) (p n : ℤ) :
    Surjective ((CxSh.cut.proj X p).rg.H n) := by
  have h := (CxSh.cut.shortExact X (i := p) rfl).rg
  intro y
  apply (h.exact_right rfl y).mp
  apply s
  rw [map_zero, ← inc_inclusion X (CxSh.cut.antitone (show p ≤ p + 1 by omega)),
    (h.exact_left rfl).apply_apply_eq_zero y, map_zero]

variable {n : ℤ}

/-- A connection presented by the Katz roof. -/
structure Graph (d : B.cx.Rsections.H n → B.cx.Rsections.H n) : Prop where
  regular : D.Regular
  eq (x) : d (g.p.rg.H n x) = g.q.rg.H n x

variable {g} {d : B.cx.Rsections.H n → B.cx.Rsections.H n}

set_option maxHeartbeats 800000 in
lemma Graph.filtered (h : Graph g d) (j) :
    d (inc B.cx p n ((u g p).rg.H n j)) =
      inc B.cx (p - 1) n ((v g p).rg.H n j) := by
  let z := (filtr g p).ι.rg.H n j
  have hu : inc B.cx p n ((u g p).rg.H n j) = g.p.rg.H n z := by
    change ((B.cx.cut p).ι.rg.H n) ((u g p).rg.H n j) = _
    exact (hcomp _ _ n j).symm.trans (hcomp g.p (filtr g p).ι n j)
  have hv : inc B.cx (p - 1) n ((v g p).rg.H n j) = g.q.rg.H n z := by
    change ((B.cx.cut (p - 1)).ι.rg.H n) ((v g p).rg.H n j) = _
    exact (hcomp _ _ n j).symm.trans (hcomp g.q (filtr g p).ι n j)
  rw [hu, hv, h.eq]

lemma Graph.transverse (h : Graph g d) (x) :
    d (inc B.cx p n x) ∈ Set.range (inc B.cx (p - 1) n) := by
  obtain ⟨j, rfl⟩ := ((qiso g p h.regular).rg n).surjective x
  exact ⟨_, (h.filtered p j).symm⟩

variable {p t f} {res : E.Hom (C.term p)}

/-- Vanishing of the second fundamental form implies liftability.
Assume strictness on the fiber, specialization surjectivity for
the higher cut and kernel-divisibility for the lower cut. -/
lemma criterion (r : Restricts g p t f res)
    (h : Graph g d)
    (s : Strict C)
    (surj : Surjective ((cutMap f p).rg.H n))
    (ker : ∀ x, (cutMap f (p - 1)).rg.H n x = 0 →
      x ∈ Set.range (t.rg.H n))
    (vanish : ∀ x, f.rg.H n (d (inc B.cx p n x)) ∈ Set.range (inc C p n)) :
    Surjective (res.H (n - p)) := by
  intro z
  obtain ⟨a, rfl⟩ := ((C.term p).shiftEquiv (sub_add_cancel n p)).surjective z
  obtain ⟨c, rfl⟩ := s.surjective p n a
  obtain ⟨b, rfl⟩ := surj c
  obtain ⟨j, rfl⟩ := ((qiso g p h.regular).rg n).surjective b
  obtain ⟨c', hc⟩ := vanish ((u g p).rg.H n j)
  obtain ⟨x, rfl⟩ := surj c'
  obtain ⟨y, hy⟩ := ker ((v g p).rg.H n j - (down B.cx p).rg.H n x) (by
    apply s
    rw [map_zero, inc_cutMap, map_sub, inc_down,
      ← h.filtered, map_sub, ← hc, inc_cutMap, sub_self])
  obtain ⟨w, hw⟩ := r.lift (sub_eq_iff_eq_add'.mp hy.symm)
  rw [← hw, res.shiftEquiv]
  exact ⟨_, rfl⟩

end Roof
end OAI.NumberTheory.Transcendence.MumfordTate.H.IVHS
