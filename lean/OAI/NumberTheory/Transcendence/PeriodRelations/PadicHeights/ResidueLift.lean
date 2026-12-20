module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Lifting

/-!
# Rigid lifting from residue level

Continuing Bounce. These liftings are fully integral throughout.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Jar IsLocalRing
variable {S : Scheme.{0}} {a b c : Jar S} {X Y : AGp S} {ι κ : Type} {p : ℕ}

namespace Jar

lemma find_speck [Finite a] (I : Ideal a) (hI : I ≠ ⊤) (h : I ≠ ⊥) :
    ∃ r ∈ I, r ≠ 0 ∧ Speck r := by
  obtain ⟨n,-,hn⟩ := (Modularity.CNL.isAdic a.R).hasBasis_nhds_zero.mem_iff.mp
    ((isOpen_discrete ({0} : Set a)).mem_nhds rfl)
  have d : ∀ x ∈ I, x ∈ maximalIdeal a ^ n → x = 0 :=
    fun _ _ hx => hn hx
  clear hn
  induction n with
  | zero =>
    exact (h (eq_bot_iff.mpr fun x hx => d x hx (by simp))).elim
  | succ n ih =>
    by_cases e : ∀ x ∈ I, x ∈ maximalIdeal a ^ n → x = 0
    · exact ih e
    push Not at e
    obtain ⟨r,hI',hr,nz⟩ := e
    exact ⟨r,hI',nz,le_maximalIdeal hI hI',fun x hx =>
      d _ (Ideal.mul_mem_right _ _ hI') (by rw [pow_succ]; exact Ideal.mul_mem_mul hr hx)⟩

lemma card_lt [Finite a] [Finite b] (f : a ⟶ b) (s : Function.Surjective f.val)
    (h : ¬ Function.Injective f.val) : Nat.card b < Nat.card a := by
  let := Fintype.ofFinite a
  let := Fintype.ofFinite b
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact Fintype.card_lt_of_surjective_not_injective _ s h

end Jar

namespace Palette

theorem stiff_finite [Finite ι] [Fact p.Prime] [fin : Finite a]
    (v : Palette a Y κ) {u : Palette a X ι} (hu : u.Bounce p)
    (f : a ⟶ b) (sur : Function.Surjective f.val) : Stiff X Y f := by
  induction a using (measure (fun a : Jar S => Nat.card a)).wf.induction generalizing fin with
  | h a ih =>
    by_cases e : RingHom.ker f.val = ⊥
    · exact v.stiff_speck hu (r := 0) ⟨by simp,by simp⟩ f sur (by simp [e])
    obtain ⟨r,hr,nz,s⟩ := find_speck _ (RingHom.ker_ne_top _) e
    have le : Ideal.span {r} ≤ RingHom.ker f.val := by rw [Ideal.span_singleton_le_iff_mem]; exact hr
    obtain ⟨c,q,surq,k⟩ := a.exists_quotient _
      (ne_top_of_le_ne_top (RingHom.ker_ne_top _) le)
    have := Finite.of_surjective _ surq
    have lt := Jar.card_lt q surq (fun inj => nz (inj (by
      rw [map_zero,← RingHom.mem_ker,k,Ideal.mem_span_singleton])))
    obtain ⟨l,rfl⟩ := factor q surq f (k.symm ▸ le)
    exact (v.stiff_speck hu s q surq k).comp (ih c lt (v.res q) (hu.res q) l
      (Function.Surjective.of_comp sur))

end Palette

namespace Jar

lemma glue_scalar (z : ∀ (b : Jar S) [Finite b], (a ⟶ b) → b)
    (hz : ∀ (b c : Jar S) [Finite b] [Finite c] (f : a ⟶ b) (e : b ⟶ c),
      e.val (z b f) = z c (f ≫ e)) :
    ∃ x : a, ∀ (b : Jar S) [Finite b] (f : a ⟶ b), f.val x = z b f :=
  finite_sat (fun b _ f => {x | f.val x = z b f})
    (fun _ _ _ => isClosed_eq (Modularity.CNL.continuous _) continuous_const)
    (fun _ _ _ s => s _)
    (fun _ _ _ _ _ e _ h => (congrArg e.val h).trans (hz _ _ _ _))

lemma glue_small_scalar (z : ∀ (b : Jar S) [Finite b], (a ⟶ b) → maximalIdeal b)
    (hz : ∀ (b c : Jar S) [Finite b] [Finite c] (f : a ⟶ b) (e : b ⟶ c),
      e.val (z b f) = z c (f ≫ e)) :
    ∃ x : maximalIdeal a, ∀ (b : Jar S) [Finite b] (f : a ⟶ b),
      f.val x = z b f := by
  obtain ⟨x,h⟩ := glue_scalar (fun b _ f => (z b f : b)) hz
  obtain ⟨b,_,f,_⟩ := exists_approx (a := a) _ Filter.univ_mem
  exact ⟨⟨x,fun u => (z b f).property (h b f ▸ u.map f.val)⟩,h⟩

end Jar

namespace Palette
variable (v : Palette a Y κ)
include v

lemma glue (f : a ⟶ b)
    (z : ∀ (c : Jar S) [Finite c], (b ⟶ c) → Bulb Y c)
    (h : ∀ (c d : Jar S) [Finite c] [Finite d] (e : b ⟶ c) (j : c ⟶ d),
      relay Y j (z c e) = z d (e ≫ j)) :
    ∃ y : Bulb Y b, ∀ (c : Jar S) [Finite c] (e : b ⟶ c), relay Y e y = z c e := by
  choose x hx using fun i => glue_small_scalar (fun c _ e => v.showAt (f ≫ e) (z c e) i)
    (fun _ _ _ _ e j =>
      congrArg Subtype.val (congrFun ((v.pour (f ≫ e) j _).symm.trans
        (by rw [h,Category.assoc])) i))
  refine ⟨(v.showAt f).symm x, fun c _ e => (v.showAt (f ≫ e)).injective ?_⟩
  rw [pour,Equiv.apply_symm_apply]
  exact funext fun i => Subtype.ext (hx i c e)

lemma test (f : a ⟶ b) {x y : Bulb Y b}
    (h : ∀ (c : Jar S) [Finite c] (e : b ⟶ c), relay Y e x = relay Y e y) :
    x = y :=
  (v.showAt f).injective (funext fun i => Subtype.ext (finite_ext fun c _ e =>
    congrArg Subtype.val (congrFun ((v.pour f e x).symm.trans
      ((congrArg _ (h c e)).trans (v.pour f e y))) i)))

lemma glue_adds (z : ∀ (b : Jar S) [Finite b], (a ⟶ b) → Bulb X b → Bulb Y b)
    (h : ∀ (b : Jar S) [Finite b] (f : a ⟶ b) x y,
      z b f (x+y) = z b f x + z b f y)
    (m : ∀ (b c : Jar S) [Finite b] [Finite c] (f : a ⟶ b) (e : b ⟶ c) x,
      relay Y e (z b f x) = z c (f ≫ e) (relay X e x)) :
    ∃ g : Glyph a X Y, g.Adds ∧ ∀ (b : Jar S) [Finite b] (f : a ⟶ b) x,
      g.send f x = z b f x := by
  choose q hq using fun b (f : a ⟶ b) x => v.glue f
    (fun c _ e => z c (f ≫ e) (relay X e x))
    (by intros; rw [m,Category.assoc,relay_comp])
  have n {b c : Jar S} (f : a ⟶ b) (e : b ⟶ c) (x) :
      relay Y e (q b f x) = q c (f ≫ e) (relay X e x) := by
    apply v.test (f ≫ e)
    intros
    rw [← relay_comp,hq,hq,Category.assoc,relay_comp]
  refine ⟨⟨_,n⟩,?_,fun b _ f x => ?_⟩
  · intro b f x y
    change q b f (x+y) = q b f x + q b f y
    apply v.test f
    intros
    rw [map_add,hq,hq,hq,map_add,h]
  · simpa using hq b f x b (𝟙 b)

lemma glyph_test {g h : Glyph a X Y}
    (e : ∀ (b : Jar S) [Finite b] (f : a ⟶ b) x, g.send f x = h.send f x) :
    g = h :=
  Glyph.ext fun _ f _ => v.test f (by intros; rw [g.moves,h.moves,e])

end Palette

namespace Jar

lemma tip_surj (a : Jar S) : Function.Surjective a.tip.val := residue_surjective

lemma tip_epi {f g : a.residueStage ⟶ b} (h : a.tip ≫ f = a.tip ≫ g) : f = g :=
  Pour.ext (RingHom.ext fun y => by
    obtain ⟨x,rfl⟩ := a.tip_surj y
    exact congrArg (fun k => Pour.val k x) h)

def rim (f : a ⟶ b) : a.residueStage ⟶ b.residueStage :=
  (tip_factor f).choose

lemma tip_rim (f : a ⟶ b) : a.tip ≫ rim f = f ≫ b.tip :=
  (tip_factor f).choose_spec

lemma rim_comp (f : a ⟶ b) (e : b ⟶ c) :
    rim (f ≫ e) = rim f ≫ rim e :=
  tip_epi (by rw [tip_rim,← Category.assoc _ (rim f),tip_rim,Category.assoc,Category.assoc,tip_rim])

lemma rim_tip_comp (e : a.residueStage ⟶ b) : rim (a.tip ≫ e) = e ≫ b.tip :=
  tip_epi (by rw [tip_rim,Category.assoc])

end Jar

lemma Glyph.send_res_id (g : Glyph a X Y) (f : a ⟶ b) :
    (g.res f).send (𝟙 b) = g.send f := by simp

namespace Palette
variable [Finite ι] [Fact p.Prime]
variable (v : Palette a Y κ) {u : Palette a X ι} (hu : u.Bounce p)
include v hu

theorem stiff : Stiff X Y a.tip := by
  have T (b : Jar S) [Finite b] (f : a ⟶ b) : Stiff X Y b.tip :=
    (v.res f).stiff_finite (hu.res f) b.tip b.tip_surj
  constructor
  · intro g hg
    have e (b : Jar S) [Finite b] (f : a ⟶ b) := (T b f).lift (hg.res (rim f))
    choose k hk eq using e
    have n (b c : Jar S) [Finite b] [Finite c] (f : a ⟶ b) (e : b ⟶ c) :
        (k b f).res e = k c (f ≫ e) :=
      (T c (f ≫ e)).eq ((hk b f).res _) (hk c _) (by
        rw [Glyph.res_res,← tip_rim,← Glyph.res_res,eq,eq,rim_comp,Glyph.res_res])
    obtain ⟨l,hl,ll⟩ := v.glue_adds (fun b _ f => (k b f).send (𝟙 b))
      (fun b _ f => hk b f _) (by
        intro b c _ _ f e x
        rw [Glyph.moves,Category.id_comp,← n b c f e,Glyph.send_res_id])
    refine ⟨l,hl,(v.res a.tip).glyph_test ?_⟩
    intro b _ e x
    have t : k b (a.tip ≫ e) = g.res e :=
      (T b (a.tip ≫ e)).eq (hk b _) (hg.res _) (by rw [eq,rim_tip_comp,Glyph.res_res])
    rw [Glyph.send_res,ll,t,Glyph.send_res_id]
  · intro g h hg hh eq
    apply v.glyph_test
    intro b _ f x
    have t := (T b f).eq (hg.res f) (hh.res f) (by
      rw [Glyph.res_res,Glyph.res_res,← tip_rim,← Glyph.res_res,eq,Glyph.res_res])
    rw [← g.send_res_id,t,h.send_res_id]

end Palette

lemma Jar.Bleach.factor {f : a ⟶ b} (hf : Bleach f) :
    ∃ l : a.residueStage ⟶ b, a.tip ≫ l = f :=
  Jar.factor a.tip a.tip_surj f (by rw [ker_tip]; exact hf)

lemma Jar.bleach_tip (a : Jar S) : Bleach a.tip := (a.ker_tip).symm.le

lemma Jar.bleach_residue (l : a.residueStage ⟶ b) : Bleach l := by
  intro x hx
  have : x = 0 := not_ne_iff.mp (fun e => hx (isUnit_iff_ne_zero.mpr e))
  rw [this]; exact Ideal.zero_mem _

lemma Palette.of_residue [Finite ι] {u : Palette a X ι} (h : (u.res a.tip).Bounce p) :
    u.Bounce p := by
  obtain ⟨ha,hp,j,k,e⟩ := h
  obtain ⟨j,rfl⟩ := u.res_surj u a.tip a.tip_surj j
  obtain ⟨k,rfl⟩ := u.res_surj u a.tip a.tip_surj k
  refine ⟨fun i => ha (by simpa using i.map a.tip.val),hp,j,k,?_⟩
  intro b f hf
  obtain ⟨l,rfl⟩ := hf.factor
  exact e l (bleach_residue l)

/-- The formal lifting hypothesis. -/
def Elastic (X : AGp S) (a : Jar S) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (ι : Type) (_ : Finite ι) (u : Palette a X ι), u.Bounce p

lemma Elastic.res (h : Elastic X a) (f : a ⟶ b) : Elastic X b :=
  let ⟨p,hp,ι,fi,u,hu⟩ := h
  ⟨p,hp,ι,fi,u.res f,hu.res f⟩

def lamp (m : X ⟶ Y) (a : Jar S) : Bulb X a →+ Bulb Y a :=
  ((m.pt a.s).comp (cap X a).subtype).codRestrict _ (by
    rintro ⟨x,h⟩
    change X.map a.tip.val a.tip.along x = 0 at h
    change Y.map a.tip.val a.tip.along (m.pt a.s x) = 0
    simpa using congrArg (m.pt a.residueStage.s) h)

@[simp] lemma lamp_val (m : X ⟶ Y) (x : Bulb X a) :
    (lamp m a x).val = m.pt a.s x.val := rfl

lemma lamp_relay (m : X ⟶ Y) (f : a ⟶ b) (x) :
    lamp m b (relay X f x) = relay Y f (lamp m a x) := by
  apply Subtype.ext; simp [val_relay,pour]

lemma lamp_bud (m : X ⟶ Y) (v) : lamp m _ (bud X a v) = bud Y a (m.d a.s v) :=
  Subtype.ext (dualPt_d ..).symm

namespace Glyph

def ofHom (a : Jar S) (m : X ⟶ Y) : Glyph a X Y where
  send _ := lamp m _
  moves _ f x := (lamp_relay m f x).symm

lemma adds_ofHom (m : X ⟶ Y) : (ofHom a m).Adds :=
  fun _ _ => map_add (lamp m _)

lemma adds_id : (id a X).Adds := fun _ _ _ _ => rfl

lemma Adds.comp {Z : AGp S} {h : Glyph a Y Z} {g : Glyph a X Y}
    (hh : h.Adds) (hg : g.Adds) : (h.comp g).Adds := by
  intros b f x y
  simp [hg f, hh f]

lemma inverse (g : Glyph a X Y)
    (h : ∀ ⦃b : Jar S⦄ (f : a ⟶ b), Function.Bijective (g.send f)) :
    ∃ k : Glyph a Y X, ∀ ⦃b : Jar S⦄ (f : a ⟶ b),
      (∀ x, k.send f (g.send f x) = x) ∧ (∀ y, g.send f (k.send f y) = y) := by
  choose k e using (show ∀ (b : Jar S) (f : a ⟶ b), Function.Surjective (g.send f) from
    fun _ f => (h f).2)
  have e' {b c : Jar S} (f : a ⟶ b) (l : b ⟶ c) (y) :
      relay X l (k b f y) = k c (f ≫ l) (relay Y l y) :=
    (h (f ≫ l)).1 (by rw [← g.moves,e,e])
  exact ⟨⟨_,e'⟩,fun b f => ⟨fun _ => (h f).1 (e b f _),e b f⟩⟩

lemma inverse_adds {g : Glyph a X Y} (hg : g.Adds)
    (h : ∀ ⦃b : Jar S⦄ (f : a ⟶ b), Function.Bijective (g.send f)) :
    ∃ k : Glyph a Y X, k.Adds ∧ k.comp g = id a X ∧ g.comp k = id a Y :=
  let ⟨k,e⟩ := g.inverse h
  ⟨k,fun _ f _ _ => (h f).1 (by rw [hg,(e f).2,(e f).2,(e f).2]),
    ext (fun _ f => (e f).1),ext (fun _ f => (e f).2)⟩

end Glyph

end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
