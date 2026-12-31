module

public import OAI.NumberTheory.Langlands.LatticeModifications.Quays.Fair

/-!
Ink witness (actual marked reduction): from classical evaluations; and
how to verify by specializing out of a product.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Wall.Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {V E : R.Alg}

variable (ct : Y.Activation r C) (x : C.Tune Q) (z : Osc.Hom Q F.osc)

lemma exhibit_close (i e j l) (b : Laurent R.p Q.ball)
    (h : matrix (x.close i) e j l - Frame.of b ∈ Frame.ideal R.p _ 1) :
    matrix ((x.map z).toFramed.pilot.badge.g i) e j l =
      Laurent.map (F.red.hom.toRingHom.comp z.ball) b := by
  rw [Scene.Framed.pilot_g]
  change F.residueFrame (matrix ((x.map z).close i) e j l) = _
  rw [Scene.Tune.close_map]
  change F.residueFrame (z.frame (matrix (x.close i) e j l)) = _
  have : F.residueFrame (z.frame (matrix (x.close i) e j l - Frame.of b)) = 0 := by
    have q := Frame.map_ideal z.depthBound h
    rw [one_mul] at q
    rw [FieldOver.residueFrame,RingHom.comp_apply,Frame.red_eq_zero one_pos
      (show z.frame _ ∈ _ from q),map_zero]
  rw [map_sub,map_sub,sub_eq_zero] at this
  rw [this,Osc.Hom.frame,Frame.map_of,F.residueFrame_of,
    ← RingHom.comp_apply,← Laurent.map_comp]
  rfl

lemma exhibit (d : D.Stone) (v : F.Vec σ) :
    ∃ b, Ink ct x z.ball (𝟙 _) F.red
      (ct.root d (x.map z).toFramed v) b (ct.pt d (x.map z).toFramed v) := by
  refine ⟨(x.map z).toFramed.pilot.data,?_,(ct.arrived ..).layer.data,
    ct.param _ _ _,ct.red _ _ _,?_,fun _ _ _ _ => Frame.approx ..,?_⟩
  · rw [Scene.Framed.pilot_full]
    exact Scene.Tune.data_map ..
  · rw [ct.badge]
    exact Pilot.red _
  · rw [ct.badge]
    exact exhibit_close x z

end OAI.NumberTheory.Langlands.LatticeModifications.Quays

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {I : Type}

structure Fans {A B : Type} (f : I → A → B) : Prop where
  detect : ∀ {a b}, (∀ i, f i a = f i b) → a = b
  fill : ∀ g : I → B, ∃ a, ∀ i, f i a = g i

lemma Fans.pi {κ : Type} {A B : κ → Type} {f : ∀ j, I → A j → B j}
    (h : ∀ j, Fans (f j)) :
    Fans fun i (a : ∀ j, A j) j => f j i (a j) where
  detect k := funext fun j => (h j).detect fun i => congrFun (k i) j
  fill g := by
    choose a ha using fun j => (h j).fill fun i => g i j
    exact ⟨a, fun i => funext fun j => ha j i⟩

lemma Fans.prod {A B C D : Type} {f : I → A → B} {g : I → C → D}
    (h : Fans f) (k : Fans g) :
    Fans fun i (x : A × C) => (f i x.1,g i x.2) where
  detect q := Prod.ext (h.detect fun i => congrArg Prod.fst (q i))
    (k.detect fun i => congrArg Prod.snd (q i))
  fill s := by
    obtain ⟨a,ha⟩ := h.fill fun i => (s i).1
    obtain ⟨b,hb⟩ := k.fill fun i => (s i).2
    exact ⟨(a,b),fun i => Prod.ext (ha i) (hb i)⟩

lemma Fans.units {A B : Type} [Monoid A] [Monoid B] (f : I → A →* B)
    (h : Fans fun i => (f i : A → B)) :
    Fans fun i (x : Aˣ) => Units.map (f i) x where
  detect k := Units.ext (h.detect fun i => congrArg Units.val (k i))
  fill g := by
    obtain ⟨a,ha⟩ := h.fill fun i => (g i).val
    obtain ⟨b,hb⟩ := h.fill fun i => (g i).inv
    exact ⟨⟨a,b,h.detect fun i => by rw [map_mul,map_one,ha,hb,Units.val_inv],
      h.detect fun i => by rw [map_mul,map_one,ha,hb,Units.inv_val]⟩,
      fun i => Units.ext (ha i)⟩

variable {A B : Type} [CommRing A] [CommRing B] {n : ℕ} {E : Type}
  {R : Roster} {S : Shape R}

namespace Fans

variable (f : I → A →+* B) (h : Fans fun i => (f i : A → B))
include h

lemma mat : Fans fun i => ((f i).mapMatrix (m := Fin n)).toMonoidHom.toFun := by
  change Fans (fun i (x : Fin n → Fin n → A) j k => f i (x j k))
  exact pi fun _ => pi fun _ => h

lemma gauge : Fans fun i (x : Gauge n E A) => Gauge.map (f i) x := by
  exact pi fun _ => units (fun i => ((f i).mapMatrix (m := Fin n)).toMonoidHom) (mat f h)

lemma matrices : Fans fun i (x : S.Matrices A) => Matrices.map (f i) x := by
  exact pi fun _ => prod (pi fun _ => gauge f h) (gauge f h)

lemma changes : Fans fun i (x : S.Changes A) => Changes.map (f i) x := by
  exact pi fun _ => prod (pi fun _ => prod (gauge f h) (gauge f h)) (gauge f h)

lemma across {s : Step n E} {t : A} {u v}
    (k : ∀ i, s.Across (f i t) (MatFamily.map (f i) u) (MatFamily.map (f i) v)) :
    s.Across t u v := by
  have m : Fans fun i (x : MatFamily n E A) => MatFamily.map (f i) x :=
    pi fun _ => mat f h
  constructor
  · refine m.detect fun i => ?_
    rw [map_mul,map_mul,s.map_shrink]; exact (k i).1
  · refine m.detect fun i => ?_
    rw [map_mul,map_mul,s.rev.map_shrink]; exact (k i).2

lemma witt (p : ℕ) [Fact p.Prime] :
    Fans (fun i (x : WittVector p A) => WittVector.map (f i) x) where
  detect k := by
    ext j; exact h.detect fun i => by simpa using congrArg (·.coeff j) (k i)
  fill g := by
    choose a ha using fun j => h.fill (fun i => (g i).coeff j)
    exact ⟨WittVector.mk p a,fun i => by ext j; simp [ha]⟩

end Fans

namespace Fans

variable {U V : R.Alg} [PerfectRing U R.p] [PerfectRing V R.p]
  (f : I → (U ⟶ V)) (h : Fans fun i (a : U) => f i a)
include h

lemma corefans : Fans fun i (x : R.Coord U) => core.map R.p (f i) x where
  detect k := by
    apply (ConcreteCategory.bijective_of_isIso (core.proj R.p U)).injective
    refine h.detect fun i => ?_
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply (core.proj ..),
      ← core.map_proj,ConcreteCategory.comp_apply,ConcreteCategory.comp_apply,k i]
  fill g := by
    obtain ⟨a,ha⟩ := h.fill fun i => core.proj R.p V (g i)
    obtain ⟨x,rfl⟩ := (ConcreteCategory.bijective_of_isIso (core.proj R.p U)).surjective a
    refine ⟨x,fun i => (ConcreteCategory.bijective_of_isIso (core.proj R.p V)).injective ?_⟩
    rw [← ConcreteCategory.comp_apply,core.map_proj]
    exact ha i

lemma jet (l) : Fans fun i (x : R.Jet l U) => R.jetMap l (f i) x where
  detect k := by
    apply JetRing.ext
    intro j hj
    refine (corefans f h).detect fun i => ?_
    simpa only [Ground.jetMap,JetRing.coeff_map] using! congrArg (·.coeff j hj) (k i)
  fill g := by
    choose a ha using fun j hj => (corefans f h).fill fun i => (g i).coeff j hj
    refine ⟨JetRing.mk R.p a,fun i => JetRing.ext fun j hj => ?_⟩
    simpa only [Ground.jetMap,JetRing.coeff_map,JetRing.coeff_mk] using! ha j hj i

lemma actor (l) : Fans fun i (x : S.Actor l U) => Actor.map (f i) x :=
  changes (fun i => R.jetMap l (f i)) (jet f h l)

lemma atlas (l) : Fans fun i x => (S.atlas l).map (f i) x :=
  matrices (fun i => R.jetMap l (f i)) (jet f h l)

lemma fits {l} {a : S.Actor l U} {q : S.inputs U}
    (k : ∀ i, (Actor.map (f i) a).Fits (S.inputs.map (f i) q)) :
    a.Fits q := by
  intro n j
  apply across (fun i => R.jetMap l (f i)) (jet f h l)
  intro i
  rw [tags,R.map_tag]
  exact k i n j

lemma laurent {a b : Laurent R.p U}
    (k : ∀ i, Laurent.map (f i).hom.toRingHom a = Laurent.map (f i).hom.toRingHom b) :
    a = b :=
  Laurent.ext_digit fun j => h.detect fun i => by
    simpa only [Laurent.digit_map] using! congrArg (·.digit j) (k i)

end Fans
end OAI.NumberTheory.Langlands.LatticeModifications.Quays

namespace OAI.NumberTheory.Langlands.LatticeModifications.Quays
open _root_.CategoryTheory AG Wall Shape _root_.OAI.NumberTheory.Langlands.Witt Gauge

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}
  {Y : Wall.Deck O σ} {D : Setting R} {r : Reading D O}
  {F : FieldOver R.toGround} {C : Scene S F} {Q : Osc F}
  {V E : R.Alg}

variable {ct : Y.Activation r C} {x : C.Tune Q}
  {φ : Q.ball →+* V} {k : F.ring ⟶ V} {ρ : V ⟶ E}
  {p : RootPt Y.special E} {d : S.atlas ⊤ V} {y : Y.space V}
  {V' E' : R.Alg}

set_option backward.isDefEq.respectTransparency.types false in
lemma ink_test (f : V ⟶ V') (g : E ⟶ E')
    {ρ' : V' ⟶ E'} (hr : ρ ≫ g = f ≫ ρ') :
    Ink ct x (f.hom.toRingHom.comp φ) (k ≫ f) ρ'
      (p.map g) ((S.atlas ⊤).map f d) (Y.space.map f y) ↔
    Matrices.map (WittVector.map f.hom.toRingHom) (S.full d) =
      Matrices.map (WittVector.map f.hom.toRingHom) (Matrices.map (WittVector.map φ) x.data) ∧
    (S.atlas _).map f (O.base.app (Y.map.app y)) =
      (S.atlas _).map f ((S.forget le_top).app d) ∧
    f (core.proj R.p _ (Y.t.app y)) = f (k ct.t) ∧
    Y.space.map g (Y.space.map ρ y) = Y.space.map g (Y.spIncl.app p.pt) ∧
    (S.atlas ⊤).map g ((S.atlas ⊤).map ρ d) =
      (S.atlas ⊤).map g p.badge.data ∧
    ∀ (i e j l) (b : Laurent R.p Q.ball),
      matrix (x.close i) e j l - Frame.of b ∈ Frame.ideal R.p _ 1 →
        Laurent.map g.hom.toRingHom
          (matrix (p.badge.g i) e j l) =
        Laurent.map g.hom.toRingHom
          (Laurent.map (ρ.hom.toRingHom.comp φ) b) := by
  have ht : f (core.proj R.p _ (Y.t.app y)) =
      core.proj R.p _ (Y.t.app (Y.space.map f y)) := by
    rw [← ConcreteCategory.comp_apply,← core.map_proj,ConcreteCategory.comp_apply,
      Y.t.naturality]; rfl
  have r (b : Laurent R.p Q.ball) :
      Laurent.map g.hom.toRingHom (Laurent.map (ρ.hom.toRingHom.comp φ) b) =
      Laurent.map (ρ'.hom.toRingHom.comp (f.hom.toRingHom.comp φ)) b := by
    rw [← RingHom.comp_apply,← Laurent.map_comp]
    change Laurent.map ((ρ ≫ g).hom.toRingHom.comp φ) _ = _
    rw [hr]; rfl
  conv_rhs =>
    rw [← S.full_map, ← Matrices.map_comp,
      ← O.base.naturality, ← Y.map.naturality, ← (S.forget le_top).naturality, ht,
      ← Y.space.map_comp, hr, Y.space.map_comp, ← Y.spIncl.naturality,
      ← (S.atlas ⊤).map_comp, hr, (S.atlas ⊤).map_comp]
    simp only [r]
  exact ⟨fun h => ⟨h.full,h.layer,h.time,h.red_point,h.red_atlas,h.red_close⟩,
    fun ⟨a,b,c,d,e,f⟩ => ⟨a,b,c,d,e,fun _ _ _ _ => Frame.approx ..,f⟩⟩

lemma Ink.map (h : Ink ct x φ k ρ p d y) (f : V ⟶ V') (g : E ⟶ E')
    {ρ' : V' ⟶ E'} (hr : ρ ≫ g = f ≫ ρ') :
    Ink ct x (f.hom.toRingHom.comp φ) (k ≫ f) ρ'
      (p.map g) ((S.atlas ⊤).map f d) (Y.space.map f y) := by
  rw [ink_test _ _ hr,h.layer,h.time,h.full,h.red_point,h.red_atlas]
  exact ⟨rfl,rfl,rfl,rfl,rfl,fun i e j l b hb => congrArg _ (h.red_close i e j l b hb)⟩

lemma Drawn.map (h : Drawn ct x φ k ρ p) (f : V ⟶ V') (g : E ⟶ E')
    {ρ' : V' ⟶ E'} (hr : ρ ≫ g = f ≫ ρ') :
    Drawn ct x (f.hom.toRingHom.comp φ) (k ≫ f) ρ' (p.map g) := by
  obtain ⟨a,ha,d,y,h⟩ := h
  have b := h.map f g hr
  rw [RootPt.map_act] at b
  exact ⟨_,_,_,_,b⟩

lemma blend [PerfectRing V R.p] [PerfectRing E R.p] [PerfectRing V' R.p] [PerfectRing E' R.p]
    {I : Type} (f : I → (V ⟶ V')) (g : I → (E ⟶ E')) {ρ' : V' ⟶ E'}
    (hr : ∀ i, ρ ≫ g i = f i ≫ ρ')
    (hf : Fans fun i (a : V) => f i a) (hg : Fans fun i (a : E) => g i a)
    (h : ∀ i, ∃ a ha d, Ink ct x ((f i).hom.toRingHom.comp φ) (k ≫ f i) ρ'
      ((p.map (g i)).act a ha) d (Y.space.map (f i) y))
    {V'' E'' : R.Alg} (f' : V ⟶ V'') (g' : E ⟶ E'') {ρ'' : V'' ⟶ E''}
    (hr' : ρ ≫ g' = f' ≫ ρ'')
    (hy : ∀ u v, (∀ i, Y.space.map (g i) u = Y.space.map (g i) v) →
      Y.space.map g' u = Y.space.map g' v) :
    Drawn ct x (f'.hom.toRingHom.comp φ) (k ≫ f') ρ'' (p.map g') := by
  choose aa aaFit dd hh using h
  obtain ⟨a,ha⟩ := (Fans.actor g hg _).fill aa
  obtain ⟨d,hd⟩ := (Fans.atlas f hf _).fill dd
  have fit : a.Fits 0 := Fans.fits g hg fun i => by
    rw [ha,map_input_zero]
    exact aaFit i
  let checks := fun i => (ink_test (f i) (g i) (hr i) (x := x) (φ := φ)
    (p := p.act a fit) (d := d) (y := y)).mp (by
      rw [hd,RootPt.map_act]
      have e (b) (hb : (b : S.Actor ⊤ _).Fits 0) (eb : b = aa i) :
          (p.map (g i)).act b hb = (p.map (g i)).act _ (aaFit i) := by subst eb; rfl
      rw [e _ _ (ha i)]
      exact hh i)
  refine ⟨Actor.map g' a,fit.map_zero _,(S.atlas ⊤).map f' d,Y.space.map f' y,?_⟩
  rw [← RootPt.map_act _ _ fit]
  refine (ink_test _ _ hr').mpr ⟨?_,?_,?_,hy _ _ (fun i => (checks i).2.2.2.1),?_,?_⟩
  · apply congrArg
    let l := fun i => (f i).hom.toRingHom
    exact (Fans.matrices (fun i => WittVector.map (l i)) (Fans.witt l hf _)).detect
      fun i => (checks i).1
  · apply congrArg
    exact (Fans.atlas f hf _).detect fun i => (checks i).2.1
  · apply congrArg
    exact hf.detect fun i => (checks i).2.2.1
  · apply congrArg
    exact (Fans.atlas g hg _).detect fun i => (checks i).2.2.2.2.1
  · intro _ _ _ _ _ hb
    apply congrArg
    exact Fans.laurent g hg fun i => (checks i).2.2.2.2.2 _ _ _ _ _ hb

end OAI.NumberTheory.Langlands.LatticeModifications.Quays
