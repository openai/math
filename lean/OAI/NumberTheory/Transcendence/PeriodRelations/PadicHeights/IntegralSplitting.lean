module

public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Biextension
public import OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights.Nilpotents

/-!
# Integral formal splitting on nilpotent points

Identify Cloth with formal splittings tested on *nilpotent*
points, over all (small) local rings over the base.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights

open AGp CategoryTheory AlgebraicGeometry

open Jar IsLocalRing

variable {O R T : Type} [CommRing O] [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
  {a b : Jar (Sp O)} {X Y Z : AGp (Sp O)} {B : Biext X Y}
  {s : (Sp O).pt R} {t : (Sp O).pt T}

structure DewCloth (B : Biext X Y) where
  val {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp O).pt R}
    (x : X.pt s) (y : Y.pt s) : Dew x → Dew y → Ink R
  move {R T : Type} [CommRing R] [CommRing T] [IsLocalRing R] [IsLocalRing T]
    {s : (Sp O).pt R} {t : (Sp O).pt T} (φ : R →+* T) (e : s.map φ = t) (x y) (hx : Dew x) (hy : Dew y) :
    val _ _ (hx.map φ e) (hy.map φ e) = gap B.L φ x y + Ink.map φ (val x y hx hy)
  left {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp O).pt R} (x x' : X.pt s) (y)
    (hx : Dew x) (hx' : Dew x') (hy : Dew y) :
    val _ y (hx.add hx') hy = B.l x x' y + val x y hx hy + val x' y hx' hy
  right {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp O).pt R} (x : X.pt s) (y y')
    (hx : Dew x) (hy : Dew y) (hy' : Dew y') :
    val x _ hx (hy.add hy') = B.r x y y' + val x y hx hy + val x y' hx hy'

lemma gap_seq {U : Type} [CommRing U] [IsLocalRing U] (L : Paper X Y)
    (φ : R →+* T) (e : s.map φ = t) (g : T →+* U) (x y) :
    gap L (g.comp φ) x y = gap L g (X.map φ e x) (Y.map φ e y) + Ink.map g (gap L φ x y) := by
  unfold gap
  rw [tr_comp,← val_map _ e,map_pairPt]

private def pairBulb (x : Bulb X a) (y : Bulb Y a) : Bulb (X.prod Y) a :=
  ⟨pairPt x.val y.val, show (X.prod Y).map a.tip.val a.tip.along _ = 0 by
    rw [map_pairPt]
    exact (congrArg₂ pairPt x.property y.property).trans pairPt_zero⟩

local instance [Smooth X.alg.π] [Smooth Y.alg.π] : Smooth (X.prod Y).alg.π := by
  change Smooth (Limits.pullback.fst X.alg.π Y.alg.π ≫ X.alg.π)
  infer_instance

omit [IsLocalRing R] in
private lemma fst_lamp {z : Bulb (X.prod Y) a} {φ : a.R →+* R} {e : a.s.map φ = s} {x y}
    (h : (X.prod Y).map φ e z.val = pairPt x y) :
    X.map φ e (lamp (fst X Y) a z).val = x :=
  (fst X Y).naturality φ e z.val |>.symm.trans (by rw [h,fst_pairPt])

omit [IsLocalRing R] in
private lemma snd_lamp {z : Bulb (X.prod Y) a} {φ : a.R →+* R} {e : a.s.map φ = s} {x y}
    (h : (X.prod Y).map φ e z.val = pairPt x y) :
    Y.map φ e (lamp (snd X Y) a z).val = y :=
  (snd X Y).naturality φ e z.val |>.symm.trans (by rw [h,snd_pairPt])

lemma dew_finite_jar [Finite a] (x : Bulb X a) : Dew x.val := by
  intro K _ φ
  have h : maximalIdeal a ≤ RingHom.ker φ :=
    ((IsArtinianRing.isPrime_iff_isMaximal _).mp (RingHom.ker_isPrime φ)).eq_of_le
      (maximalIdeal.isMaximal a).ne_top (le_maximalIdeal (RingHom.ker_ne_top φ)) |>.ge
  let b := a.residueStage
  let g : b.R →+* K := Ideal.Quotient.lift _ φ h
  have e : b.s.map g = a.s.map φ := Scheme.pt.map_map ..
  exact (map_map a.tip.val a.tip.along g e x.val).symm.trans
    ((congrArg (X.map g e) x.property).trans (map_zero _))

lemma Cloth.ext {M M' : Cloth B a}
    (h : ∀ (b : Jar (Sp O)) (f : a ⟶ b) x y, M.val f x y = M'.val f x y) :
    M = M' := by
  cases M; cases M'
  congr
  funext b f x y
  exact h ..

namespace DewCloth
variable (N : DewCloth B)

/-- Value over a finite ring. -/
def finiteValue [Finite a] (x : Bulb X a) (y : Bulb Y a) :=
  N.val _ _ (dew_finite_jar x) (dew_finite_jar y)

lemma moves (f : a ⟶ b) [Finite b] (x : Bulb X a) (y : Bulb Y a)
    (hx : Dew x.val) (hy : Dew y.val) :
    N.finiteValue (relay X f x) (relay Y f y) = Ink.map f.val (N.val x.val y.val hx hy) :=
  (N.move f.val f.along x.val y.val hx hy).trans (by rw [gap_local,zero_add])

/-- Characterizes evaluation by reduction to finite rings. -/
def Realizes (x : Bulb X a) (y : Bulb Y a) (z : Ink a) : Prop :=
  ∀ (b : Jar (Sp O)) [Finite b] (f : a ⟶ b),
    Ink.map f.val z = N.finiteValue (relay X f x) (relay Y f y)

lemma existsUnique (x : Bulb X a) (y : Bulb Y a) : ∃! z, N.Realizes x y z := by
  obtain ⟨z,h⟩ := glue_scalar
    (fun _ _ f => (N.finiteValue (relay X f x) (relay Y f y)).val) (by
      intro b c _ _ f g
      rw [relay_comp,relay_comp,N.moves g _ _ (dew_finite_jar _) (dew_finite_jar _)]
      rfl)
  obtain ⟨b,_,f,_⟩ := exists_approx (a := a) _ Filter.univ_mem
  have u : IsUnit z := isUnit_of_map_unit f.val _ (by rw [h]; exact (Ink.un _).isUnit)
  exact ⟨Ink.fromU u.unit,fun _ _ _ => Ink.val_injective (h ..),
    fun v hv => Ink.val_injective (finite_ext fun c _ g =>
      (congrArg Ink.val (hv c g)).trans (h c g).symm)⟩

def eval (x : Bulb X a) (y : Bulb Y a) := (N.existsUnique x y).exists.choose

lemma realizes_eval (x : Bulb X a) (y : Bulb Y a) : N.Realizes x y (N.eval x y) :=
  (N.existsUnique x y).exists.choose_spec

lemma eval_eq {x : Bulb X a} {y : Bulb Y a} {z : Ink a} (h : N.Realizes x y z) :
    N.eval x y = z :=
  (N.existsUnique x y).unique (N.realizes_eval x y) h

lemma eval_nil (x : Bulb X a) (y : Bulb Y a) (hx : Dew x.val) (hy : Dew y.val) :
    N.eval x y = N.val x.val y.val hx hy :=
  N.eval_eq (fun _ _ _ => (N.moves _ x y hx hy).symm)

def cloth (a : Jar (Sp O)) : Cloth B a where
  val _ := N.eval
  moves _ g x y := N.eval_eq fun _ _ f => (N.realizes_eval x y _ (g ≫ f)).trans
    (by rw [relay_comp,relay_comp])
  left _ x x' y := N.eval_eq (by
    intro b _ f
    simp only [map_add,N.realizes_eval _ _ b f,← B.local_l f.val f.along]
    exact (N.left _ _ _ (dew_finite_jar (relay X f x)) (dew_finite_jar (relay X f x'))
      (dew_finite_jar (relay Y f y))).symm)
  right _ x y y' := N.eval_eq (by
    intro b _ f
    simp only [map_add,N.realizes_eval _ _ b f,← B.local_r f.val f.along]
    exact (N.right _ _ _ (dew_finite_jar (relay X f x)) (dew_finite_jar (relay Y f y))
      (dew_finite_jar (relay Y f y'))).symm)

end DewCloth

variable [IsLocalRing O] [IsNoetherianRing O] [TopologicalSpace O]
  [IsTopologicalRing O] [CompactSpace O] [T2Space O]

section
variable [Smooth X.alg.π] [Smooth Y.alg.π]

lemma dew_lift₂ (x : X.pt s) (y : Y.pt s) (hx : Dew x) (hy : Dew y) :
    ∃ (a : Jar (Sp O)) (u : Bulb X a) (v : Bulb Y a) (φ : a.R →+* R) (e : a.s.map φ = s),
      Dew u.val ∧ Dew v.val ∧ X.map φ e u.val = x ∧ Y.map φ e v.val = y :=
  let ⟨a,z,φ,e,h,k⟩ := dew_lifts O (hx.pair hy)
  ⟨a,lamp (fst X Y) a z,lamp (snd X Y) a z,φ,e,h.app (fst X Y), h.app (snd X Y), fst_lamp k, snd_lamp k⟩

private lemma dew_lift₃ [Smooth Z.alg.π] (x : X.pt s) (y : Y.pt s) (z : Z.pt s)
    (hx : Dew x) (hy : Dew y) (hz : Dew z) :
    ∃ (a : Jar (Sp O)) (u : Bulb X a) (v : Bulb Y a) (w : Bulb Z a) (φ : a.R →+* R) (e : a.s.map φ = s),
      X.map φ e u.val = x ∧ Y.map φ e v.val = y ∧ Z.map φ e w.val = z :=
  let ⟨a,t,w,φ,e,_,_,h,k⟩ := dew_lift₂ _ _ (hx.pair hy) hz
  ⟨a,lamp (fst X Y) a t,lamp (snd X Y) a t,w,φ,e,fst_lamp h, snd_lamp h, k⟩

namespace DewCloth

lemma injective : Function.Injective (fun N : DewCloth B => N.cloth (stock O)) := by
  intro N M h
  have ht {R : Type} [CommRing R] [IsLocalRing R] {s : (Sp O).pt R}
      (x : X.pt s) (y : Y.pt s) (hx hy) : N.val x y hx hy = M.val x y hx hy := by
    obtain ⟨a,u,v,φ,e,hu,hv,rfl,rfl⟩ := dew_lift₂ x y hx hy
    have k : N.eval u v = M.eval u v := congrArg (fun p => p.val a.take u v) h
    rw [N.move φ e _ _ hu hv,M.move φ e _ _ hu hv, ← eval_nil, ← eval_nil, k]
  cases N; cases M
  congr
  funext R _ _ s x y hx hy
  exact ht ..

end DewCloth
end

namespace Cloth
variable (M : Cloth B (stock O))

private def dab (φ : a.R →+* R) (u : Bulb X a) (v : Bulb Y a) : Ink R :=
  gap B.L φ u.val v.val + Ink.map φ (M.val a.take u v)

private lemma dab_relay (f : b ⟶ a) (φ : a.R →+* R) (u v) :
    M.dab φ (relay X f u) (relay Y f v) = M.dab (φ.comp f.val) u v := by
  unfold dab
  rw [← take_comp f,M.moves,gap_seq _ _ f.along,gap_local _ f.val,map_zero,add_zero]
  rfl

variable [Smooth X.alg.π] [Smooth Y.alg.π]

private lemma patch (x : X.pt s) (y : Y.pt s) (hx : Dew x) (hy : Dew y) :
    ∃ z, ∀ (a : Jar (Sp O)) (u : Bulb X a) (v : Bulb Y a) (φ : a.R →+* R) (e : a.s.map φ = s),
      X.map φ e u.val = x → Y.map φ e v.val = y → z = M.dab φ u v := by
  obtain ⟨b,p,q,ψ,e',_,_,hp,hq⟩ := dew_lift₂ x y hx hy
  refine ⟨M.dab ψ p q, fun a u v φ e hu hv => ?_⟩
  obtain ⟨c,z,f,g,hf,hg,h⟩ := dew_directed _ (hx.pair hy)
    (y := pairBulb p q) (y' := pairBulb u v) (e := e') (e' := e)
    ((map_pairPt ..).trans (congrArg₂ pairPt hp hq))
    ((map_pairPt ..).trans (congrArg₂ pairPt hu hv))
  have t : (X.prod Y).map f.val f.along z.val = pairPt p.val q.val := congrArg Subtype.val hf
  have t' : (X.prod Y).map g.val g.along z.val = pairPt u.val v.val := congrArg Subtype.val hg
  let x₀ := lamp (fst X Y) c z
  let y₀ := lamp (snd X Y) c z
  rw [← show relay X f x₀ = p from Subtype.ext (fst_lamp t),
    ← show relay Y f y₀ = q from Subtype.ext (snd_lamp t),
    ← show relay X g x₀ = u from Subtype.ext (fst_lamp t'),
    ← show relay Y g y₀ = v from Subtype.ext (snd_lamp t'),
    dab_relay,dab_relay,h]

private def grain : DewCloth B where
  val x y hx hy := (M.patch x y hx hy).choose
  move r e x y hx hy := by
    obtain ⟨a,u,v,φ,d,_,_,rfl,rfl⟩ := dew_lift₂ x y hx hy
    rw [(M.patch _ _ (hx.map r e) (hy.map r e)).choose_spec a u v _ _
          (AGp.map_map φ d r e _).symm (AGp.map_map φ d r e _).symm,
        (M.patch _ _ hx hy).choose_spec a u v φ d rfl rfl]
    unfold dab
    rw [gap_seq _ _ d,map_add,Ink.map_map,add_assoc]
  left x x' y hx hx' hy := by
    obtain ⟨a,u,u',v,φ,d,rfl,rfl,rfl⟩ := dew_lift₃ x x' y hx hx' hy
    rw [(M.patch _ _ (hx.add hx') hy).choose_spec a (u+u') v φ d (map_add ..) rfl,
      (M.patch _ _ hx hy).choose_spec a u v φ d rfl rfl,
      (M.patch _ _ hx' hy).choose_spec a u' v φ d rfl rfl]
    unfold dab
    rw [M.left,map_add,map_add,B.move_l,AddSubgroup.coe_add]
    abel
  right x y y' hx hy hy' := by
    obtain ⟨a,u,v,v',φ,d,rfl,rfl,rfl⟩ := dew_lift₃ x y y' hx hy hy'
    rw [(M.patch _ _ hx (hy.add hy')).choose_spec a u (v+v') φ d rfl (map_add ..),
      (M.patch _ _ hx hy).choose_spec a u v φ d rfl rfl,
      (M.patch _ _ hx hy').choose_spec a u v' φ d rfl rfl]
    unfold dab
    rw [M.right,map_add,map_add,B.move_r,AddSubgroup.coe_add]
    abel

private lemma grain_finite [Finite a] (u : Bulb X a) (v : Bulb Y a) :
    M.grain.finiteValue u v = M.val a.take u v :=
  ((M.patch _ _ (dew_finite_jar u) (dew_finite_jar v)).choose_spec a u v _ a.s.map_id
    (AGp.map_id ..) (AGp.map_id ..)).trans (by simp [dab])

private lemma grain_eval (f : stock O ⟶ a) (u : Bulb X a) (v : Bulb Y a) :
    M.grain.eval u v = M.val f u v :=
  M.grain.eval_eq fun _ _ g => by rw [grain_finite,← from_stock_eq (f ≫ g),M.moves]

end Cloth

namespace DewCloth

variable [Smooth X.alg.π] [Smooth Y.alg.π]

theorem bijective (B : Biext X Y) :
    Function.Bijective (fun N : DewCloth B => N.cloth (stock O)) :=
  ⟨injective,fun M => ⟨M.grain,Cloth.ext fun _ => M.grain_eval⟩⟩

theorem nonempty (B : Biext X Y) (h : Elastic Y (stock O)) : Nonempty (DewCloth B) :=
  have := Cloth.nonempty B h
  (bijective B).surjective.nonempty

theorem unique (h : Elastic Y (stock O)) (N N' : DewCloth B) : N = N' :=
  (bijective B).injective (Cloth.ext fun _ => Cloth.unique h _ _)

end DewCloth
end OAI.NumberTheory.Transcendence.PeriodRelations.PadicHeights
