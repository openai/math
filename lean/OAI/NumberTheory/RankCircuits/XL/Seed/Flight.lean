module

public import OAI.NumberTheory.RankCircuits.XL.Seed.Glassy
public import OAI.NumberTheory.RankCircuits.XL.Seed.Stamp

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.Seed
open NumberField
open scoped Classical

open North
variable {K L M : Type}
  [Field K] [NumberField K] [Field L] [NumberField L] [Field M] [NumberField M]

def V.below (w : V L) (i : K →+* L) : V K :=
  post w.p ((send (v := w) rfl).choose.comp i)

variable {p : Nat.Primes}

@[simp] lemma below_p (w : V L) (i : K →+* L) :
    (w.below i).p = w.p := post_p ..

lemma below_eq {w : V L} {a : Emb L} (h : post p a = w)
    (i : K →+* L) : w.below i = post p (a.comp i) := by
  obtain rfl : p = w.p := by rw [← h,post_p]
  obtain ⟨g,rfl⟩ := ((post_spec w.p).fiber ..).mp
    ((send (v := w) rfl).choose_spec.trans h.symm)
  rw [Emb.smul_comp, post_loc]; rfl

lemma below_post (p : Nat.Primes) (a : Emb L) (i : K →+* L) :
    (post p a).below i = post p (a.comp i) := below_eq rfl _

lemma below_surj (i : K →+* L) (v : V K) : ∃ w : V L, w.below i = v := by
  obtain ⟨a,e⟩ := send (v := v) rfl
  obtain ⟨b,rfl⟩ := a.extend i
  exact ⟨_,(below_post v.p b i).trans e⟩

lemma every_post {R : V K → Prop} (h : ∀ p a, R (post p a)) (v) : R v := by
  obtain ⟨a,e⟩ := send (v := v) rfl
  exact e ▸ h _ a

lemma below_comp (i : K →+* L) (j : L →+* M) :
    ∀ w : V M, w.below (j.comp i) = (w.below j).below i :=
  every_post fun _ _ ↦ by rw [below_post,below_post,below_post]; rfl

lemma below_id : ∀ v : V K, v.below (RingHom.id K) = v :=
  every_post fun _ _ ↦ by rw [below_post]; rfl

lemma Glassy.div_below (h : Glassy L p) (i : K →+* L) (x)
    (w : V L) (hw : w.p = p) : divisor (i x) w = divisor x (w.below i) := by
  by_cases hx : x = 0
  · simp [hx]
  obtain ⟨a,rfl⟩ := send hw
  have hx' := (map_ne_zero i).mpr hx
  have e := ((post_spec p).norm_pow a _ hx')
  rw [h.e _ hw] at e
  have e' := ((post_spec p).norm_pow (a.comp i) _ hx)
  rw [(h.below i).e _ (post_p ..)] at e'
  rw [below_post]
  exact neg_injective ((zpow_right_strictMono₀
    (Nat.one_lt_cast.mpr p.prop.one_lt)).injective (e.symm.trans e'))

def hoist (i : K →+* L) : D K →+ D L where
  toFun J := Finsupp.ofSupportFinite (fun w ↦ J (w.below i))
    ((over L (J.support.image V.p)).finite_toSet.subset fun w hw ↦
      mem_over.mpr (Finset.mem_image.mpr ⟨_,Finsupp.mem_support_iff.mpr hw,below_p w i⟩))
  map_zero' := Finsupp.ext fun _ ↦ rfl
  map_add' _ _ := Finsupp.ext fun _ ↦ rfl

lemma hoist_apply (i : K →+* L) (J) (w) : hoist i J w = J (w.below i) := rfl

lemma hoist_inj (i : K →+* L) : Function.Injective (hoist i) :=
  fun _ _ h ↦ Finsupp.ext fun v ↦ by
    obtain ⟨w,rfl⟩ := below_surj i v
    exact DFunLike.congr_fun h w

lemma hoist_id (J : D K) : hoist (RingHom.id K) J = J :=
  Finsupp.ext fun _ ↦ by rw [hoist_apply,below_id]

lemma hoist_comp (i : K →+* L) (j : L →+* M) (J) :
    hoist (j.comp i) J = hoist j (hoist i J) :=
  Finsupp.ext fun _ ↦ by rw [hoist_apply,below_comp]; rfl

abbrev Track (K : Type) [Field K] [NumberField K] (S : Finset Nat.Primes) : Type :=
  awayGroup (over K S)

variable {S : Finset Nat.Primes}

lemma hoist_away (i : K →+* L) (J) :
    Away (over L S) (hoist i J) ↔ Away (over K S) J := by
  constructor
  · intro h v hv
    obtain ⟨w,rfl⟩ := below_surj i v
    exact h w (by simpa using hv)
  · exact fun h w hw ↦ h _ (by simpa using hw)

abbrev lay (S : Finset Nat.Primes) : D K →+ Track K S :=
  toAway (over K S)

lemma lay_val (S : Finset Nat.Primes) (J : D K) :
    (lay S J).val = cut (over K S) J := rfl

lemma Away.lay {J : D K} (h : Away (over K S) J) : (lay S J).val = J := h.cut_eq

@[simp] lemma lay_self (J : Track K S) : lay S J.val = J :=
  Subtype.ext (Away.lay J.prop)

def fly (i : K →+* L) : Track K S →+ Track L S :=
  ((hoist i).comp (awayGroup (over K S)).subtype).codRestrict _
    (fun J ↦ (hoist_away i _).mpr J.prop)

lemma fly_val (i : K →+* L) (J : Track K S) :
    (fly i J).val = hoist i J.val := rfl

lemma fly_inj (i : K →+* L) : Function.Injective (fly (S := S) i) :=
  fun _ _ e ↦ Subtype.ext (hoist_inj i (congrArg Subtype.val e))

lemma fly_id (J : Track K S) : fly (RingHom.id K) J = J := Subtype.ext (hoist_id _)

lemma fly_comp (i : K →+* L) (j : L →+* M) (J : Track K S) :
    fly (j.comp i) J = fly j (fly i J) := Subtype.ext (hoist_comp ..)

lemma fly_lay (S : Finset Nat.Primes) (i : K →+* L) (J : D K) :
    fly i (lay S J) = lay S (hoist i J) :=
  Subtype.ext (Finsupp.ext fun w ↦ by simp [fly_val, lay_val, hoist_apply, cut_apply])

lemma ClearSky.fly_div (h : ClearSky L S) (i : K →+* L) (x) :
    fly i (lay S (divisor x)) = lay S (divisor (i x)) := by
  rw [fly_lay]
  refine Subtype.ext (Finsupp.ext fun w ↦ ?_)
  by_cases m : w.p ∈ S
  · simp [lay_val,cut_apply,m]
  · simp [lay_val,cut_apply,m,hoist_apply,(h _ m).div_below i x w rfl]

abbrev asHom (g : Deck K) : K →+* K := g.toAlgHom.toRingHom

def rig : Move (Deck K) (Emb K) where
  act g a := a.comp (asHom g⁻¹)
  one _ := Emb.ext fun _ ↦ rfl
  mul g h a := by rw [mul_inv_rev]; rfl

lemma rig_apply (g : Deck K) (a : Emb K) (x : K) : rig g a x = a (g⁻¹ x) := rfl

lemma rig_inv (g : Deck K) (a : Emb K) : rig g⁻¹ a = a.comp (asHom g) :=
  congrArg (fun h ↦ a.comp (asHom h)) (inv_inv g)

lemma rig_smul (g : Deck K) (τ : GQ) (a : Emb K) :
    rig g (τ • a) = τ • rig g a := rfl

lemma rig_inj (a : Emb K) : Function.Injective (fun g ↦ rig g a) :=
  fun _ _ e ↦ inv_injective (AlgEquiv.ext fun x ↦ a.injective (DFunLike.congr_fun e x))

def ports : Move (Deck K) (V K) where
  act g v := v.below (asHom g⁻¹)
  one := below_id
  mul g h v := by rw [← below_comp,mul_inv_rev]; rfl

lemma ports_post (g : Deck K) (p : Nat.Primes) (a : Emb K) :
    ports g (post p a) = post p (rig g a) :=
  below_post ..

@[simp] lemma ports_p (g : Deck K) (v : V K) : (ports g v).p = v.p := below_p ..

lemma ports_inv (g : Deck K) (v : V K) :
    ports g⁻¹ v = v.below (asHom g) :=
  congrArg (fun h ↦ v.below (asHom h)) (inv_inv g)

def tracks : Dance (Deck K) (Track K S) where
  act g := fly (asHom g)
  one := fly_id
  mul g h := fly_comp (asHom h) (asHom g)

lemma tracks_fly (g : Deck K) : tracks (S := S) g = fly (asHom g) := rfl

lemma tracks_apply (g : Deck K) (J : Track K S) (v : V K) :
    (tracks g J).val v = J.val (ports g⁻¹ v) := by rw [ports_inv]; rfl

lemma tracks_atom (g : Deck K) (S : Finset Nat.Primes) (v : V K) :
    tracks g (lay S v.atom) = lay S (ports g v).atom :=
  Subtype.ext (Finsupp.ext fun w ↦ by
    simp [tracks_apply,lay_val,cut_apply,V.atom_apply,ports.eq g v w])

lemma ports_e (g : Deck K) : ∀ v, (ports g v).e = v.e :=
  every_post fun p a ↦ by
    rw [ports_post, ← (post_spec p).inertia_count, ← (post_spec p).inertia_count]
    symm
    apply Set.BijOn.ncard_eq (f := rig g)
    exact ⟨by rintro _ ⟨τ,hτ,rfl⟩; exact ⟨τ,hτ,rfl⟩, (rig.injective _).injOn, by
      rintro _ ⟨τ,hτ,rfl⟩; exact ⟨_,⟨τ,hτ,rfl⟩,rfl⟩⟩

lemma ports_div (g : Deck K) (x : K) :
    ∀ v, divisor (g x) v = divisor x (ports g⁻¹ v) :=
  every_post fun p a ↦ by
    by_cases hx : x = 0
    · simp [hx]
    have e₁ := (post_spec p).norm_pow a _ ((map_ne_zero g).mpr hx)
    have e₂ := (post_spec p).norm_pow (rig g⁻¹ a) _ hx
    rw [← ports_post,ports_e,rig_inv] at e₂
    exact neg_injective ((zpow_right_strictMono₀
      (Nat.one_lt_cast.mpr p.prop.one_lt)).injective (e₁.symm.trans e₂))

lemma tracks_div (S : Finset Nat.Primes) (g : Deck K) (x) :
    tracks g (lay S (divisor x)) = lay S (divisor (g x)) :=
  Subtype.ext (Finsupp.ext fun v ↦ by
    simp [tracks_apply,lay_val,cut_apply,ports_div])

end OAI.NumberTheory.RankCircuits.XL.Seed
