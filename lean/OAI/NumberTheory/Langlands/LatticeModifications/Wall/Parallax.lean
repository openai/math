module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Full
import OAI.NumberTheory.Langlands.LatticeModifications.GaugeFil

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG AG.Space CategoryTheory Shape

variable {R : Roster} {S : Shape R} {D : Setting R} {O : Layer S}
    {Y : Special O} {A B C : R.Alg}


open _root_.OAI.NumberTheory.Langlands.Witt

variable [PerfectRing A R.p] [PerfectRing B R.p]

private lemma cosetReflection {φ : A ⟶ B} (inj : Function.Injective φ)
    {n : ℕ} {E : Type}
    (F : Coset n E (WittVector R.p A) (Laurent R.p A) →
      Coset n E (WittVector R.p B) (Laurent R.p B))
    (mk : ∀ x, F (Coset.mk _ x) =
      Coset.mk _ (Gauge.map (Laurent.map φ.hom.toRingHom) x)) :
    Function.Injective F := by
  intro x y
  obtain ⟨x,rfl⟩ := Coset.mk_surjective x
  obtain ⟨y,rfl⟩ := Coset.mk_surjective y
  rw [mk,mk,Coset.mk_eq_mk,Coset.mk_eq_mk]
  rintro ⟨a,e⟩
  have h : (Gauge.map (Laurent.map φ.hom.toRingHom) (x⁻¹ * y)).Bounded 0 := by
    rw [map_mul,map_inv, ← e,inv_mul_cancel_left]
    exact Gauge.bounded_laurent a
  rw [Gauge.Bounded,← map_inv] at h
  have hb : (x⁻¹ * y).Bounded 0 :=
    ⟨fun i j k => (Laurent.fil_map_iff (f := φ.hom.toRingHom) inj).mp (h.1 i j k),
     fun i j k => (Laurent.fil_map_iff (f := φ.hom.toRingHom) inj).mp (h.2 i j k)⟩
  obtain ⟨b,eb⟩ := Gauge.bounded_zero_iff.mp hb
  exact ⟨b,(congrArg (x * ·) eb).trans (mul_inv_cancel_left ..)⟩

private lemma stringReflection {φ : A ⟶ B} (inj : Function.Injective φ)
    {x y : S.RatStrings A} (e : x.map φ.hom.toRingHom = y.map φ.hom.toRingHom) :
    x = y := by
  funext i
  let f := Tags.rationalHom R.p (S.profile i) R.σ φ.hom.toRingHom
  refine Tags.String.ext (funext fun j => ?_) (funext fun j => ?_)
  · apply cosetReflection inj f.coset (fun _ => rfl)
    exact congrFun (congrArg Tags.String.lat (congrFun e i)) j
  · apply cosetReflection inj f.coset (fun _ => rfl)
    exact congrFun (congrArg Tags.String.aux (congrFun e i)) j

lemma Badge.actor_separated (b : Badge S A) {a c : S.Actor ⊤ A} {h k}
    (e : b.act a h = b.act c k) : a = c := by
  have hh : Changes.map (R.unjet A) a = Changes.map (R.unjet A) c := by
    funext i
    have v := congrFun (congrArg Badge.score e) i
    rw [Badge.score_act, Badge.score_act] at v
    have u := (b.score i).act_injective Laurent.of_injective v
    have t := congrArg (fun z => ((fun j => (z.edge j).val), z.close)) u
    exact t
  have w := congrArg (Changes.map (jetInv A)) hh
  rw [← Changes.map_comp,← Changes.map_comp,jetInv_unjet] at w
  exact w

lemma RootPt.parallax {φ : A ⟶ B} (inj : Function.Injective φ)
    (mono : Function.Injective (Y.space.map φ))
    {x y : RootPt Y A} {a : S.Actor ⊤ B} {h}
    (e : (x.map φ).act a h = y.map φ) :
    ∃ c k, x.act c k = y := by
  have v : (x.badge.map φ).act a h = y.badge.map φ := congrArg RootPt.badge e
  have s := (x.badge.map φ).strings_act a h
  rw [v,Badge.score_map,Badge.score_map,Score.strings_map,Score.strings_map] at s
  obtain ⟨c,k,w⟩ := Badge.exists_act (stringReflection inj s.symm)
  have ac : a = Actor.map φ c :=
    (x.badge.map φ).actor_separated (v.trans (by rw [← w,Badge.map_act]))
  subst a
  rw [← RootPt.map_act x c k] at e
  exact ⟨c,k,RootPt.ext w (mono (congrArg RootPt.pt e))⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
