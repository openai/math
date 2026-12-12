module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.ExtLift
import OAI.NumberTheory.Transcendence.Geo.Point.LocalYoneda

/-!
# Exactness of extensions

Factorization through kernel. Factorization through cokernel
(for locally noetherian base, as we only define `Extension`
using local points and we appeal to the Noetherian local Yoneda lemma).
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.AGp

variable {S : Scheme.{0}} {G H K B : AGp S}

lemma isAdditive_of_local {f : G.alg ⟶ H.alg}
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) (x y : G.pt s),
      act G H f s (x + y) = act G H f s x + act G H f s y) :
    IsAdditive G H f := by
  rw [isAdditive_iff]
  apply H.run_ext_local
  intro R _ _ s z
  obtain ⟨x, hx⟩ := (G.rawEquiv s).surjective ((G.alg.fst G.alg).pt z)
  obtain ⟨y, hy⟩ := (G.rawEquiv s).surjective ((G.alg.snd G.alg).pt z)
  rw [← SFT.pairPt_fst_snd z, ← hx, ← hy]
  simpa [act, symm_rawEquiv_pt] using h s x y

lemma exists_hom_of_local [IsLocallyNoetherian S]
    (F : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R), G.pt s → H.pt s)
    (hn : ∀ {R R' : Type} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R']
      {s : S.pt R} (φ : R →+* R') (x : G.pt s),
      F _ (G.map φ rfl x) = H.map φ rfl (F _ x))
    (ha : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) (x y : G.pt s),
      F _ (x+y) = F _ x + F _ y) :
    ∃ f : G ⟶ H, ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) (x : G.pt s),
      f.pt s x = F s x := by
  obtain ⟨f,hf⟩ := SFT.exists_hom_of_localPt (D := G.alg) (E := H.alg)
    (fun x => H.rawEquiv _ (F _ ((G.rawEquiv _).symm x))) (by
      intros; rw [symm_rawEquiv_map, hn, map_rawEquiv])
  have eq {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) (x : G.pt s) :
      act G H f s x = F s x := by simp [act, run, hf]
  exact ⟨ofAlg _ _ f (isAdditive_of_local (by intros; simp [eq,ha])), eq⟩

lemma isIso_of_local (f : G ⟶ H)
    (h : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R),
      Function.Bijective (f.pt s)) : IsIso f := by
  have : IsIso f.alg := SFT.Hom.isIso_of_localPt _ (by
    intro R _ _ s
    have e : f.alg.pt = H.rawEquiv s ∘ f.pt s ∘ (G.rawEquiv s).symm := funext (alg_pt _)
    rw [e]
    exact (H.rawEquiv s).bijective.comp ((h s).comp (G.rawEquiv s).symm.bijective))
  exact isIso_of_alg _

namespace Extension

variable {i : G ⟶ H} {p : H ⟶ K} (h : Extension i p)
include h

lemma isPullback : IsPullback i (0 : G ⟶ trivialGp S) p 0 :=
  PtPullback.isPullback
    { comm := by rw [h.zero, zero_comp]
      ext := fun e _ => h.inj _ e
      surj := fun x _ e => by
        obtain ⟨z,hz⟩ := (h.exact _ x).mp e
        exact ⟨z,hz,Subsingleton.elim ..⟩ }

/-- Lift to kernel. -/
def lift (f : B ⟶ H) (w : f ≫ p = 0) : B ⟶ G :=
  h.isPullback.lift f 0 (by rw [w, zero_comp])

@[reassoc (attr := simp)] lemma lift_i (f : B ⟶ H) (w : f ≫ p = 0) :
    h.lift f w ≫ i = f :=
  h.isPullback.lift_fst ..

lemma congr_of_zero (f : H ⟶ B) (w : i ≫ f = 0)
    {R : Type} [CommRing R] {s : S.pt R} {x y : H.pt s}
    (e : p.pt _ x = p.pt _ y) :
    f.pt _ x = f.pt _ y := by
  obtain ⟨z,hz⟩ := (h.exact _ (x-y)).mp (by simp [e])
  rw [← sub_eq_zero, ← map_sub, ← hz]
  exact congr_pt w _

lemma exists_desc [IsLocallyNoetherian S] (f : H ⟶ B) (w : i ≫ f = 0) :
    ∃ g, p ≫ g = f := by
  choose x hx using (fun {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R) =>
    h.surj s)
  obtain ⟨g,hg⟩ := exists_hom_of_local (fun s y => f.pt s (x s y))
    (by intros; rw [← f.naturality]; exact h.congr_of_zero _ w (by simp [hx]))
    (by intros; rw [← map_add]; exact h.congr_of_zero _ w (by simp [hx]))
  exact ⟨g, Hom.ext_local (by intros; rw [comp_pt, AddMonoidHom.comp_apply, hg]
                              exact h.congr_of_zero _ w (hx ..))⟩

/-- Descend to quotient. -/
def desc [IsLocallyNoetherian S] (f : H ⟶ B) (w : i ≫ f = 0) : K ⟶ B :=
  (h.exists_desc f w).choose

@[reassoc (attr := simp)] lemma p_desc [IsLocallyNoetherian S] (f : H ⟶ B) (w : i ≫ f = 0) :
    p ≫ h.desc f w = f :=
  (h.exists_desc f w).choose_spec

end Extension

lemma isPullback_of_local {a : B ⟶ G} {b : B ⟶ H} {f : G ⟶ K} {g : H ⟶ K}
    (w : a ≫ f = b ≫ g)
    (inj : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} {z z' : B.pt s},
      a.pt s z = a.pt s z' → b.pt s z = b.pt s z' → z = z')
    (surj : ∀ {R : Type} [CommRing R] [IsLocalRing R] {s : S.pt R} (x : G.pt s) (y : H.pt s),
      f.pt s x = g.pt s y → ∃ z, a.pt s z = x ∧ b.pt s z = y) :
    IsPullback a b f g := by
  let l := pullback.lift a b w
  have pb := IsPullback.of_hasPullback f g
  have : IsIso l := isIso_of_local _ (by
    intro R _ _ s
    have hl (z) : (pullback.fst f g).pt s (l.pt s z) = a.pt s z :=
      congr_pt (pullback.lift_fst ..) _
    have hr (z) : (pullback.snd f g).pt s (l.pt s z) = b.pt s z :=
      congr_pt (pullback.lift_snd ..) _
    refine ⟨fun _ _ e => inj (by rw [← hl, ← hl, e]) (by rw [← hr, ← hr, e]), fun y => ?_⟩
    obtain ⟨z,h₁,h₂⟩ := surj _ _ (congr_pt pb.w y)
    exact ⟨z,(ptPullback pb).ext ((hl z).trans h₁) ((hr z).trans h₂)⟩)
  exact .of_iso_pullback ⟨w⟩ (asIso l) (pullback.lift_fst ..) (pullback.lift_snd ..)

namespace Extension

variable {i : G ⟶ H} {p : H ⟶ K}

lemma of_local
    (hinj : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R),
      Function.Injective (i.pt s))
    (hex : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R),
      Function.Exact (i.pt s) (p.pt s))
    (hsurj : ∀ {R : Type} [CommRing R] [IsLocalRing R] (s : S.pt R),
      Function.Surjective (p.pt s)) : Extension i p := by
  have w : i ≫ p = 0 := Hom.ext_local fun s x => (hex s _).mpr ⟨x,rfl⟩
  have pb : IsPullback i (0 : G ⟶ trivialGp S) p 0 :=
    isPullback_of_local (by rw [w, zero_comp]) (fun e _ => hinj _ e) fun x _ e => by
      obtain ⟨z,hz⟩ := (hex _ x).mp e; exact ⟨z,hz,Subsingleton.elim ..⟩
  have pt := ptPullback pb
  refine ⟨fun _ _ _ e => pt.ext e (Subsingleton.elim ..), fun _ x => ?_, hsurj⟩
  constructor
  · intro e; obtain ⟨z,hz,-⟩ := pt.surj x 0 e; exact ⟨z,hz⟩
  · rintro ⟨z,rfl⟩; exact congr_pt w z

variable {G' H' K' : AGp S} {i' : G' ⟶ H'} {p' : H' ⟶ K'}
  (h : Extension i p) (h' : Extension i' p')

include h h'

lemma isPullback_of_iso {a : G ⟶ G'} [IsIso a] {b : H ⟶ H'} {c : K ⟶ K'}
    (ha : i ≫ b = a ≫ i') (hb : p ≫ c = b ≫ p') :
    IsPullback p b c p' := by
  refine isPullback_of_local hb ?_ ?_
  · intro R _ _ s z z' e e'
    obtain ⟨x,hx⟩ := (h.exact s (z-z')).mp (by simp [e])
    have : x = 0 := (bijective_pt a s).injective <| h'.inj _ (by
      have e'' : b.pt s (i.pt s x) = _ := congr_pt ha x
      simp [hx,e'] at e''
      simpa using e''.symm)
    exact sub_eq_zero.mp (by rw [← hx, this, map_zero])
  · intro R _ _ s x y e
    obtain ⟨z,rfl⟩ := h.surj s x
    obtain ⟨t',ht'⟩ := (h'.exact s (y - b.pt s z)).mp (by
      rw [map_sub, ← e]; exact sub_eq_zero.mpr (congr_pt hb z))
    obtain ⟨t,rfl⟩ := (bijective_pt a s).surjective t'
    exact ⟨i.pt s t + z, by simp [h.zero_pt], by
      rw [map_add, ← eq_sub_iff_add_eq]
      exact (congr_pt ha t).trans ht'⟩

lemma isIso {a : G ⟶ G'} [IsIso a] {b : H ⟶ H'} {c : K ⟶ K'} [IsIso c]
    (ha : i ≫ b = a ≫ i') (hb : p ≫ c = b ≫ p') : IsIso b :=
  (h.isPullback_of_iso h' ha hb).isIso_snd_of_isIso

end Extension

end OAI.NumberTheory.Transcendence.AGp
