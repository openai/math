module

public import OAI.NumberTheory.Transcendence.Geo.Cx.Fiber
public import OAI.NumberTheory.Transcendence.Geo.Cx.FilteredColimit

/-! Filtered colimits and short exact sequences of fibers. -/

@[expose] public section

namespace OAI.NumberTheory.Transcendence
variable {I : Type*} [Preorder I]

namespace IsDirectLimit

variable {A : I → Type*} [∀ i, AddCommGroup (A i)] {A' : Type*} [AddCommGroup A']
  {a : ∀ ⦃i j⦄, i ≤ j → A i →+ A j} {a' : ∀ i, A i →+ A'}
variable {B : I → Type*} [∀ i, AddCommGroup (B i)] {B' : Type*} [AddCommGroup B']
  {b : ∀ ⦃i j⦄, i ≤ j → B i →+ B j} {b' : ∀ i, B i →+ B'}
variable {C : I → Type*} [∀ i, AddCommGroup (C i)] {C' : Type*} [AddCommGroup C']
  {c : ∀ ⦃i j⦄, i ≤ j → C i →+ C j} {c' : ∀ i, C i →+ C'}
variable {D : I → Type*} [∀ i, AddCommGroup (D i)] {D' : Type*} [AddCommGroup D']
  {d : ∀ ⦃i j⦄, i ≤ j → D i →+ D j} {d' : ∀ i, D i →+ D'}
variable {E : I → Type*} [∀ i, AddCommGroup (E i)] {E' : Type*} [AddCommGroup E']
  {e : ∀ ⦃i j⦄, i ≤ j → E i →+ E j} {e' : ∀ i, E i →+ E'}

/-- Naturality. -/
structure Maps (a : ∀ ⦃i j⦄, i ≤ j → A i →+ A j) (a' : ∀ i, A i →+ A')
    (b : ∀ ⦃i j⦄, i ≤ j → B i →+ B j) (b' : ∀ i, B i →+ B')
    (u : ∀ i, A i →+ B i) (u' : A' →+ B') : Prop where
  step {i j} (h : i ≤ j) : (u j).comp (a h) = (b h).comp (u i)
  tip (i) : u'.comp (a' i) = (b' i).comp (u i)

namespace Maps
variable {u : ∀ i, A i →+ B i} {u' : A' →+ B'}

lemma step_apply (H : Maps a a' b b' u u') {i j} (h : i ≤ j) (x) :
    u j (a h x) = b h (u i x) := DFunLike.congr_fun (H.step h) x

lemma tip_apply (H : Maps a a' b b' u u') (i) (x) :
    u' (a' i x) = b' i (u i x) := DFunLike.congr_fun (H.tip i) x
end Maps

lemma of_five [IsDirectedOrder I]
    {t : ∀ i, A i →+ B i} {t' : A' →+ B'}
    {u : ∀ i, B i →+ C i} {u' : B' →+ C'}
    {v : ∀ i, C i →+ D i} {v' : C' →+ D'}
    {w : ∀ i, D i →+ E i} {w' : D' →+ E'}
    (ht : Maps a a' b b' t t') (hu : Maps b b' c c' u u')
    (hv : Maps c c' d d' v v') (hw : Maps d d' e e' w w')
    (l : ∀ i, Function.Exact (t i) (u i)) (l' : Function.Exact t' u')
    (m : ∀ i, Function.Exact (u i) (v i)) (m' : Function.Exact u' v')
    (r : ∀ i, Function.Exact (v i) (w i)) (r' : Function.Exact v' w')
    (ha : Add a a') (hb : Add b b') (hd : Add d d') (he : Add e e')
    (refl : ∀ i x, c (le_refl i) x = x)
    (trans : ∀ {i j k} (h : i ≤ j) (g : j ≤ k) x, c (h.trans g) x = c g (c h x))
    (comm : ∀ {i j} (h : i ≤ j) x, c' j (c h x) = c' i x) :
    Add c c' := by
  refine of_add refl trans comm ?_ ?_
  · intro x
    obtain ⟨i,y,hy⟩ := hd.surj (v' x)
    obtain ⟨j,h,H⟩ := he.eq_zero (i := i) (x := w i y)
      (by rw [← hw.tip_apply, hy, r'.apply_apply_eq_zero])
    rw [← hw.step_apply] at H
    obtain ⟨z,hz⟩ := (r j _).mp H
    obtain ⟨p,hp⟩ := (m' (x - c' j z)).mp
      (by rw [map_sub, hv.tip_apply, hz, hd.comm, hy, sub_self])
    obtain ⟨k,g,q,rfl⟩ := hb.surj_ge j p
    exact ⟨k, u k q + c g z, by rw [map_add, ← hu.tip_apply, comm, hp, sub_add_cancel]⟩
  · intro i x hx
    obtain ⟨j,h,H⟩ := hd.eq_zero (i := i) (x := v i x)
      (by rw [← hv.tip_apply, hx, map_zero])
    rw [← hv.step_apply] at H
    obtain ⟨p,hp⟩ := (m j _).mp H
    obtain ⟨z,hz⟩ := (l' (b' j p)).mp (by rw [hu.tip_apply, hp, comm, hx])
    obtain ⟨k,q,rfl⟩ := ha.surj z
    rw [ht.tip_apply] at hz
    obtain ⟨s,g,g',heq⟩ := hb.eq_iff.mp hz
    exact ⟨s,h.trans g', by
      rw [trans h g', ← hp, ← hu.step_apply, ← heq,
        ← ht.step_apply, (l s).apply_apply_eq_zero]⟩

end IsDirectLimit

namespace Cx

lemma IsHColim.fiber [IsDirectedOrder I]
    {X : I → Cx} {Y : I → Cx} {X' : Cx} {Y' : Cx}
    {a : ∀ ⦃i j⦄, i ≤ j → (X i ⟶ₖ X j)} {a' : ∀ i, X i ⟶ₖ X'}
    {b : ∀ ⦃i j⦄, i ≤ j → (Y i ⟶ₖ Y j)} {b' : ∀ i, Y i ⟶ₖ Y'}
    (ha : IsHColim a a') (hb : IsHColim b b')
    (f : ∀ i, X i ⟶ₖ Y i) (g : X' ⟶ₖ Y')
    (h : ∀ {i j} (e : i ≤ j), (f j).comp (a e) = (b e).comp (f i))
    (h' : ∀ i, g.comp (a' i) = (b' i).comp (f i)) :
    let s := fun ⦃i j⦄ (e : i ≤ j) => fiber.map _ _ (h e)
    let t := fun i => fiber.map _ _ (h' i)
    (∀ i, s (le_refl i) = .id _) →
    (∀ {i j k} (e : i ≤ j) (d : j ≤ k), s (e.trans d) = (s d).comp (s e)) →
    (∀ {i j} (e : i ≤ j), (t j).comp (s e) = t i) →
    IsHColim s t := by
  intro s t hr ht hc n
  have l := sub_add_cancel n (1 : ℤ)
  refine IsDirectLimit.of_five ?_ ?_ ?_ ?_
    (fun i => (fiber.les (f i)).right l) ((fiber.les g).right l)
    (fun i => (fiber.les (f i)).left l) ((fiber.les g).left l)
    (fun i => (fiber.les (f i)).mid n) ((fiber.les g).mid n)
    (ha _) (hb _) (ha _) (hb _) ?_ ?_ ?_
  · exact ⟨fun e => (fiber.maps _ _ (h e)).comm_g _, fun i => (fiber.maps _ _ (h' i)).comm_g _⟩
  · exact ⟨fun e => (fiber.maps _ _ (h e)).comm_δ l, fun i => (fiber.maps _ _ (h' i)).comm_δ l⟩
  · exact ⟨fun e => (fiber.maps _ _ (h e)).comm_f _, fun i => (fiber.maps _ _ (h' i)).comm_f _⟩
  · exact ⟨fun e => (fiber.maps _ _ (h e)).comm_g _, fun i => (fiber.maps _ _ (h' i)).comm_g _⟩
  · intro i x; rw [hr, Hom.id_H]; rfl
  · intro i j k e d x; rw [ht e d, Hom.comp_H]; rfl
  · intro i j e x; rw [← hc e, Hom.comp_H]; rfl

namespace fiber

variable {X : Cx} {Y : Cx} {Z : Cx} {X' : Cx} {Y' : Cx} {Z' : Cx}
variable {x : X ⟶ₖ X'} {y : Y ⟶ₖ Y'} {z : Z ⟶ₖ Z'}
variable {a : X ⟶ₖ Y} {a' : X' ⟶ₖ Y'} {b : Y ⟶ₖ Z} {b' : Y' ⟶ₖ Z'}

lemma shortExact_map (u : y.comp a = a'.comp x) (v : z.comp b = b'.comp y)
    (s : ShortExact a b) (t : ShortExact a' b') :
    ShortExact (map _ _ u) (map _ _ v) where
  inj i _ _ h := ext (s.inj i (congrArg fst h)) (t.inj _ (congrArg snd h))
  exact i p := by
    constructor
    · intro h
      obtain ⟨r,hr⟩ := (s.exact i (fst p)).mp (congrArg fst h)
      obtain ⟨q,hq⟩ := (t.exact _ (snd p)).mp (congrArg snd h)
      exact ⟨mk r q, ext hr hq⟩
    · rintro ⟨r,rfl⟩
      exact ext (s.zero (fst r)) (t.zero (snd r))
  surj i p := by
    obtain ⟨r,hr⟩ := s.surj i (fst p)
    obtain ⟨q,hq⟩ := t.surj _ (snd p)
    exact ⟨mk r q, ext hr hq⟩

lemma map_congr_sq {c : X ⟶ₖ Y} {c' : X' ⟶ₖ Y'}
    (h : a = c) (h' : a' = c')
    {u : y.comp a = a'.comp x} {v : y.comp c = c'.comp x} :
    map _ _ u = map _ _ v := by
  subst c c'
  rfl

end fiber
end Cx
end OAI.NumberTheory.Transcendence
