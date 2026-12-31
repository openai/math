module

public import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Assembly
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Assembly.Fit.Assemble
import OAI.NumberTheory.Langlands.LatticeModifications.Travel.Travel

/-!
# Squares on tiles
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Travel

open CategoryTheory Supply Filter
open scoped Classical

variable {I K : Type} {J : K → Type} {U : UFrame I} {V : ∀ k, UFrame (J k)} {W : UFrame K}
variable {P N C : Type*} {P' N' : K → Type*} [Canvas P] [∀ k, Canvas (P' k)]
variable [Preorder P] [∀ k, Preorder (P' k)] [Category* C]
variable {R : Realm U P N} {R' : ∀ k, Realm (V k) (P' k) (N' k)}
variable {T : Tram N C} {T' : ∀ k, Tram (N' k) C}

variable {S : Assembly R W R'} {B : UP W T'} {A : Probe T B}
variable {x y z : Stop U P N} {x' y' z' : ∀ k, Stop (V k) (P' k) (N' k)}

namespace Probe.Square

variable {F G H : Face} {m n o : N} {a b c : ∀ k, N' k}
variable {f : T.obj F m ⟶ T.obj G n} {g : T.obj G n ⟶ T.obj H o}
variable {f' : Fleet T' F a G b} {g' : Fleet T' G b H c}

lemma comp (h : A.Square f f') (l : A.Square g g') (v : B.Valid) :
    A.Square (f ≫ g) (fun k => f' k ≫ g' k) := by
  have hb := v.comp h.cheap l.cheap
  refine ⟨hb.1, ?_⟩
  rw [← hb.2]
  exact h.sq.horiz_comp l.sq

lemma congr (h : A.Square f f') {r : T.obj F m ⟶ T.obj G n} {r' : Fleet T' F a G b}
    (v : B.Valid) (e : f = r) (e' : Fleet.Eqv f' r' W) :
    A.Square r r' := by
  have hb := v.congr h.cheap e'
  refine ⟨hb.1, ?_⟩
  rw [← hb.2, ← e]
  exact h.sq

lemma rev (h : A.Square f f') {r : T.obj G n ⟶ T.obj F m} {r' : Fleet T' G b F a}
    (v : B.Valid) (hc : B.Cheap r')
    (left : r ≫ f = 𝟙 _) (right : ∀ᶠ k in W.f, f' k ≫ r' k = 𝟙 _) :
    A.Square r r' := by
  have hb := v.comp h.cheap hc
  have rr := hb.2.trans (v.id _ hb.1 right)
  refine ⟨hc, ⟨?_⟩⟩
  rw [← Category.comp_id (A.move F ..), ← rr, ← Category.assoc (A.move F ..),
    ← h.sq.w, ← Category.assoc, ← Category.assoc, left, Category.id_comp]

end Probe.Square

namespace Realm.Tile

variable {n : N}

lemma noLater_src (_h : R.Tile x y n) (t : y.tempo ≤ x.tempo) :
    Probe.NoLater {x.card} {x.card, y.card} := by
  refine ⟨_, Finset.mem_singleton_self _, ?_⟩
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  exact ⟨le_rfl, t⟩

lemma noLater_tgt (h : R.Tile x y n) :
    Probe.NoLater {y.card} {x.card, y.card} := by
  refine ⟨_, Finset.mem_singleton_self _, ?_⟩
  simp only [Finset.forall_mem_insert, Finset.mem_singleton, forall_eq]
  exact ⟨h.step.1, le_rfl⟩

end Realm.Tile

namespace Tram

lemma exit_eq {F G : Face} {m : N} [i : IsIso (T.enter F G m)] :
    T.exit F G m = inv (T.enter F G m) := dite_eq_left i

namespace Valid

variable (v : T.Valid R) {n : N}
include v

lemma tile_src_iso (h : R.Tile x y n) (t : y.tempo ≤ x.tempo) :
    IsIso (T.incl x.face x.data n) :=
  v.incl_iso h.inc₁ h.src.active (v.valid.pair_active h.toLink) (h.noLater_src t)

lemma tile_between (h : R.Tile x y n) {F G} (e : F = x.face) (f : G = y.face) :
    T.incl F x.data n ≫ T.back F y.data n ≫ T.enter F G y.data =
      T.between R x y e f := by
  subst F G
  exact (v.travel_eq h).symm

lemma tile_between_rev (h : R.Tile x y n) (t : y.tempo ≤ x.tempo)
    {F G} (e : F = x.face) (f : G = y.face) :
    T.exit F G y.data ≫ T.incl F y.data n ≫ T.back F x.data n =
      T.between R y x f e := by
  subst F G
  change _ = T.travel R y x
  have h₁ := v.tile_src_iso h t
  have h₂ := v.tile_tgt_iso h
  have h₃ := v.tile_enter_iso h
  have iso : IsIso (T.travel R x y) := by
    rw [v.travel_eq h]
    exact v.direct_iso h t
  apply (cancel_epi (T.travel R x y)).mp
  rw [v.travel_comp h.src h.tgt h.src h.step.1 t, v.travel_id h.src,
    v.travel_eq h, direct, back_eq h₂, exit_eq, back_eq h₁]
  simp only [Category.assoc, IsIso.hom_inv_id_assoc, IsIso.inv_hom_id_assoc, IsIso.hom_inv_id]

end Valid

end Tram

namespace Probe.Valid

/-- Travel square. -/
structure Eqn (A : Probe T B) (h : S.Span x x') (l : S.Span y y') : Prop where
  le : x.tempo ≤ y.tempo
  le' : ∀ᶠ k in W.f, (x' k).tempo ≤ (y' k).tempo
  square : A.Square (T.travel R x y) (h.between l T')

variable (v : A.Valid S)
include v

private lemma rev_incl {F : Face} {m n : N} {a b : ∀ k, N' k}
    (h : A.Square (T.incl F m n) (fun k => (T' k).incl F (a k) (b k)))
    (hc : B.Cheap (fun k => (T' k).back F (a k) (b k)))
    (i : IsIso (T.incl F m n))
    (j : ∀ᶠ k in W.f, IsIso ((T' k).incl F (a k) (b k))) :
    A.Square (T.back F m n) (fun k => (T' k).back F (a k) (b k)) :=
  h.rev v.up hc (by rw [Tram.back_eq i, IsIso.inv_hom_id])
    (j.mono (fun _ t => by rw [Tram.back_eq t, IsIso.hom_inv_id]))

private lemma rev_entry {F G : Face} {m : N} {a : ∀ k, N' k}
    (h : A.Square (T.enter F G m) (fun k => (T' k).enter F G (a k)))
    (hc : B.Cheap (fun k => (T' k).exit F G (a k)))
    (i : IsIso (T.enter F G m))
    (j : ∀ᶠ k in W.f, IsIso ((T' k).enter F G (a k))) :
    A.Square (T.exit F G m) (fun k => (T' k).exit F G (a k)) :=
  h.rev v.up hc (by rw [Tram.exit_eq, IsIso.inv_hom_id])
    (j.mono (fun _ _ => by rw [Tram.exit_eq, IsIso.hom_inv_id]))

lemma link (h : S.Span x x') (l : S.Span y y') (hl : R.Link x y)
    (hl' : ∀ᶠ k in W.f, (R' k).Link (x' k) (y' k)) :
    Eqn A h l ∧ (y.tempo ≤ x.tempo →
      (∀ᶠ k in W.f, (y' k).tempo ≤ (x' k).tempo) → Eqn A l h) := by
  obtain ⟨n', ht⟩ := v.fit.has_tile hl'
  have g := v.fit.lift_tile h l hl ht
  have a := v.fit.tile h l hl ht
  have tp := v.fit.left.pair_active hl
  have tt := v.fit.left.tgt_active hl
  have ht' := v.right.and ht
  obtain ⟨i₁, c₁⟩ := v.horiz (v.fit.lift_span h) g h.pal a.inc₁ a.src.active tp
    (ht'.mono fun _ ⟨vk, t⟩ => ⟨t.inc₁, t.src.active, vk.valid.pair_active t.toLink⟩)
  obtain ⟨i₂, c₂⟩ := v.horiz (v.fit.lift_span l) g h.pal a.inc₂ tt tp
    (ht'.mono fun _ ⟨vk, t⟩ =>
      ⟨t.inc₂, vk.valid.tgt_active t.toLink, vk.valid.pair_active t.toLink⟩)
  obtain ⟨i₃, c₃⟩ := v.vert (v.fit.lift_span l) h.pal l.pal tt a.tgt.active hl.pal
    (ht'.mono fun _ ⟨vk, t⟩ =>
      ⟨vk.valid.tgt_active t.toLink, t.tgt.active, t.pal⟩)
  constructor
  · have j₂ := v.rev_incl i₂ (c₂ a.noLater_tgt (ht.mono fun _ t => t.noLater_tgt))
      (v.left.tile_tgt_iso a) (ht'.mono fun k ⟨vk, t⟩ => by
        rw [h.pal.shape k]
        exact vk.tile_tgt_iso t)
    exact ⟨hl.step.1, hl'.mono (fun _ hk => hk.step.1),
      (i₁.comp (j₂.comp i₃ v.up) v.up).congr v.up
        (v.left.tile_between a rfl rfl)
        (ht'.mono fun k ⟨vk, t⟩ => vk.tile_between t (h.pal.shape k) (l.pal.shape k))⟩
  · intro le le'
    have hs := ht'.and le'
    have j₃ := v.rev_entry i₃ c₃ (v.left.tile_enter_iso a) (ht'.mono fun k ⟨vk, t⟩ => by
      rw [h.pal.shape k, l.pal.shape k]
      exact vk.tile_enter_iso t)
    have j₁ := v.rev_incl i₁ (c₁ (a.noLater_src le)
      (hs.mono fun _ ⟨⟨_, t⟩, e⟩ => t.noLater_src e))
      (v.left.tile_src_iso a le) (hs.mono fun k ⟨⟨vk, t⟩, e⟩ => by
        rw [h.pal.shape k]
        exact vk.tile_src_iso t e)
    exact ⟨le, le',
      (j₃.comp (i₂.comp j₁ v.up) v.up).congr v.up
        (v.left.tile_between_rev a le rfl rfl)
        (hs.mono fun k ⟨⟨vk, t⟩, e⟩ =>
          vk.tile_between_rev t e (h.pal.shape k) (l.pal.shape k))⟩

end Probe.Valid

end OAI.NumberTheory.Langlands.LatticeModifications.Travel
