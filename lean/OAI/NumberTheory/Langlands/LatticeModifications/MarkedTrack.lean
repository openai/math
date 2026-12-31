module

public import OAI.NumberTheory.Langlands.LatticeModifications.Coin.Coin
public import OAI.NumberTheory.Langlands.AG.Op.Bind
public import OAI.NumberTheory.Langlands.AG.Units
public import OAI.NumberTheory.Langlands.AG.Cancel

/-!
# Applying operations to compact cycles
-/

@[expose] public section
noncomputable section
open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications
open AG AG.Space

universe u
variable {k : Type} [CommRing k] [BM (Space k)] [Biv (Space k)]
variable {X Y Z U V T N : Space k}

lemma proper_toPt {f : Y ⟶ X} (hf : BProper f) (h : BProper X.toPt) :
    BProper Y.toPt := hf.comp h

lemma proper_via [ProperCancel (Space k)] {f : Y ⟶ X} {g : X ⟶ Z} {h : Y ⟶ Z}
    (hh : BProper h) (hg : BProper g) (e : f ≫ g = h) :
    BProper f :=
  BProper.of_comp (e.symm ▸ hh) hg.rep

variable [Good (pt k)]

lemma good_pt (h : BProper T.toPt) : Good T :=
  h.rep (.id_horiz T.toPt)

namespace Coin

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {G : Type}
variable (σ : G → (N ⟶ N)) (ρ : G → Module.End ℂ W)
variable {f : Y ⟶ X}

def track (ht : BProper T.toPt) (hf : BProper f) (α : Op f)
    (a : T ⟶ X) (b : pb f a ⟶ N) : CH T →ₗ[ℚ] W →ₗ[ℂ] Coin σ ρ :=
  have := good_pt ht
  of σ ρ (proper_toPt (hf.base (pb.isPullback _ _)) ht) b ∘ₗ
    α.act (pb.isPullback _ _)


lemma track_def (ht : BProper T.toPt) (hf : BProper f) (α : Op f)
    (a : T ⟶ X) (b : pb f a ⟶ N) (x : CH T) :
    have := good_pt ht
    track σ ρ ht hf α a b x =
    of σ ρ (proper_toPt (hf.base (pb.isPullback _ _)) ht) b
      (α.act (pb.isPullback _ _) x) := rfl

lemma track_push_act [Good T] (ht : BProper T.toPt) (hf : BProper f) (α : Op f)
    {a : T ⟶ X} {v : V ⟶ Y} {p : V ⟶ T} (t : IsPullback v p f a)
    (hu : BProper U.toPt) {a' : U ⟶ X} {b' : pb f a' ⟶ N}
    {c : T ⟶ U} (hc : BProper c) (e : c ≫ a' = a)
    {b : V ⟶ N}
    (eq : ∀ (d : V ⟶ pb f a'), d ≫ pb.fst .. = v → d ≫ pb.snd .. = p ≫ c → d ≫ b' = b)
    (x : CH T) :
    track σ ρ hu hf α a' b' (BM.push c x) =
    of σ ρ (proper_toPt (hf.base t) ht) b (α.act t x) := by
  have := good_pt hu
  obtain ⟨d,s,h⟩ := map_pb t (pb.isPullback f a') e
  rw [track_def, α.natural t _ hc e h s.w, ← eq d h s.w]
  exact push _ _ (hc.base s.flip) _ _ _ _


lemma track_push (ht : BProper T.toPt) (hf : BProper f) (α : Op f)
    (hu : BProper U.toPt)
    {a : T ⟶ X} {a' : U ⟶ X} {c : T ⟶ U} (hc : BProper c) (e : c ≫ a' = a)
    {b : pb f a ⟶ N} {b' : pb f a' ⟶ N}
    (eq : ∀ (d : pb f a ⟶ pb f a'), d ≫ pb.fst .. = pb.fst .. →
      d ≫ pb.snd .. = pb.snd .. ≫ c → d ≫ b' = b)
    (x : CH T) :
    track σ ρ hu hf α a' b' (BM.push c x) =
    track σ ρ ht hf α a b x :=
  have := good_pt ht
  track_push_act _ _ ht hf α (pb.isPullback _ _) hu hc e eq x

lemma track_act [Good T] (ht : BProper T.toPt) (hf : BProper f) (α : Op f)
    {a : T ⟶ X} (b : pb f a ⟶ N)
    {v : V ⟶ Y} {p : V ⟶ T} (t : IsPullback v p f a)
    (x : CH T) :
    track σ ρ ht hf α a b x =
    of σ ρ (proper_toPt (hf.base t) ht) (pb.lift v p t.w ≫ b) (α.act t x) := by
  conv_lhs => rw [← BMLaws.push_id x]
  refine track_push_act _ _ ht hf α t ht (.id _) (Category.id_comp _) ?_ x
  intro d h h'
  rw [Category.comp_id] at h'
  rw [show d = pb.lift v p t.w from pb.hom_ext h h']


lemma track_post_act [ProperCancel (Space k)] [Good T]
    (ht : BProper T.toPt) (hf : BProper f) (α : Op f)
    {h : Z ⟶ X} (hh : BProper h) {j : Y ⟶ Z} (e : j ≫ h = f)
    {a : T ⟶ X} (b : pb h a ⟶ N)
    {v : V ⟶ Y} {p : V ⟶ T} (t : IsPullback v p f a) (x : CH T) :
    track σ ρ ht hh (α.post j e) a b x =
    of σ ρ (proper_toPt (hf.base t) ht)
      (pb.lift (v ≫ j) p (by rw [Category.assoc, e, t.w]) ≫ b) (α.act t x) := by
  have hj := proper_via hf hh e
  subst f
  obtain ⟨d,s,hd⟩ := split_pb t (pb.isPullback h a)
  rw [track_def, α.post_act hj hh.rep _ s hd t]
  rw [push _ _ (hj.base s) _ (proper_toPt (hf.base t) ht)]
  congr 3
  exact pb.hom_ext s.w.symm hd

lemma track_base (ht : BProper T.toPt) (hf : BProper f) (α : Op f)
    {g : V ⟶ U} {c : V ⟶ Y} {r : U ⟶ X} (t : IsPullback c g f r)
    {a : T ⟶ U} {b : pb g a ⟶ N} {a' : T ⟶ X} {b' : pb f a' ⟶ N}
    (e : a ≫ r = a')
    (compat : pb.lift (pb.fst .. ≫ c) (pb.snd ..) (by
      rw [Category.assoc, t.w, ← Category.assoc, pb.condition, Category.assoc, e]) ≫ b' = b)

    (x : CH T) :
    track σ ρ ht (hf.base t) (α.base t) a b x =
    track σ ρ ht hf α a' b' x := by
  have := good_pt ht
  subst a' b
  rw [track_def, Op.base_act, track_act _ _ _ _ _ _ ((pb.isPullback g a).paste_horiz t)]

lemma track_bind [ProperCancel (Space k)] (ht : BProper T.toPt)
    (hf : BProper f) (α : Op f)
    {g : V ⟶ U} (hg : BProper g) (β : Op g) {h : Z ⟶ X} (hh : BProper h)
    {r : Y ⟶ U} {j : pb g r ⟶ Z} (ej : j ≫ h = pb.snd .. ≫ f)
    {a : T ⟶ X} {b : pb h a ⟶ N} {d : pb f a ⟶ U} {s : pb g d ⟶ N}
    (e : pb.fst .. ≫ r = d)
    (compat : ∀ {D : Space k} (z : D ⟶ pb g r) (m : D ⟶ pb f a)
        (eq : z ≫ pb.snd .. = m ≫ pb.fst ..),
      pb.lift (z ≫ pb.fst ..) m (by
        rw [Category.assoc, pb.condition, ← Category.assoc, eq, Category.assoc, e]) ≫ s =
      pb.lift (z ≫ j) (m ≫ pb.snd ..) (by
        rw [Category.assoc, ej, ← Category.assoc, eq]
        simp only [Category.assoc, pb.condition]) ≫ b)
    (x : CH T) :
    have := good_pt ht
    track σ ρ ht hh (Op.bind r j ej α β) a b x =
    track σ ρ (proper_toPt (hf.base (pb.isPullback _ _)) ht) hg β d s
      (α.act (pb.isPullback _ _) x) := by
  have := good_pt ht
  subst d
  obtain ⟨D,z,m,t⟩ := obtain_pb (pb.snd g r) (pb.fst f a)
  have rt := pb.isPullback g r
  have at' := pb.isPullback f a
  have := hf.rep at'
  dsimp only
  rw [Op.bind_apply, track_post_act _ _ _ ((hg.base rt).comp hf) _ hh _ _ (t.paste_vert at'),
    Op.thenOp_act _ _ hf.rep (hg.base rt).rep at' t, Op.base_act,
    track_act _ _ _ _ _ _ (t.paste_horiz rt), compat z m t.w]

lemma track_route_act [ProperCancel (Space k)] [Good T]
    (ht : BProper T.toPt) (hf : BProper f) (α : Op f)
    {g : Z ⟶ U} (hg : BProper g) {r : U ⟶ X} {j : pb f r ⟶ Z}
    (ej : j ≫ g = pb.snd ..)
    {a : T ⟶ U} (b : pb g a ⟶ N)
    {a' : T ⟶ X} {v : V ⟶ Y} {p : V ⟶ T} (t : IsPullback v p f a')
    (e : a ≫ r = a')
    (x : CH T) :
    let w := pb.lift v (p ≫ a) (show _ = _ ≫ r by rw [Category.assoc, e, t.w])
    track σ ρ ht hg (Op.route r j ej α) a b x =
    of σ ρ (proper_toPt (hf.base t) ht)
      (pb.lift (w ≫ j) p (by rw [Category.assoc, ej]; rfl) ≫ b)
      (α.act t x) := by
  intro w
  subst a'
  have s := pb.isPullback f r
  have t' : IsPullback w p (pb.snd f r) a := .of_right t rfl s
  change track σ ρ ht hg ((α.base s).post j ej) a b x = _
  rw [track_post_act _ _ _ (hf.base s) _ _ _ _ t', Op.base_act]
  rfl

end Coin
end OAI.NumberTheory.Langlands.LatticeModifications
