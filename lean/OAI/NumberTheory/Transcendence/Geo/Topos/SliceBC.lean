module

public import OAI.NumberTheory.Transcendence.Geo.Topos.Slice
public import OAI.NumberTheory.Transcendence.Geo.Topos.Compact
public import OAI.NumberTheory.Transcendence.Geo.Topos.PushBC

/-!
# Slice base change

Consider a commuting square of geometric morphisms:

    X' --j--> X
    g         f
    ↓         ↓
    Y' --i--> Y.

Take a piece k for i. It pulls back to a piece k' for j. If both are
slices, we have (underived and derived) base change there. This uses
that any subpiece of k bijective on total points still has that
property after pullback.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Transcendence

open Function

attribute [local implicit_reducible] Geom.comp Geom.pullSh

variable {X Y X' Y' : Site} {i : Geom Y' Y} {j : Geom X' X}
  {f : Geom X Y} {g : Geom X' Y'}
  {U : Sh Y} {V : Sh Y'} {P : Sh Y} {Q : Sh Y'}

namespace Sh.Piece

variable (w : i.comp g = f.comp j)

/-- Base change of a piece. -/
def bc (k : Piece i U V) : Piece j (f.pullSh U) (g.pullSh V) where
  app p := k.extend w p
  map := (Geom.pull_comp f j U.sheets) ▸ (k.extend w).map

lemma bc_total (k : Piece i U V) (p : X'.pt) (z : V (g p)) :
    k.total ⟨_, z⟩ = ⟨_, (k.bc w).app p z⟩ :=
  k.total_extend w p z

variable {k : Piece i U V} {l : Piece i P Q} {a : P.Hom U} {b : Q.Hom V}

lemma bc_comm (h : ∀ y z, k.app y (b y z) = a _ (l.app y z))
    (p : X'.pt) (z : Q (g p)) :
    (k.bc w).app p (b _ z) = a _ ((l.bc w).app p z) := by
  have e := congrArg (fun r : P.Total => (⟨_, a _ r.2⟩ : U.Total)) (l.bc_total w p z)
  change (⟨_, a _ (l.app _ z)⟩ : U.Total) = _ at e
  rw [← h] at e
  exact sigma_mk_injective (β := U) (((k.bc_total w p (b _ z)).symm).trans e)

lemma Subpiece.bc (h : k.Subpiece l) : (k.bc w).Subpiece (l.bc w) := by
  obtain ⟨a,b,h⟩ := h
  exact ⟨f.pullHom a, g.pullHom b, bc_comm w h⟩

lemma Subpiece.bijective_bc (h : k.Subpiece l)
    (hk : Injective k.total) (hk' : Bijective (k.bc w).total) (hl : Bijective l.total) :
    Bijective (l.bc w).total := by
  obtain ⟨a,b,h⟩ := h
  constructor
  · rintro ⟨p,z⟩ ⟨q,t⟩ e
    have H : (⟨p,b _ z⟩ : (g.pullSh V).Total) = ⟨q,b _ t⟩ := by
      apply hk'.1
      unfold total
      dsimp
      rw [bc_comm w h, bc_comm w h]
      exact congrArg (ofHom (U := f.pullSh U) (f.pullHom a)).total e
    obtain rfl : p = q := congrArg Sigma.fst H
    have hzt := hl.1 ((l.bc_total w p z).trans
      ((congrArg (canonical f P).total e).trans (l.bc_total w p t).symm))
    exact congrArg (Sigma.mk p) (sigma_mk_injective (β := Q) hzt)
  · rintro ⟨x,s⟩
    obtain ⟨⟨p,n⟩,e⟩ := hk'.2 ⟨x,a _ s⟩
    obtain rfl : j p = x := congrArg Sigma.fst e
    obtain ⟨⟨y,z⟩,e'⟩ := hl.2 ⟨_,s⟩
    have H : (⟨_,n⟩ : V.Total) = ⟨y,b y z⟩ := by
      apply hk
      rw [k.bc_total w p n]
      refine (congrArg (canonical f U).total e).trans ?_
      refine (congrArg (ofHom a).total e'.symm).trans ?_
      exact congrArg (Sigma.mk _) (h _ _).symm
    obtain rfl : g p = y := congrArg Sigma.fst H
    exact ⟨⟨p,z⟩, congrArg (Sigma.mk _) (sigma_mk_injective (β := P)
      ((l.bc_total w p z).symm.trans e'))⟩

lemma IsSlice.subpiece_bc (hk : k.IsSlice) (hk' : (k.bc w).IsSlice)
    (h : k.Subpiece l) (hl : Bijective l.total) : (l.bc w).IsSlice :=
  hk'.subpiece (h.bc w) (h.bijective_bc w hk.bijective.1 hk'.bijective hl)

end Sh.Piece

namespace CxSh.Arrow

variable {A : CxSh X} {B : CxSh X'}

lemma onSection_congr_total {u u' : A.Arrow B} {P : Sh X} {Q : Sh X'}
    {k : Sh.Piece u.base P Q} {k' : Sh.Piece u'.base P Q} (h : u = u')
    (e : ∀ r, k.total r = k'.total r) :
    u.onSection k = u'.onSection k' := by
  subst u'
  rw [Sh.Piece.total_injective (funext e)]

variable (u : A.Arrow B) (w : i.comp g = f.comp u.base)

lemma pushSection_natural (k : Sh.Piece i U V) :
    (g.pushSection B V).comp ((u.push _ _ _ w).onSection k) =
      (u.onSection (k.bc w)).comp (f.pushSection A U) := by
  rw [Geom.pushSection, Geom.pushSection, ← comp_onSection, ← comp_onSection]
  exact onSection_congr_total (counit_push u w) fun r => k.bc_total w r.1 r.2

lemma bijective_push_onSection_iff (k : Sh.Piece i U V) (n) :
    Bijective (((u.push _ _ _ w).onSection k).f n) ↔
      Bijective ((u.onSection (k.bc w)).f n) := by
  rw [← Bijective.of_comp_iff' (g.pushSection_bijective B V n)]
  change Bijective (((g.pushSection B V).comp ((u.push _ _ _ w).onSection k)).f n) ↔ _
  rw [pushSection_natural]
  exact (f.pushSection_bijective A U n).of_comp_iff ((u.onSection (k.bc w)).f n)

lemma bijective_push_slice {k : Sh.Piece i U V}
    (hk : k.IsSlice) (hk' : (k.bc w).IsSlice) (n : ℤ)
    (h : ∀ p, V (g p) → Bijective ((u.app p).f n)) (y : Y'.pt) (z : V y) :
    Bijective (((u.push _ _ _ w).app y).f n) := by
  refine hk.bijective_of_sections ((u.push _ _ _ w).map n) ?_ y z
  intro Z J l hl hlb
  refine (u.bijective_push_onSection_iff w l n).mpr ?_
  apply bijective_onSection_of_slice _ (hk.subpiece_bc w hk' hl hlb)
  obtain ⟨_,b,_⟩ := hl
  exact fun p z => h p (b _ z)

lemma bijective_Rpush_slice {k : Sh.Piece i U V}
    (hk : k.IsSlice) (hk' : (k.bc w).IsSlice)
    (h : ∀ p, V (g p) → ∀ n, Bijective ((u.app p).f n)) (y : Y'.pt) (z : V y) (n) :
    Bijective (((u.Rpush _ _ _ w).app y).f n) :=
  u.god.bijective_push_slice w hk hk' n (fun p t =>
    u.bijective_god_of_slice hk' h p t n) y z

end CxSh.Arrow

namespace Sh.Piece.IsSlice

variable (w : i.comp g = f.comp j) {k : Piece i U V}
    (hk : k.IsSlice) (hk' : (k.bc w).IsSlice)
    (ne : ∀ y, Nonempty (V y)) (A : CxSh X)

include hk hk' ne

lemma push_bc : Geom.PushBaseChange w A :=
  fun y n => (j.pullCxArrow A).bijective_push_slice w hk hk' n
    (fun x _ => j.isPull_pullCxArrow A x n) y (ne y).some

lemma bc_isPull : (Geom.bcArrow w A).IsPull :=
  fun y => (j.pullCxArrow A).bijective_Rpush_slice w hk hk'
    (fun x _ => j.isPull_pullCxArrow A x) y (ne y).some

lemma baseChange : Geom.BaseChange w A :=
  fun y => Cx.Hom.qiso_of_bijective _ (hk.bc_isPull w hk' ne A y)

end Sh.Piece.IsSlice
end OAI.NumberTheory.Transcendence
