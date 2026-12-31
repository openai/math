module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Rule.Curry
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Opening templates and the curry reflection principle

If T is an admissible natural rule at m+c, it is a template iff
currying by c gives a template at m.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N]
variable {P : Palette N}
variable {m n d : Machine P} {A : Shape}
variable {E F G : N}

open Machine

/-- The canonical access to state d when starting with just its anchors. -/
abbrev fill (d : Machine P) (f : d.A.pos ↪ n.A.pos) :
    d.Emb (n.take (shiftL f d.pins)) :=
  ⟨f, .inr ..⟩

namespace Rule

open CategoryTheory.Langlands

theorem expose_apply (T : Rule m E) (e : m.Emb d) (i : (Panel P d.A).Emb n) :
    exposeAt T e n i =
      (hatch n (shiftL i.a d.pins) E).hom.push
        (T _ (e.trans (fill d i.a))) :=
  rfl

theorem expose_pins {T : Rule m E} (ht : T.Natural) {a b : Loom P A} (s : a.Iso b)
    (e : m.Emb ⟨A, a⟩) :
    exposeAt T (e.trans (Iso.pins s).emb) =
    push ((s.coh Plug.cash).hom ▷ₐ E) (exposeAt T e) := by
  funext n i
  unfold push
  let u : Iso (n.take (shiftL i.a a)) (n.take (shiftL i.a b)) :=
    .pins ((Ctx.Iso.refl _).pair (s.relabel (Plug.plug i.a)))
  rw [expose_apply, expose_apply,
    ← ht.point (e.trans (fill ⟨A, a⟩ i.a)) u
      ((e.trans (Iso.pins s).emb).trans (fill ⟨A, b⟩ i.a)) rfl,
    ← Mor.seq_push, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold u hatch onTake
  rw [Iso.pins_coh, Ctx.Iso.coh_pair, Ctx.Iso.coh_refl, Ctx.Iso.coh_relabel]
  strings!

theorem expose_curry {c : Loom P m.A} {T : Rule (m.take c) E}
    (ht : T.Natural) (e : m.Emb d) :
    exposeAt (curry c T) e =
      push (tAssoc (cash d.pins) (cash c) E).hom (exposeAt T (e.add c)) := by
  funext n i
  let b := shiftL e.a c
  let u : Iso ((n.take (shiftL i.a d.pins)).take (shiftL i.a b))
      (n.take (shiftL i.a (d.pins.pair b))) :=
    .pins ((Ctx.Iso.assoc ..).trans ((Ctx.Iso.refl _).pair (Ctx.Iso.relabelPair ..)))
  let j := (e.trans (fill d i.a)).add c
  have h : j.trans u.emb = (e.add c).trans (fill (d.take b) i.a) := by
    refine Emb.ext (fun _ => rfl) ?_
    rintro (_|_) <;> rfl
  unfold push
  rw [expose_apply, expose_apply]
  erw [← ht.point _ _ _ h]
  unfold curry
  rw [← Mor.seq_push, ← Mor.seq_push, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  unfold u hatch onTake
  erw [Iso.pins_coh, Ctx.Iso.coh_trans, Ctx.Iso.coh_assoc, Ctx.Iso.coh_pair, Ctx.Iso.coh_refl,
    Ctx.Iso.coh_relabelPair]
  strings!

theorem push_eq (f : Mor E F) (T : Rule m E) :
    push f T = sortHi f T ⊥ := by
  funext n i
  exact (sup_bot_eq _).symm

theorem push_inv (f : IsoA E F) (T : Rule m E) :
    push f.inv (push f.hom T) = T := by
  funext n i
  let u := (IsoA.refl n.amb).tensor f
  change u.inv.push (u.hom.push _) = _
  rw [← u.pull_eq_push, u.hom_monic.pull_push]

variable {S : Scene P} {B : Badge P}

theorem PPE.push {T : Rule (Panel P A) E} (ht : PPE S B T) (f : Mor E F) :
    PPE S B (push f T) := by
  rw [push_eq]
  exact .sortHi _ ht (.bot _)

def Openings (S : Scene P) (B : Badge P) (T : Rule m E) :=
  ∀ {d} (e : m.Emb d), PPE S B (exposeAt T e)

theorem openings_curry {c : Loom P m.A} {T : Rule (m.take c) E}
    (ht : T.Natural) :
    Openings S B (curry c T) ↔ Openings S B T := by
  constructor
  · intro h d i
    obtain ⟨b, j, s, rfl⟩ := i.split c
    erw [expose_pins ht]
    apply PPE.push
    have hs := (h j).push (tAssoc (cash b) (cash c) E).inv
    erw [expose_curry ht, push_inv] at hs
    exact hs
  · intro h d e
    rw [expose_curry ht]
    exact (h _).push _

variable [TensorExact N]

theorem curry_full (S : Scene P) (c : Loom P m.A) (E : N) (i : m.Emb n) :
    curry c (full S _ E) n i = wing (S.link n (shiftL i.a c)) ⊤ := by
  unfold curry full hatch wing Scene.link
  change ((_ ▷ₐ E) ≫ₐ _).push _ = _
  rw [Mor.seq_push, Sb.push_tensor, Mor.aid_push]
  rfl

theorem curry_le_full (hs : S.Sound) {c : Loom P m.A} {T : Rule (m.take c) E}
    (h : T ≤ full S _ E) : curry c T ≤ full S _ _ := by
  intro n i
  apply le_trans (b := curry c (full S _ E) n i)
  · exact Mor.push_mono _ (h ..)
  rw [curry_full]
  have w := Mor.push_mono (tAssoc ..).hom
    (Sb.tensor_mono (hs.le n (shiftL i.a c)) (le_refl (⊤ : Sb E)))
  rw [Sb.assoc_push_tensor, Sb.top_tensor_top] at w
  exact w

theorem Template.curry (hs : S.Sound) {c : Loom P m.A} {T : Rule (m.take c) E}
    (ht : Template S B T) : Template S B (curry c T) where
  natural := Natural.curry ht.natural
  le := curry_le_full hs ht.le
  expose := (openings_curry ht.natural).mpr ht.expose

end Rule
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

