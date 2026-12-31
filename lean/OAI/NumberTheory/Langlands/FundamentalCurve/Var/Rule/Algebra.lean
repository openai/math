module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Open
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Closure properties of templates
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac

variable {N : Ac.{0}} [Tensor N] [Abel N]
variable {P : Palette N}
variable {m n d : Machine P} {A : Shape}
variable {E F G : N}

namespace Rule

open CategoryTheory.Langlands

variable {S : Scene P} {B : Badge P}

theorem Template.extend {T : Rule m E} (ht : Template S B T) (e : m.Emb n) :
    Template S B (T.extend e) where
  natural i u := ht.natural (e.trans i) u
  le _ i := ht.le _ (e.trans i)
  expose i := ht.expose (e.trans i)

theorem Natural.bot : Natural (⊥ : Rule m E) := fun _ _ => Mor.push_bot _

theorem Template.bot : Template S B (⊥ : Rule m E) where
  natural := Natural.bot
  le := bot_le
  expose e := by
    rw [show exposeAt (⊥ : Rule m E) e = ⊥ by
      funext n i; exact Mor.push_bot _]
    exact .bot _

variable {T : Rule m E} {U : Rule m F}

theorem Natural.sortLo (ht : T.Natural) (hu : U.Natural) (f : Mor E F) :
    (sortLo f T U).Natural := by
  intro n d i u
  unfold Rule.sortLo
  rw [push_low _ (u.coh.hom ▷ₐ F) ((u.coh.tensor (.refl F)).hom_monic) (d.amb ◁ₐ f) (by strings),
    ht i u, hu i u]

theorem Natural.sortHi (ht : T.Natural) (hu : U.Natural) (f : Mor E F) :
    (sortHi f T U).Natural := by
  intro n d i u
  unfold Rule.sortHi
  rw [push_high (u.coh.hom ▷ₐ E) _ (d.amb ◁ₐ f) (by strings), ht i u, hu i u]

theorem Template.sortLo (ht : Template S B T) (hu : Template S B U) (f : Mor E F) :
    Template S B (sortLo f T U) where
  natural := Natural.sortLo ht.natural hu.natural f
  le _ i := le_trans inf_le_left (ht.le _ i)
  expose {d} e := by
    have eq : exposeAt (Rule.sortLo f T U) e =
        Rule.sortLo (cash d.pins ◁ₐ f) (exposeAt T e) (exposeAt U e) := by
      funext n i
      apply push_low _ _ (hatch ..).hom_monic
      unfold hatch
      strings!
    rw [eq]
    exact .sortLo _ (ht.expose e) (hu.expose e)

variable [TensorExact N]

theorem sortHi_le_full (ht : T ≤ full S m E) (hu : U ≤ full S m F) (f : Mor E F) :
    sortHi f T U ≤ full S m F := by
  intro n i
  refine sup_le (le_trans (Mor.push_mono _ (ht _ i)) ?_) (hu _ i)
  unfold full
  rw [Sb.push_tensor, Mor.aid_push]
  exact Sb.tensor_mono le_rfl le_top

theorem Template.sortHi (ht : Template S B T) (hu : Template S B U) (f : Mor E F) :
    Template S B (sortHi f T U) where
  natural := Natural.sortHi ht.natural hu.natural f
  le := sortHi_le_full ht.le hu.le f
  expose {d} e := by
    have eq : exposeAt (Rule.sortHi f T U) e =
        Rule.sortHi (cash d.pins ◁ₐ f) (exposeAt T e) (exposeAt U e) := by
      funext n i
      apply push_high
      unfold hatch
      strings!
    rw [eq]
    exact .sortHi _ (ht.expose e) (hu.expose e)

theorem tensor_push_r {X Y Z : N} (f : Mor X Y) (V : Sb X) (W : Sb Z) :
    (f.push V).tensor W = (f ▷ₐ Z).push (V.tensor W) := by
  rw [Sb.push_tensor, Mor.aid_push]

theorem Natural.amplify (ht : T.Natural) (V : Sb F) : (amplify T V).Natural := by
  intro n d i u
  unfold Rule.amplify wing
  rw [← ht i u, tensor_push_r, ← Mor.seq_push, ← Mor.seq_push]
  apply congrArg (fun f => Mor.push f _)
  strings

theorem amplify_le_full (ht : T ≤ full S m E) (V : Sb F) :
    amplify T V ≤ full S m _ := by
  intro n i
  apply le_trans (Mor.push_mono _ (Sb.tensor_mono (ht _ i) le_top))
  unfold full
  rw [Sb.assoc_push_tensor, Sb.top_tensor_top]

theorem Template.amplify (ht : Template S B T) (V : Sb F) :
    Template S B (amplify T V) where
  natural := Natural.amplify ht.natural V
  le := amplify_le_full ht.le V
  expose {d} e := by
    have eq : exposeAt (Rule.amplify T V) e =
        push (tAssoc (cash d.pins) E F).hom (Rule.amplify (exposeAt T e) V) := by
      funext n i
      unfold push Rule.amplify wing
      rw [expose_apply, expose_apply, tensor_push_r,
        ← Mor.seq_push, ← Mor.seq_push, ← Mor.seq_push]
      apply congrArg (fun f => Mor.push f _)
      unfold hatch
      strings!
    rw [eq]
    exact .push (.amplify _ (ht.expose e)) _

theorem Template.full (hs : S.Sound) (m : Machine P) (E : N) :
    Template S B (full S m E) where
  natural i u := by
    unfold Rule.full
    rw [Sb.push_tensor, Mor.aid_push, hs.iso]
  le := le_rfl
  expose {d} _ := PPE.full (A := d.A) d.pins _

theorem Template.mark [Measured N] {M : ModeAlg} {L : Meter M P} (hb : B.Sound S L)
    (m : Machine P) (i : m.A.pos) : Template S B (mark B m i) where
  natural _ _ := hb.iso ..
  le _ _ := hb.sub ..
  expose {d} e := PPE.mark (A := d.A) d.pins (e.a i)

theorem Template.push (ht : Template S B T) (f : Mor E F) : Template S B (push f T) := by
  rw [push_eq]
  exact .sortHi ht .bot _

omit [TensorExact N] in
theorem Template.inf {R : Rule m E} (ht : Template S B T) (hr : Template S B R) :
    Template S B (T ⊓ R) := by
  rw [show T ⊓ R = Rule.sortLo (aid E) T R by
    funext n i
    simp [Rule.sortLo, low]]
  exact .sortLo ht hr _

theorem Template.sup {R : Rule m E} (ht : Template S B T) (hr : Template S B R) :
    Template S B (T ⊔ R) := by
  rw [show T ⊔ R = Rule.sortHi (aid E) T R by
    funext n i
    simp [Rule.sortHi, high]]
  exact .sortHi ht hr _

/-- Returning named pins to the state. The inequality here is no restriction:
we can always intersect the input with that curried-full template. -/
theorem Template.uncurry (hs : S.Sound) (c : Loom P m.A)
    {T : Rule m (cash c ⊗ₒ E)} (ht : Template S B T)
    (le : T ≤ Rule.curry c (Rule.full S _ E)) :
    ∃ U : Rule (m.take c) E, Template S B U ∧ Rule.curry c U = T := by
  obtain ⟨U, hu, rfl⟩ := exists_curry c ht.natural
  exact ⟨U, ⟨hu, (curry_le_iff _ hu (full (B := B) hs _ _).natural).mp le,
    (openings_curry hu).mp ht.expose⟩, rfl⟩

/-- The active link to new pins is itself a template. -/
def link (S : Scene P) (m : Machine P) (c : Loom P m.A) : Rule m (cash c) :=
  fun n i => S.link n (shiftL i.a c)

theorem Template.link (hs : S.Sound) (m : Machine P) (c : Loom P m.A) :
    Template S B (link S m c) := by
  let f := (tRUnit (cash c)).hom
  have eq : Rule.link S m c =
      Rule.push f (Rule.curry c (Rule.full S _ (tUnit N))) := by
    funext n i
    unfold Rule.push Rule.link
    rw [curry_full, wing, ← Mor.seq_push,
      show _ ≫ₐ (n.amb ◁ₐ f) = (tRUnit _).hom by unfold f; strings!,
      Sb.runit_push_tensor]
  rw [eq]
  exact .push (.curry hs (.full hs _ _)) _

end Rule
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

