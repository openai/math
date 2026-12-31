module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Tote
import OAI.NumberTheory.Langlands.StringDiagramTactic

/-!
# Structural laws

With a state split as two machines in parallel, any template
instantiated on the left acts just on the left.

When pins are added, rule outputs are monotone for comparison by
tensor cylinder.

Both laws commute with currying designated pins (`curry_pair` and
`curry_take`). We prove them inductively on formulas; then transport
to templates by opening.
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
open Machine

def pairAt (S : Scene P) (T : Rule m E) (i : m.Emb n) (r : Machine P) : Prop :=
  T _ (i.trans (.left n r)) =
  tote (n.onPair r) (S.rel r) (T n i)

def takeAt (T : Rule m E) (i : m.Emb n) (r : Loom P n.A) : Prop :=
  T _ (i.trans (.take n r)) ≤ tote (n.onTake r) ⊤ (T n i)

structure Structural (S : Scene P) (T : Rule m E) : Prop where
  natural : T.Natural
  le : T ≤ full S m E
  pair {n : Machine P} (i : m.Emb n) (r) : pairAt S T i r
  take {n : Machine P} (i : m.Emb n) (r) : takeAt T i r

variable [TensorExact N]
variable {S : Scene P}
variable {c : Loom P m.A} {b : Loom P n.A}

theorem curry_take {T : Rule (m.take c) E} (ht : T.Natural)
    (i : m.Emb n) (s : (n.pins.pair (shiftL i.a c)).Iso b) (r : Loom P n.A) :
    takeAt (curry c T) i r ↔ takeAt T ((i.add c).trans (Iso.pins s).emb) r := by
  let d : Machine P := ⟨n.A, b⟩
  let j := i.trans (.take n r)
  let v : Iso ((n.take r).take (shiftL j.a c)) (d.take r) :=
    .pins ((pinSwap n.pins r (shiftL i.a c)).trans (s.pair (.refl r)))
  have h : (j.add c).trans v.emb =
      ((i.add c).trans (Iso.pins s).emb).trans (.take d r) := by
    refine Emb.ext (fun _ => rfl) ?_
    rintro (_|_) <;> rfl
  have key (U) : (pack c j v E).hom.push (tote (n.onTake r) ⊤ U) =
      tote (d.onTake r) ⊤ ((pack c i (.pins s) E).hom.push U) := by
    unfold tote
    rw [tensor_push_r, ← Mor.seq_push, ← Mor.seq_push]
    apply congrArg (fun f => Mor.push f _)
    unfold pack hatch onTake leanRight v pinSwap
    erw [Iso.pins_coh, Iso.pins_coh, Ctx.Iso.coh_trans, Ctx.Iso.coh_trans,
      Ctx.Iso.coh_trans, Ctx.Iso.coh_pair, Ctx.Iso.coh_pair, Ctx.Iso.coh_refl, Ctx.Iso.coh_refl,
      Ctx.Iso.coh_braid, Ctx.Iso.coh_symm, Ctx.Iso.coh_assoc, Ctx.Iso.coh_assoc]
    strings!
  unfold takeAt
  rw [← (pack c j v E).hom_monic.push_le_push, ht.pack_eq, h, key, ht.pack_eq]

theorem curry_pair {T : Rule (m.take c) E} (ht : T.Natural)
    (i : m.Emb n) (s : (n.pins.pair (shiftL i.a c)).Iso b) (r : Machine P) :
    pairAt S (curry c T) i r ↔ pairAt S T ((i.add c).trans (Iso.pins s).emb) r := by
  let d : Machine P := ⟨n.A, b⟩
  let j := i.trans (.left n r)
  let f := Plug.plug (P := P) (fstA n.A r.A)
  let left := (Ctx.Iso.relabelPair ..).trans (s.relabel f)
  let v : Iso ((n.pair r).take (shiftL j.a c)) (d.pair r) :=
    .pins ((pinSwap ..).trans (left.pair (.refl _)))
  have h : (j.add c).trans v.emb =
      ((i.add c).trans (Iso.pins s).emb).trans (.left d r) := by
    refine Emb.ext (fun _ => rfl) ?_
    rintro (_|_) <;> rfl
  have key (U) : (pack c j v E).hom.push (tote (n.onPair r) (S.rel r) U) =
      tote (d.onPair r) (S.rel r) ((pack c i (.pins s) E).hom.push U) := by
    unfold tote
    rw [tensor_push_r, ← Mor.seq_push, ← Mor.seq_push]
    apply congrArg (fun f => Mor.push f _)
    unfold pack hatch onTake onPair leanRight v pinSwap left
    erw [Iso.pins_coh, Iso.pins_coh, Ctx.Iso.coh_trans, Ctx.Iso.coh_trans,
      Ctx.Iso.coh_trans, Ctx.Iso.coh_pair, Ctx.Iso.coh_pair, Ctx.Iso.coh_refl, Ctx.Iso.coh_refl,
      Ctx.Iso.coh_braid, Ctx.Iso.coh_symm, Ctx.Iso.coh_assoc, Ctx.Iso.coh_assoc,
      Ctx.Iso.coh_trans, Ctx.Iso.coh_relabelPair, Ctx.Iso.coh_relabel]
    unfold tInterchange
    strings!
  unfold pairAt
  rw [← (pack c j v E).hom_monic.push_injective.eq_iff, ht.pack_eq, h, key, ht.pack_eq]

theorem Structural.curry (hs : S.Sound) {T : Rule (m.take c) E} (ht : Structural S T) :
    Structural S (curry c T) where
  natural := Natural.curry ht.natural
  le := curry_le_full hs ht.le
  pair i r := (curry_pair ht.natural i (.refl _) r).mpr (ht.pair ..)
  take i r := (curry_take ht.natural i (.refl _) r).mpr (ht.take ..)

variable {T : Rule m E} {U : Rule m F}

theorem Structural.sortLo (ht : Structural S T) (hu : Structural S U) (f : Mor E F) :
    Structural S (sortLo f T U) where
  natural := Natural.sortLo ht.natural hu.natural f
  le _ i := le_trans inf_le_left (ht.le _ i)
  pair i r := by
    unfold pairAt Rule.sortLo
    rw [tote.low_eq, ht.pair i r, hu.pair i r]
  take i r := by
    unfold takeAt Rule.sortLo
    rw [tote.low_eq]
    exact low_mono _ (ht.take i r) (hu.take i r)

theorem Structural.sortHi (ht : Structural S T) (hu : Structural S U) (f : Mor E F) :
    Structural S (sortHi f T U) where
  natural := Natural.sortHi ht.natural hu.natural f
  le := sortHi_le_full ht.le hu.le f
  pair i r := by
    unfold pairAt Rule.sortHi
    rw [tote.high_eq, ht.pair i r, hu.pair i r]
  take i r := by
    unfold takeAt Rule.sortHi
    rw [tote.high_eq]
    exact high_mono _ (ht.take i r) (hu.take i r)

theorem Structural.amplify (ht : Structural S T) (V : Sb F) :
    Structural S (amplify T V) where
  natural := Natural.amplify ht.natural V
  le := amplify_le_full ht.le V
  pair i r := by
    unfold pairAt Rule.amplify
    rw [tote.wing_eq, ht.pair i r]
  take i r := by
    unfold takeAt Rule.amplify
    rw [tote.wing_eq]
    exact Mor.push_mono _ (Sb.tensor_mono (ht.take i r) le_rfl)

omit [TensorExact N] in
theorem Structural.bot : Structural S (⊥ : Rule m E) where
  natural := Natural.bot
  le := bot_le
  pair _ _ := (tote.bot_eq ..).symm
  take _ _ := bot_le

theorem Structural.full (hs : S.Sound) (m : Machine P) (E : N) :
    Structural S (full S m E) where
  natural i u := by
    unfold Rule.full
    rw [Sb.push_tensor, Mor.aid_push, hs.iso]
  le := le_rfl
  pair i r := by
    unfold pairAt Rule.full
    rw [tote.tensor_eq, hs.pair]
  take {n} i r := by
    unfold takeAt Rule.full
    rw [tote.tensor_eq]
    refine Sb.tensor_mono ?_ le_rfl
    rw [(n.onTake r).push_eq_pull, ← Mor.push_le_iff]
    exact hs.le ..

variable [Measured N] {M : ModeAlg} {L : Meter M P} {B : Badge P}

theorem Structural.mark (hb : B.Sound S L) (m : Machine P) (i : m.A.pos) :
    Structural S (mark B m i) where
  natural := (Template.mark hb m i).natural
  le := (Template.mark hb m i).le
  pair _ _ := (hb.pair ..).symm
  take _ _ := hb.le ..

theorem PPE.structural (hs : S.Sound) (hb : B.Sound S L)
    {T : Rule (Panel P A) E} (ht : PPE S B T) : Structural S T := by
  induction ht with
  | full => exact .curry hs (.full hs ..)
  | mark => exact .curry hs (.mark hb ..)
  | bot => exact .bot
  | sortLo _ _ _ h g => exact .sortLo h g _
  | sortHi _ _ _ h g => exact .sortHi h g _
  | amplify _ _ h => exact .amplify h _

theorem Template.structural (hs : S.Sound) (hb : B.Sound S L) (ht : Template S B T) :
    Structural S T where
  natural := ht.natural
  le := ht.le
  pair {n} i r := by
    have h := ((ht.expose i).structural hs hb).pair (Emb.refl _) r
    exact (curry_pair (m := Panel P n.A) (c := n.pins) (ht.extend (i.trans (.flash n))).natural
      (Emb.refl (Panel P n.A)) (.lunit _) r).mp h
  take {n} i r := by
    have h := ((ht.expose i).structural hs hb).take (Emb.refl _) r
    exact (curry_take (m := Panel P n.A) (c := n.pins) (ht.extend (i.trans (.flash n))).natural
      (Emb.refl (Panel P n.A)) (.lunit _) r).mp h

end Rule
end OAI.NumberTheory.Langlands.FundamentalCurve.Var

